use anyhow::Result;
use cpg_builder::{
    merge_and_write_slab, CompileCommand, IncrementalRunner, TuExtractor, TuShard, TuShardBuilder,
};
use cpg_core::algo::{
    build_reverse_csr, count_nodes_by_kind, filter_nodes_by_kind, reachable_from,
    reachable_from_parallel,
};
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeId, NodeKind, SimdLevel, Span};
use cpg_io::{
    export_findings_sarif_parallel, export_nodes_ndjson_parallel, export_nodes_tsv_parallel,
    Finding,
};
use rayon::prelude::*;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

struct BenchConfig {
    num_nodes: usize,
    num_tus: usize,
    out_dir: PathBuf,
}

impl BenchConfig {
    fn from_args() -> Self {
        let mut num_nodes = 2_000_000usize;
        let mut num_tus = 100usize;
        let mut out_dir = std::env::temp_dir().join("cpg-bench-out");

        let args: Vec<String> = env::args().collect();
        let mut i = 1;
        while i < args.len() {
            match args[i].as_str() {
                "--nodes" if i + 1 < args.len() => {
                    num_nodes = args[i + 1].parse().expect("invalid --nodes");
                    i += 2;
                }
                "--tus" if i + 1 < args.len() => {
                    num_tus = args[i + 1].parse().expect("invalid --tus");
                    i += 2;
                }
                "--out" if i + 1 < args.len() => {
                    out_dir = PathBuf::from(&args[i + 1]);
                    i += 2;
                }
                _ => i += 1,
            }
        }
        Self {
            num_nodes,
            num_tus,
            out_dir,
        }
    }
}

#[inline(always)]
fn xorshift64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    x.wrapping_mul(0x2545_F491_4F6C_DD1D)
}

fn generate_tu_shard(tu_idx: usize, nodes_per_tu: usize) -> TuShard {
    let mut builder = TuShardBuilder::with_capacity(
        format!("src/module_{:04}.cpp", tu_idx),
        nodes_per_tu,
        nodes_per_tu * 3,
    );

    let ty_i32 = builder.intern("int32_t");
    let ty_u64 = builder.intern("uint64_t");
    let ty_ptr = builder.intern("void*");
    let ty_str = builder.intern("std::string_view");
    let types = [ty_i32, ty_u64, ty_ptr, ty_str];

    let shared_syms: Vec<_> = (0..64)
        .map(|k| builder.intern(&format!("std::vector<T>::op_{}", k)))
        .collect();
    let local_syms: Vec<_> = (0..128)
        .map(|k| builder.intern(&format!("tu{}_sym_{}", tu_idx, k)))
        .collect();

    let kinds = [
        NodeKind::FunctionDecl,
        NodeKind::BlockStmt,
        NodeKind::VarDecl,
        NodeKind::CallExpr,
        NodeKind::BinaryOp,
        NodeKind::Identifier,
        NodeKind::IfStmt,
        NodeKind::ReturnStmt,
    ];

    let mut rng = 0x9E37_79B9_7F4A_7C15u64 ^ ((tu_idx as u64 + 1) * 0xBF58_476D_1CE4_E5B9);
    let file_id = tu_idx as u32;

    let root_sym = builder.intern(&format!("src/module_{:04}.cpp", tu_idx));
    let root = builder.add_node(
        NodeKind::TranslationUnit,
        NodeFlags::IS_DEFINITION,
        root_sym,
        ty_ptr,
        Span {
            file_id,
            start_byte: 0,
            len: 4096,
        },
    );

    for i in 1..nodes_per_tu {
        let r = xorshift64(&mut rng);
        let kind = kinds[(r as usize) & 7];
        let sym = if (r & 0x10) == 0 {
            shared_syms[((r >> 8) as usize) & 63]
        } else {
            local_syms[((r >> 8) as usize) & 127]
        };
        let ty = types[((r >> 16) as usize) & 3];
        let nid = builder.add_node(
            kind,
            NodeFlags::NONE,
            sym,
            ty,
            Span {
                file_id,
                start_byte: (i as u32) * 16,
                len: 12,
            },
        );

        let parent = if i < 8 {
            root
        } else {
            NodeId(((i - 1) - ((r >> 24) as usize % 8)) as u32)
        };
        builder.add_edge(EdgeLayer::Ast, parent, nid);

        builder.add_edge(EdgeLayer::Cfg, NodeId((i - 1) as u32), nid);
        if (r & 0x7) == 0 && i > 16 {
            let jump_dst = NodeId((i - ((r >> 32) as usize % 16) - 1) as u32);
            builder.add_edge(EdgeLayer::Cfg, nid, jump_dst);
        }

        if kind == NodeKind::CallExpr && i > 32 {
            let callee = NodeId(((r >> 40) as usize % i) as u32);
            builder.add_edge(EdgeLayer::Call, nid, callee);
        }
    }

    builder.finish()
}

struct SyntheticExtractor {
    nodes_per_tu: usize,
}

impl TuExtractor for SyntheticExtractor {
    fn extract(&self, _cmd: &CompileCommand, tu_index: usize) -> Result<TuShard> {
        Ok(generate_tu_shard(tu_index, self.nodes_per_tu))
    }
}

fn main() -> Result<()> {
    let cfg = BenchConfig::from_args();
    let nodes_per_tu = (cfg.num_nodes / cfg.num_tus).max(1);
    let actual_nodes = nodes_per_tu * cfg.num_tus;
    let simd = SimdLevel::detect();

    println!("=== CPG-Engine Final High-Speed Benchmark ===");
    println!(
        "Threads: {} | SIMD: {} | TUs: {} | Target Nodes: {} ({} / TU)",
        rayon::current_num_threads(),
        simd.name(),
        cfg.num_tus,
        actual_nodes,
        nodes_per_tu
    );

    // 1. Parallel lock-free TU shard generation
    let t_gen = Instant::now();
    let shards: Vec<TuShard> = (0..cfg.num_tus)
        .into_par_iter()
        .map(|tu| generate_tu_shard(tu, nodes_per_tu))
        .collect();
    let gen_dt = t_gen.elapsed();
    println!(
        "[1] Parallel TU shard build   : {:>8.2} ms  ({:.2} M nodes/s)",
        gen_dt.as_secs_f64() * 1e3,
        (actual_nodes as f64 / 1e6) / gen_dt.as_secs_f64()
    );

    // 2. Direct-to-MmapMut zero-intermediate-copy merge & zero-atomic CSR
    let slab_path = cfg.out_dir.join("graph.cpgslab");
    let stats = merge_and_write_slab(&shards, &slab_path)?;
    drop(shards);
    println!(
        "[2] Direct-MmapMut merge+write: {:>8.2} ms  (str: {:.1} ms, csr_prefix: {:.1} ms, direct_mmap: {:.1} ms)",
        stats.total_time.as_secs_f64() * 1e3,
        stats.string_merge_time.as_secs_f64() * 1e3,
        stats.csr_prefix_time.as_secs_f64() * 1e3,
        stats.direct_mmap_write_time.as_secs_f64() * 1e3,
    );
    println!(
        "    Graph stats: {} nodes, {} edges, {} unique symbols, slab = {:.2} MiB",
        stats.num_nodes,
        stats.num_edges,
        stats.num_symbols,
        stats.slab_bytes as f64 / (1024.0 * 1024.0)
    );

    // 3. Zero-copy MmapGraph::open
    let t_open = Instant::now();
    let graph = MmapGraph::open(&slab_path)?;
    #[cfg(unix)]
    graph.advise_sequential();
    let open_dt = t_open.elapsed();
    assert_eq!(graph.num_nodes(), stats.num_nodes);
    assert_eq!(graph.symbol_str(graph.node_syms()[0]), "src/module_0000.cpp");
    println!(
        "[3] Zero-copy MmapGraph::open : {:>8.3} ms",
        open_dt.as_secs_f64() * 1e3
    );

    // 4. SIMD SoA count & filter
    let t_cnt = Instant::now();
    let call_count = count_nodes_by_kind(&graph, NodeKind::CallExpr);
    let cnt_dt = t_cnt.elapsed();
    println!(
        "[4] SIMD count(CallExpr)      : {:>8.3} ms  (matched {} | {:.2} GB/s scan)",
        cnt_dt.as_secs_f64() * 1e3,
        call_count,
        (stats.num_nodes as f64 / 1e9) / cnt_dt.as_secs_f64()
    );

    let t_flt = Instant::now();
    let call_nodes = filter_nodes_by_kind(&graph, NodeKind::CallExpr);
    let flt_dt = t_flt.elapsed();
    assert_eq!(call_nodes.len(), call_count);
    println!(
        "[5] SIMD filter(CallExpr)     : {:>8.3} ms  (collected {} IDs)",
        flt_dt.as_secs_f64() * 1e3,
        call_nodes.len()
    );

    // 5. Serial BitSet BFS vs Parallel Frontier AtomicBitSet BFS
    let seeds: Vec<NodeId> = (0..cfg.num_tus)
        .map(|t| NodeId((t * nodes_per_tu) as u32))
        .collect();
    let t_bfs = Instant::now();
    let (v1, e1) = reachable_from(&graph, EdgeLayer::Cfg, &seeds).unwrap();
    let bfs_dt = t_bfs.elapsed();
    println!(
        "[6] BitSet BFS (serial)       : {:>8.2} ms  (visited {}, {} edges | {:.2} M edges/s)",
        bfs_dt.as_secs_f64() * 1e3,
        v1,
        e1,
        (e1 as f64 / 1e6) / bfs_dt.as_secs_f64()
    );

    let t_pbfs = Instant::now();
    let (v2, e2) = reachable_from_parallel(&graph, EdgeLayer::Cfg, &seeds).unwrap();
    let pbfs_dt = t_pbfs.elapsed();
    assert_eq!(v1, v2);
    println!(
        "[7] AtomicBitSet BFS (par)    : {:>8.2} ms  (visited {}, {} edges | {:.2} M edges/s)",
        pbfs_dt.as_secs_f64() * 1e3,
        v2,
        e2,
        (e2 as f64 / 1e6) / pbfs_dt.as_secs_f64()
    );

    // 6. Parallel Reverse-CSR construction (for backward slicing / reverse callgraph)
    let t_rev = Instant::now();
    let rev_cfg = build_reverse_csr(graph.edge_layer(EdgeLayer::Cfg).unwrap());
    let rev_dt = t_rev.elapsed();
    assert_eq!(rev_cfg.targets.len(), graph.edge_layer(EdgeLayer::Cfg).unwrap().num_edges());
    println!(
        "[8] Parallel Reverse-CSR      : {:>8.2} ms  ({} edges transposed)",
        rev_dt.as_secs_f64() * 1e3,
        rev_cfg.targets.len()
    );

    // 7. Parallel pwrite NDJSON, TSV, and SARIF exports
    let ndjson_path = cfg.out_dir.join("calls.ndjson");
    let t_nd = Instant::now();
    let nd_bytes = export_nodes_ndjson_parallel(&graph, &call_nodes, &ndjson_path)?;
    let nd_dt = t_nd.elapsed();
    println!(
        "[9] Parallel pwrite NDJSON    : {:>8.2} ms  ({:.2} MiB | {:.2} MiB/s)",
        nd_dt.as_secs_f64() * 1e3,
        nd_bytes as f64 / (1024.0 * 1024.0),
        (nd_bytes as f64 / (1024.0 * 1024.0)) / nd_dt.as_secs_f64()
    );

    let tsv_path = cfg.out_dir.join("calls.tsv");
    let t_tsv = Instant::now();
    let tsv_bytes = export_nodes_tsv_parallel(&graph, &call_nodes, &tsv_path)?;
    let tsv_dt = t_tsv.elapsed();
    println!(
        "[10] Parallel pwrite TSV      : {:>8.2} ms  ({:.2} MiB | {:.2} MiB/s)",
        tsv_dt.as_secs_f64() * 1e3,
        tsv_bytes as f64 / (1024.0 * 1024.0),
        (tsv_bytes as f64 / (1024.0 * 1024.0)) / tsv_dt.as_secs_f64()
    );

    let sample_n = call_nodes.len().min(50_000);
    let spans = graph.node_spans();
    let findings: Vec<Finding> = call_nodes[..sample_n]
        .iter()
        .map(|&nid| {
            let sp = spans[nid.0 as usize];
            Finding {
                rule_id: "CPP-TAINT-001".to_string(),
                message: format!(
                    "Unchecked call to {}",
                    graph.symbol_str(graph.node_syms()[nid.0 as usize])
                ),
                file_uri: format!("src/module_{:04}.cpp", sp.file_id),
                byte_offset: sp.start_byte,
                byte_length: sp.len,
                node_id: nid,
            }
        })
        .collect();
    let sarif_path = cfg.out_dir.join("findings.sarif");
    let t_sarif = Instant::now();
    let sarif_bytes = export_findings_sarif_parallel("cpg-engine", &findings, &sarif_path)?;
    let sarif_dt = t_sarif.elapsed();
    println!(
        "[11] Parallel pwrite SARIF    : {:>8.2} ms  ({} findings, {:.2} MiB | {:.2} MiB/s)",
        sarif_dt.as_secs_f64() * 1e3,
        findings.len(),
        sarif_bytes as f64 / (1024.0 * 1024.0),
        (sarif_bytes as f64 / (1024.0 * 1024.0)) / sarif_dt.as_secs_f64()
    );

    // 8. Persistent BLAKE3 Disk Cache incremental rebuild test (20 TUs, 1 modified)
    let inc_dir = cfg.out_dir.join("inc_test");
    let cache_dir = inc_dir.join("cache");
    let src_dir = inc_dir.join("src");
    let _ = fs::remove_dir_all(&inc_dir);
    fs::create_dir_all(&src_dir)?;

    let inc_tus = 20usize;
    let inc_nodes_per_tu = 20_000usize;
    let commands: Vec<CompileCommand> = (0..inc_tus)
        .map(|t| {
            let f = src_dir.join(format!("mod_{:02}.cpp", t));
            fs::write(&f, format!("int fn_{}() {{ return {}; }}\n", t, t)).unwrap();
            CompileCommand {
                directory: inc_dir.clone(),
                file: f,
                arguments: vec!["clang++".into(), "-std=c++23".into(), "-O2".into()],
            }
        })
        .collect();

    let runner = IncrementalRunner::new(&cache_dir)?;
    let extractor = SyntheticExtractor {
        nodes_per_tu: inc_nodes_per_tu,
    };
    let inc_slab = inc_dir.join("inc.cpgslab");
    let cold = runner.run(&commands, &extractor, &inc_slab)?;

    // Modify only 1 of 20 TUs
    fs::write(&commands[0].file, "int fn_0() { return 999; }\n")?;
    let warm = runner.run(&commands, &extractor, &inc_slab)?;
    assert_eq!(cold.cache_misses, inc_tus);
    assert_eq!(warm.cache_hits, inc_tus - 1);
    assert_eq!(warm.cache_misses, 1);
    println!(
        "[12] Incremental BLAKE3 cache : cold={} misses ({:.1} ms) -> warm={} hits / {} miss ({:.1} ms)",
        cold.cache_misses,
        cold.extract_or_load_time.as_secs_f64() * 1e3,
        warm.cache_hits,
        warm.cache_misses,
        warm.extract_or_load_time.as_secs_f64() * 1e3,
    );

    Ok(())
}
