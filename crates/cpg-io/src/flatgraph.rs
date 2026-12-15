//! 100% Joern v4 `joernio/flatgraph` binary format (`.fg`) exporter & round-trip verifier.
//!
//! Format specification (matches `flatgraph/storage/Serialization.scala` & `Manifest.scala`):
//! - Bytes `0..8`:   Magic `"FLT GRPH"`
//! - Bytes `8..16`:  Little-endian `u64` offset of JSON manifest
//! - Bytes `16..M`:  Zstd-compressed little-endian arrays (`int`, `byte`, `ref`, `string`)
//!   - `qty` arrays: delta-encoded `i32` array of length `nnodes + 1` (`qty[i] = off[i+1] - off[i]`)
//!   - `ref` arrays: `u64` packed as `((target_kind_idx as u64) << 32) | (target_seq as u64)`
//!   - `inout`: `0` = Incoming, `1` = Outgoing
//! - Bytes `M..EOF`: 20 newlines (`\n` * 20) + UTF-8 JSON Manifest (`version: 0`)

use crate::joern_names::{is_call_kind, operator_name, JoernNames};
use crate::ndjson::write_chunks_parallel;
use crate::neo4j::{
    build_line_tables, compute_argument_edges, compute_contains_edges_parallel,
    compute_dominate_edges_parallel, compute_order_and_arg_idx,
    compute_post_dominate_edges_parallel, offset_to_line_col,
};
use anyhow::{ensure, Context, Result};
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeKind, SymbolId};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::time::{Duration, Instant};

pub const FG_MAGIC: [u8; 8] = *b"FLT GRPH";
pub const FG_HEADER_SIZE: u64 = 16;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct OutlineStorage {
    #[serde(rename = "type")]
    typ: String,
    start_offset: u64,
    compressed_length: i32,
    decompressed_length: i32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct NodeItem {
    node_label: String,
    nnodes: i32,
    deletions: Option<Vec<i32>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct EdgeItem {
    node_label: String,
    edge_label: String,
    inout: i8, // 0 = Incoming, 1 = Outgoing
    qty: Option<OutlineStorage>,
    neighbors: Option<OutlineStorage>,
    property: Option<OutlineStorage>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct PropertyItem {
    node_label: String,
    property_label: String,
    qty: Option<OutlineStorage>,
    property: Option<OutlineStorage>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct GraphManifest {
    version: i32,
    nodes: Vec<NodeItem>,
    edges: Vec<EdgeItem>,
    properties: Vec<PropertyItem>,
    string_pool_length: OutlineStorage,
    string_pool_bytes: OutlineStorage,
}

#[derive(Debug, Clone)]
pub struct FlatGraphStats {
    pub node_kinds: usize,
    pub edge_blocks: usize,
    pub property_blocks: usize,
    pub total_nodes: usize,
    pub total_edges: usize,
    pub file_bytes: usize,
    pub elapsed: Duration,
}

#[derive(Debug, Clone)]
pub struct FlatGraphVerifyReport {
    pub version: i32,
    pub node_kinds: usize,
    pub total_nodes: usize,
    pub edge_blocks_verified: usize,
    pub property_blocks_verified: usize,
    pub string_pool_count: usize,
    pub total_refs_checked: usize,
}

struct RawBlock {
    typ: &'static str,
    raw: Vec<u8>,
}

/// Backward-compatible entry point exporting `MmapGraph` into a Joern v4 `.fg` FlatGraph file.
pub fn export_flatgraph_v4(graph: &MmapGraph, out_path: impl AsRef<Path>) -> Result<FlatGraphStats> {
    export_flatgraph_v4_with_files(graph, &[], None, out_path)
}

/// Full Joern CPG 1.1 FlatGraph v4 `.fg` exporter with `tu_files` & `project_root` for exact
/// `FILENAME`, `LINE_NUMBER`, `COLUMN_NUMBER`, `ORDER`, `ARGUMENT_INDEX`, `FULL_NAME`, `CODE`,
/// `IS_EXTERNAL`, `DISPATCH_TYPE`, and derived `ARGUMENT`/`CONTAINS`/`DOMINATE`/`POST_DOMINATE`
/// edge layers (both outgoing `inout=1` and incoming `inout=0`), compressed in parallel with Zstd.
pub fn export_flatgraph_v4_with_files(
    graph: &MmapGraph,
    tu_files: &[String],
    project_root: Option<&Path>,
    out_path: impl AsRef<Path>,
) -> Result<FlatGraphStats> {
    let t0 = Instant::now();
    let n = graph.num_nodes();
    let kinds = graph.node_kinds();
    let flags = graph.node_flags();
    let syms = graph.node_syms();
    let types = graph.node_types();
    let spans = graph.node_spans();

    // 1. Group nodes by FlatGraph CPG 1.1 nodeLabel -> assign (fg_kind_id, seq_in_kind).
    let mut label_to_kind_id: FxHashMap<&'static str, u16> = FxHashMap::default();
    let mut kind_labels: Vec<&'static str> = Vec::new();
    let mut kind_nodes: Vec<Vec<u32>> = Vec::new();
    let mut global_to_fg: Vec<(u16, u32)> = vec![(0, 0); n];

    for (nid, &raw_kind) in kinds.iter().enumerate() {
        let label = NodeKind::flatgraph_label(raw_kind);
        let kid = if let Some(&id) = label_to_kind_id.get(label) {
            id
        } else {
            let id = kind_labels.len() as u16;
            label_to_kind_id.insert(label, id);
            kind_labels.push(label);
            kind_nodes.push(Vec::new());
            id
        };
        let seq = kind_nodes[kid as usize].len() as u32;
        kind_nodes[kid as usize].push(nid as u32);
        global_to_fg[nid] = (kid, seq);
    }

    let num_fg_kinds = kind_labels.len();
    let node_items: Vec<NodeItem> = kind_labels
        .iter()
        .enumerate()
        .map(|(i, &lbl)| NodeItem {
            node_label: lbl.to_string(),
            nnodes: kind_nodes[i].len() as i32,
            deletions: None,
        })
        .collect();

    // Precompute line tables, ORDER/ARGUMENT_INDEX, and Joern derived edge layers in parallel.
    let ((line_tables, (order_arr, arg_idx_arr)), ((dom_edges, pdom_edges), (arg_edges, contains_edges))) =
        rayon::join(
            || {
                rayon::join(
                    || build_line_tables(tu_files, project_root),
                    || compute_order_and_arg_idx(graph),
                )
            },
            || {
                rayon::join(
                    || {
                        rayon::join(
                            || compute_dominate_edges_parallel(graph),
                            || compute_post_dominate_edges_parallel(graph),
                        )
                    },
                    || {
                        rayon::join(
                            || compute_argument_edges(graph),
                            || compute_contains_edges_parallel(graph),
                        )
                    },
                )
            },
        );

    // 2. Build FlatGraph StringPool starting from `MmapGraph` symbol table + interned Joern strings
    //    (short names, filenames, "ANY", "STATIC_DISPATCH", "DYNAMIC_DISPATCH").
    let num_syms = graph.num_symbols();
    let mut pool_lengths: Vec<i32> = Vec::with_capacity(num_syms + tu_files.len() + 64);
    let mut pool_bytes: Vec<u8> = Vec::new();
    let mut extra_intern: FxHashMap<String, i32> = FxHashMap::default();
    for sid in 0..num_syms {
        let s = graph.symbol_str(SymbolId(sid as u32));
        let b = s.as_bytes();
        pool_lengths.push(b.len() as i32);
        pool_bytes.extend_from_slice(b);
    }
    let mut intern_str = |s: &str| -> i32 {
        if let Some(&id) = extra_intern.get(s) {
            return id;
        }
        let id = pool_lengths.len() as i32;
        let b = s.as_bytes();
        pool_lengths.push(b.len() as i32);
        pool_bytes.extend_from_slice(b);
        extra_intern.insert(s.to_string(), id);
        id
    };
    let any_str_id = intern_str("ANY");
    let static_disp_id = intern_str("STATIC_DISPATCH");
    let dynamic_disp_id = intern_str("DYNAMIC_DISPATCH");
    let file_str_ids: Vec<i32> = tu_files.iter().map(|f| intern_str(f)).collect();

    // Map each symbol ID -> short name string-pool ID (for Joern `NAME` vs `FULL_NAME`).
    let sym_short_ids: Vec<i32> = (0..num_syms)
        .map(|sid| {
            let full = graph.symbol_str(SymbolId(sid as u32));
            if let Some(short) = full.rsplit("::").next() {
                if short.len() != full.len() {
                    return intern_str(short);
                }
            }
            sid as i32
        })
        .collect();

    // Joern names: `<operator>.*` for operator CALLs, `name:signature` for METHODs, and the METHOD a
    // CALL calls. `NO_OVERRIDE` keeps the symbol-table value.
    const NO_OVERRIDE: i32 = -2;
    let joern = JoernNames::compute(graph);
    let ast = graph.edge_layer_raw(EdgeLayer::Ast.as_u32());
    let mut name_override = vec![NO_OVERRIDE; n];
    let mut full_override = vec![NO_OVERRIDE; n];
    let mut signature_ids = vec![-1i32; n];
    let mut method_full_ids = vec![-1i32; n];
    for nid in 0..n {
        let k = kinds[nid];
        if is_call_kind(k) {
            if let Some(op) = operator_name(graph, ast.as_ref(), nid as u32) {
                let id = intern_str(op);
                name_override[nid] = id;
                full_override[nid] = id;
                method_full_ids[nid] = id;
            } else if let Some(full) = joern.called_full_name(nid as u32) {
                method_full_ids[nid] = intern_str(full);
            } else if syms[nid] != SymbolId::NONE {
                method_full_ids[nid] = syms[nid].0 as i32;
            }
        }
        if let Some(full) = joern.method_full_name(nid as u32) {
            full_override[nid] = intern_str(full);
        }
        if let Some(sig) = joern.signature(nid as u32) {
            signature_ids[nid] = intern_str(sig);
        }
    }

    // Fallback synthetic filenames `tu_<id>` for nodes whose file_id exceeds `tu_files.len()`.
    let mut fallback_file_ids: FxHashMap<u32, i32> = FxHashMap::default();
    for &sp in spans {
        if (sp.file_id as usize) >= file_str_ids.len() && !fallback_file_ids.contains_key(&sp.file_id) {
            let id = intern_str(&format!("tu_{}", sp.file_id));
            fallback_file_ids.insert(sp.file_id, id);
        }
    }

    // Collect all uncompressed blocks to compress in parallel with Zstd.
    let mut blocks: Vec<RawBlock> = Vec::new();

    // Reserve indices 0 and 1 for stringPoolLength and stringPoolBytes
    let sp_len_idx = blocks.len();
    blocks.push(RawBlock {
        typ: "int",
        raw: i32_slice_to_le_bytes(&pool_lengths),
    });
    let sp_bytes_idx = blocks.len();
    blocks.push(RawBlock {
        typ: "byte",
        raw: pool_bytes,
    });

    // 3. Build EdgeItems (both Outgoing inout=1 and Incoming inout=0) per (nodeLabel, edgeLabel).
    struct PendingEdgeItem {
        node_label: String,
        edge_label: String,
        inout: i8,
        qty_block: usize,
        nbr_block: usize,
    }
    let mut pending_edges: Vec<PendingEdgeItem> = Vec::new();
    let mut total_edges = 0usize;

    for layer_id in graph.edge_layers_present() {
        let Some(csr) = graph.edge_layer_raw(layer_id) else {
            continue;
        };
        if csr.num_edges() == 0 {
            continue;
        }
        let edge_label = EdgeLayer::flatgraph_label(layer_id);
        total_edges += csr.num_edges();

        // Outgoing (inout = 1) per source kind
        for kid in 0..num_fg_kinds {
            let members = &kind_nodes[kid];
            let nn = members.len();
            let mut qty = vec![0i32; nn + 1];
            let mut refs: Vec<u64> = Vec::new();
            let mut has_any = false;

            for (seq, &gnid) in members.iter().enumerate() {
                let nbrs = csr.neighbors(cpg_core::NodeId(gnid));
                qty[seq] = nbrs.len() as i32;
                if !nbrs.is_empty() {
                    has_any = true;
                    for &dst in nbrs {
                        let (dk, dseq) = global_to_fg[dst.0 as usize];
                        refs.push(((dk as u64) << 32) | (dseq as u64));
                    }
                }
            }

            if has_any {
                let qty_block = blocks.len();
                blocks.push(RawBlock {
                    typ: "int",
                    raw: i32_slice_to_le_bytes(&qty),
                });
                let nbr_block = blocks.len();
                blocks.push(RawBlock {
                    typ: "ref",
                    raw: u64_slice_to_le_bytes(&refs),
                });
                pending_edges.push(PendingEdgeItem {
                    node_label: kind_labels[kid].to_string(),
                    edge_label: edge_label.to_string(),
                    inout: 1,
                    qty_block,
                    nbr_block,
                });
            }
        }

        // Incoming (inout = 0) via reverse CSR per destination kind
        let rev = cpg_core::algo::build_reverse_csr(csr);
        let rev_view = rev.as_view();
        for kid in 0..num_fg_kinds {
            let members = &kind_nodes[kid];
            let nn = members.len();
            let mut qty = vec![0i32; nn + 1];
            let mut refs: Vec<u64> = Vec::new();
            let mut has_any = false;

            for (seq, &gnid) in members.iter().enumerate() {
                let nbrs = rev_view.neighbors(cpg_core::NodeId(gnid));
                qty[seq] = nbrs.len() as i32;
                if !nbrs.is_empty() {
                    has_any = true;
                    for &src in nbrs {
                        let (sk, sseq) = global_to_fg[src.0 as usize];
                        refs.push(((sk as u64) << 32) | (sseq as u64));
                    }
                }
            }

            if has_any {
                let qty_block = blocks.len();
                blocks.push(RawBlock {
                    typ: "int",
                    raw: i32_slice_to_le_bytes(&qty),
                });
                let nbr_block = blocks.len();
                blocks.push(RawBlock {
                    typ: "ref",
                    raw: u64_slice_to_le_bytes(&refs),
                });
                pending_edges.push(PendingEdgeItem {
                    node_label: kind_labels[kid].to_string(),
                    edge_label: edge_label.to_string(),
                    inout: 0,
                    qty_block,
                    nbr_block,
                });
            }
        }
    }

    // 3b. Emit derived Joern CPG 1.1 edge layers (DOMINATE, POST_DOMINATE, ARGUMENT, CONTAINS)
    //     in both Outgoing (inout=1) and Incoming (inout=0) FlatGraph format.
    for (edge_label, pairs) in [
        ("DOMINATE", &dom_edges),
        ("POST_DOMINATE", &pdom_edges),
        ("ARGUMENT", &arg_edges),
        ("CONTAINS", &contains_edges),
    ] {
        if pairs.is_empty() {
            continue;
        }
        total_edges += pairs.len();
        // Build per-kind grouped outgoing & incoming adjacency lists in O(|E|).
        let mut out_adj: Vec<Vec<u32>> = vec![Vec::new(); n];
        let mut in_adj: Vec<Vec<u32>> = vec![Vec::new(); n];
        for &(u, v) in pairs {
            if (u as usize) < n && (v as usize) < n {
                out_adj[u as usize].push(v);
                in_adj[v as usize].push(u);
            }
        }
        for (inout, adj) in [(1i8, &out_adj), (0i8, &in_adj)] {
            for kid in 0..num_fg_kinds {
                let members = &kind_nodes[kid];
                let nn = members.len();
                let mut qty = vec![0i32; nn + 1];
                let mut refs: Vec<u64> = Vec::new();
                let mut has_any = false;
                for (seq, &gnid) in members.iter().enumerate() {
                    let nbrs = &adj[gnid as usize];
                    qty[seq] = nbrs.len() as i32;
                    if !nbrs.is_empty() {
                        has_any = true;
                        for &dst in nbrs {
                            let (dk, dseq) = global_to_fg[dst as usize];
                            refs.push(((dk as u64) << 32) | (dseq as u64));
                        }
                    }
                }
                if has_any {
                    let qty_block = blocks.len();
                    blocks.push(RawBlock {
                        typ: "int",
                        raw: i32_slice_to_le_bytes(&qty),
                    });
                    let nbr_block = blocks.len();
                    blocks.push(RawBlock {
                        typ: "ref",
                        raw: u64_slice_to_le_bytes(&refs),
                    });
                    pending_edges.push(PendingEdgeItem {
                        node_label: kind_labels[kid].to_string(),
                        edge_label: edge_label.to_string(),
                        inout,
                        qty_block,
                        nbr_block,
                    });
                }
            }
        }
    }

    // 4. Build full Joern CPG 1.1 PropertyItems per nodeLabel:
    //    NAME, FULL_NAME, CODE, TYPE_FULL_NAME, FILENAME, LINE_NUMBER, COLUMN_NUMBER,
    //    OFFSET, OFFSET_END, ORDER, ARGUMENT_INDEX, IS_EXTERNAL, DISPATCH_TYPE.
    struct PendingPropItem {
        node_label: String,
        property_label: &'static str,
        qty_block: usize,
        prop_block: usize,
    }
    let mut pending_props: Vec<PendingPropItem> = Vec::new();

    for kid in 0..num_fg_kinds {
        let members = &kind_nodes[kid];
        let nn = members.len();
        if nn == 0 {
            continue;
        }
        let mut ones_qty = vec![1i32; nn + 1];
        ones_qty[nn] = 0;
        let ones_bytes = i32_slice_to_le_bytes(&ones_qty);
        let lbl = kind_labels[kid];

        let mut push_prop = |prop_label: &'static str, typ: &'static str, raw: Vec<u8>| {
            let q_idx = blocks.len();
            blocks.push(RawBlock { typ: "int", raw: ones_bytes.clone() });
            let p_idx = blocks.len();
            blocks.push(RawBlock { typ, raw });
            pending_props.push(PendingPropItem {
                node_label: lbl.to_string(),
                property_label: prop_label,
                qty_block: q_idx,
                prop_block: p_idx,
            });
        };

        // NAME (short name)
        let name_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let s = syms[gnid as usize];
                match name_override[gnid as usize] {
                    NO_OVERRIDE if s == SymbolId::NONE => -1,
                    NO_OVERRIDE => sym_short_ids.get(s.0 as usize).copied().unwrap_or(s.0 as i32),
                    id => id,
                }
            })
            .collect();
        push_prop("NAME", "string", i32_slice_to_le_bytes(&name_vals));

        // FULL_NAME & CODE
        let code_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let s = syms[gnid as usize];
                if s == SymbolId::NONE { -1 } else { s.0 as i32 }
            })
            .collect();
        let full_vals: Vec<i32> = members
            .iter()
            .zip(&code_vals)
            .map(|(&gnid, &code)| match full_override[gnid as usize] {
                NO_OVERRIDE => code,
                id => id,
            })
            .collect();
        push_prop("FULL_NAME", "string", i32_slice_to_le_bytes(&full_vals));
        push_prop("CODE", "string", i32_slice_to_le_bytes(&code_vals));
        if lbl == "METHOD" || lbl == "CALL" {
            let sig_vals: Vec<i32> = members.iter().map(|&gnid| signature_ids[gnid as usize]).collect();
            push_prop("SIGNATURE", "string", i32_slice_to_le_bytes(&sig_vals));
        }
        if lbl == "CALL" {
            let mfn_vals: Vec<i32> = members.iter().map(|&gnid| method_full_ids[gnid as usize]).collect();
            push_prop("METHOD_FULL_NAME", "string", i32_slice_to_le_bytes(&mfn_vals));
        }

        // TYPE_FULL_NAME
        let type_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let t = types[gnid as usize];
                if t == SymbolId::NONE { any_str_id } else { t.0 as i32 }
            })
            .collect();
        push_prop("TYPE_FULL_NAME", "string", i32_slice_to_le_bytes(&type_vals));

        // FILENAME
        let file_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let fid = spans[gnid as usize].file_id;
                file_str_ids
                    .get(fid as usize)
                    .copied()
                    .or_else(|| fallback_file_ids.get(&fid).copied())
                    .unwrap_or(-1)
            })
            .collect();
        push_prop("FILENAME", "string", i32_slice_to_le_bytes(&file_vals));

        // LINE_NUMBER & COLUMN_NUMBER
        let mut line_vals = Vec::with_capacity(nn);
        let mut col_vals = Vec::with_capacity(nn);
        for &gnid in members {
            let sp = spans[gnid as usize];
            let (ln, col) = line_tables
                .get(sp.file_id as usize)
                .map(|nls| offset_to_line_col(nls, sp.start_byte))
                .unwrap_or((-1, -1));
            line_vals.push(ln);
            col_vals.push(col);
        }
        push_prop("LINE_NUMBER", "int", i32_slice_to_le_bytes(&line_vals));
        push_prop("COLUMN_NUMBER", "int", i32_slice_to_le_bytes(&col_vals));

        // OFFSET & OFFSET_END
        let off_vals: Vec<i32> = members.iter().map(|&gnid| spans[gnid as usize].start_byte as i32).collect();
        let end_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let sp = spans[gnid as usize];
                sp.start_byte.saturating_add(sp.len) as i32
            })
            .collect();
        push_prop("OFFSET", "int", i32_slice_to_le_bytes(&off_vals));
        push_prop("OFFSET_END", "int", i32_slice_to_le_bytes(&end_vals));

        // ORDER & ARGUMENT_INDEX
        let ord_vals: Vec<i32> = members.iter().map(|&gnid| order_arr[gnid as usize]).collect();
        let arg_vals: Vec<i32> = members.iter().map(|&gnid| arg_idx_arr[gnid as usize]).collect();
        push_prop("ORDER", "int", i32_slice_to_le_bytes(&ord_vals));
        push_prop("ARGUMENT_INDEX", "int", i32_slice_to_le_bytes(&arg_vals));

        // IS_EXTERNAL (boolean -> 1 byte per node in Joern FlatGraph)
        let ext_vals: Vec<u8> = members
            .iter()
            .map(|&gnid| {
                let k = kinds[gnid as usize];
                let fl = flags[gnid as usize];
                let is_ext = (k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8())
                    && (fl & NodeFlags::IS_DEFINITION) == 0;
                if is_ext { 1u8 } else { 0u8 }
            })
            .collect();
        push_prop("IS_EXTERNAL", "bool", ext_vals);

        // DISPATCH_TYPE
        let disp_vals: Vec<i32> = members
            .iter()
            .map(|&gnid| {
                let fl = flags[gnid as usize];
                if (fl & (NodeFlags::IS_VIRTUAL | NodeFlags::IS_INDIRECT)) != 0 {
                    dynamic_disp_id
                } else {
                    static_disp_id
                }
            })
            .collect();
        push_prop("DISPATCH_TYPE", "string", i32_slice_to_le_bytes(&disp_vals));
    }

    // 5. Parallel Zstd compression across all blocks!
    let compressed_blocks: Vec<(OutlineStorage, Vec<u8>)> = blocks
        .into_par_iter()
        .map(|blk| -> Result<(OutlineStorage, Vec<u8>)> {
            let decomp_len = blk.raw.len() as i32;
            let comp = zstd::bulk::compress(&blk.raw, 1)?;
            let comp_len = comp.len() as i32;
            Ok((
                OutlineStorage {
                    typ: blk.typ.to_string(),
                    start_offset: 0,
                    compressed_length: comp_len,
                    decompressed_length: decomp_len,
                },
                comp,
            ))
        })
        .collect::<Result<Vec<_>>>()?;

    // Assign exact file offsets starting at FG_HEADER_SIZE (16)
    let mut cursor = FG_HEADER_SIZE;
    let mut outlines: Vec<OutlineStorage> = Vec::with_capacity(compressed_blocks.len());
    let mut comp_payloads: Vec<Vec<u8>> = Vec::with_capacity(compressed_blocks.len());
    for (mut meta, payload) in compressed_blocks {
        meta.start_offset = cursor;
        cursor += payload.len() as u64;
        outlines.push(meta);
        comp_payloads.push(payload);
    }
    let manifest_offset = cursor;

    let edge_items: Vec<EdgeItem> = pending_edges
        .into_iter()
        .map(|e| EdgeItem {
            node_label: e.node_label,
            edge_label: e.edge_label,
            inout: e.inout,
            qty: Some(outlines[e.qty_block].clone()),
            neighbors: Some(outlines[e.nbr_block].clone()),
            property: None,
        })
        .collect();

    let prop_items: Vec<PropertyItem> = pending_props
        .into_iter()
        .map(|p| PropertyItem {
            node_label: p.node_label,
            property_label: p.property_label.to_string(),
            qty: Some(outlines[p.qty_block].clone()),
            property: Some(outlines[p.prop_block].clone()),
        })
        .collect();

    let manifest = GraphManifest {
        version: 0,
        nodes: node_items,
        edges: edge_items,
        properties: prop_items,
        string_pool_length: outlines[sp_len_idx].clone(),
        string_pool_bytes: outlines[sp_bytes_idx].clone(),
    };

    // Prefix manifest with 20 newlines (exact Joern FlatGraph convention for `tail graph.fg`)
    let mut manifest_bytes = vec![b'\n'; 20];
    serde_json::to_writer(&mut manifest_bytes, &manifest)?;

    // 6. Write header + parallel pwrite all compressed blocks + write manifest
    let mut file = File::create(out_path)?;
    let mut header = [0u8; 16];
    header[..8].copy_from_slice(&FG_MAGIC);
    header[8..16].copy_from_slice(&manifest_offset.to_le_bytes());
    file.write_all(&header)?;

    let blocks_written = write_chunks_parallel(&file, FG_HEADER_SIZE, &comp_payloads)?;
    ensure!(
        FG_HEADER_SIZE + blocks_written as u64 == manifest_offset,
        "FlatGraph offset drift"
    );

    file.seek(SeekFrom::Start(manifest_offset))?;
    file.write_all(&manifest_bytes)?;
    file.flush()?;

    let file_bytes = (manifest_offset as usize) + manifest_bytes.len();
    Ok(FlatGraphStats {
        node_kinds: num_fg_kinds,
        edge_blocks: manifest.edges.len(),
        property_blocks: manifest.properties.len(),
        total_nodes: n,
        total_edges,
        file_bytes,
        elapsed: t0.elapsed(),
    })
}

/// Full Joern v4 FlatGraph `.fg` round-trip verifier:
/// Checks 16B magic+manifest header, JSON manifest schema, Zstd decompression of every block,
/// delta-decoded `qty` sums, every `ref` `(kind << 32 | seq)` bounds, and UTF-8 string pool.
pub fn verify_flatgraph_v4(path: impl AsRef<Path>) -> Result<FlatGraphVerifyReport> {
    let mut file = File::open(path.as_ref())
        .with_context(|| format!("failed to open FlatGraph {}", path.as_ref().display()))?;
    let file_len = file.metadata()?.len();
    ensure!(file_len >= FG_HEADER_SIZE, "FlatGraph file < 16 bytes");

    let mut hdr = [0u8; 16];
    file.read_exact(&mut hdr)?;
    ensure!(hdr[..8] == FG_MAGIC, "invalid FlatGraph magic (expected FLT GRPH)");
    let manifest_off = u64::from_le_bytes(hdr[8..16].try_into().unwrap());
    ensure!(
        manifest_off >= FG_HEADER_SIZE && manifest_off < file_len,
        "manifest offset out of bounds"
    );

    file.seek(SeekFrom::Start(manifest_off))?;
    let mut manifest_raw = Vec::with_capacity((file_len - manifest_off) as usize);
    file.read_to_end(&mut manifest_raw)?;
    let manifest_str = std::str::from_utf8(&manifest_raw)?.trim();
    let manifest: GraphManifest =
        serde_json::from_str(manifest_str).context("invalid FlatGraph JSON manifest")?;
    ensure!(manifest.version == 0, "unsupported FlatGraph version {}", manifest.version);

    let read_block = |f: &mut File, o: &OutlineStorage| -> Result<Vec<u8>> {
        f.seek(SeekFrom::Start(o.start_offset))?;
        let mut comp = vec![0u8; o.compressed_length as usize];
        f.read_exact(&mut comp)?;
        let decomp = zstd::bulk::decompress(&comp, o.decompressed_length as usize)?;
        ensure!(
            decomp.len() == o.decompressed_length as usize,
            "decompressed length mismatch"
        );
        Ok(decomp)
    };

    // Verify StringPool
    let sp_lens_raw = read_block(&mut file, &manifest.string_pool_length)?;
    let sp_bytes_raw = read_block(&mut file, &manifest.string_pool_bytes)?;
    let sp_lens = le_bytes_to_i32_vec(&sp_lens_raw)?;
    let mut sp_pos = 0usize;
    for &l in &sp_lens {
        ensure!(l >= 0 && sp_pos + (l as usize) <= sp_bytes_raw.len(), "string pool OOB");
        let _ = std::str::from_utf8(&sp_bytes_raw[sp_pos..sp_pos + (l as usize)])?;
        sp_pos += l as usize;
    }
    ensure!(sp_pos == sp_bytes_raw.len(), "string pool trailing bytes");

    let kind_counts: Vec<i32> = manifest.nodes.iter().map(|n| n.nnodes).collect();
    let total_nodes: usize = kind_counts.iter().map(|&c| c as usize).sum();

    // Verify every EdgeItem
    let mut total_refs_checked = 0usize;
    for e in &manifest.edges {
        ensure!(e.inout == 0 || e.inout == 1, "invalid inout {}", e.inout);
        if let (Some(q), Some(nbr)) = (&e.qty, &e.neighbors) {
            let q_raw = read_block(&mut file, q)?;
            let n_raw = read_block(&mut file, nbr)?;
            let deltas = le_bytes_to_i32_vec(&q_raw)?;
            let sum_edges: usize = deltas.iter().map(|&d| d as usize).sum();
            ensure!(n_raw.len() == sum_edges * 8, "neighbor ref count mismatch");
            for chunk in n_raw.chunks_exact(8) {
                let packed = u64::from_le_bytes(chunk.try_into().unwrap());
                if packed != 0x0000_ffff_ffff_ffff {
                    let tk = (packed >> 32) as usize;
                    let tseq = (packed & 0xffff_ffff) as i32;
                    ensure!(
                        tk < kind_counts.len() && tseq >= 0 && tseq < kind_counts[tk],
                        "FlatGraph ref out of bounds: kind={} seq={}",
                        tk,
                        tseq
                    );
                }
                total_refs_checked += 1;
            }
        }
    }

    // Verify every PropertyItem
    for p in &manifest.properties {
        if let (Some(q), Some(pv)) = (&p.qty, &p.property) {
            let _ = read_block(&mut file, q)?;
            let pv_raw = read_block(&mut file, pv)?;
            if pv.typ == "string" {
                for &idx in &le_bytes_to_i32_vec(&pv_raw)? {
                    ensure!(
                        idx == -1 || (idx >= 0 && (idx as usize) < sp_lens.len()),
                        "string property index {} OOB",
                        idx
                    );
                }
            }
        }
    }

    Ok(FlatGraphVerifyReport {
        version: manifest.version,
        node_kinds: manifest.nodes.len(),
        total_nodes,
        edge_blocks_verified: manifest.edges.len(),
        property_blocks_verified: manifest.properties.len(),
        string_pool_count: sp_lens.len(),
        total_refs_checked,
    })
}

fn i32_slice_to_le_bytes(vals: &[i32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * 4);
    for &v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn u64_slice_to_le_bytes(vals: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * 8);
    for &v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn le_bytes_to_i32_vec(bytes: &[u8]) -> Result<Vec<i32>> {
    ensure!(bytes.len() % 4 == 0, "i32 byte buffer misaligned");
    Ok(bytes
        .chunks_exact(4)
        .map(|c| i32::from_le_bytes(c.try_into().unwrap()))
        .collect())
}

