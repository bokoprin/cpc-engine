//! Blazing-fast parallel `pwrite` Joern CPG 1.1 compliant Neo4j bulk-import CSV exporter
//! (`neo4j-admin database import full --high-parallel-io=on`).
//! Produces Joern-compatible `neo4jcsv` files:
//! - `nodes_header.csv` + `nodes_data.csv` (Full Joern CPG 1.1 properties: `id:ID`, `:LABEL`,
//!   `NAME`, `FULL_NAME`, `CODE`, `TYPE_FULL_NAME`, `FILENAME`, `LINE_NUMBER`, `COLUMN_NUMBER`,
//!   `OFFSET`, `OFFSET_END`, `ORDER`, `ARGUMENT_INDEX`, `IS_EXTERNAL`, `DISPATCH_TYPE`, `SIGNATURE`,
//!   `METHOD_FULL_NAME`). Operators are `<operator>.*` CALLs and a METHOD's `FULL_NAME` is
//!   `name:signature` (see `joern_names`).
//! - `edges_header.csv` + `edges_data.csv` (`AST`, `CFG`, `CDG`, `CALL`, `REACHING_DEF`,
//!   `POINTS_TO`, `INDIRECT_CALL`, `STATE_TRANSITION`, `MSG_FLOW`, `DOMINATE`)
//! - `import.sh` (ready-to-run `neo4j-admin database import full` script)
//! - `joern_queries.cql` (ready-to-run Joern-compatible Cypher audit queries)

use crate::joern_names::{is_call_kind, operator_name, JoernNames};
use crate::ndjson::write_chunks_parallel;
use anyhow::Result;
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeId, NodeKind};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use std::time::{Duration, Instant};

#[derive(Debug, Clone)]
pub struct Neo4jExportStats {
    pub num_nodes: usize,
    pub num_edges: usize,
    pub total_bytes: usize,
    pub elapsed: Duration,
}

#[inline]
fn write_csv_escaped(out: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    let needs_quote = bytes
        .iter()
        .any(|&b| b == b',' || b == b'"' || b == b'\n' || b == b'\r');
    if !needs_quote {
        out.extend_from_slice(bytes);
        return;
    }
    out.push(b'"');
    for &b in bytes {
        if b == b'"' {
            out.extend_from_slice(b"\"\"");
        } else if b == b'\n' || b == b'\r' {
            out.push(b' ');
        } else {
            out.push(b);
        }
    }
    out.push(b'"');
}

/// Computes per-TU newline byte offset tables in parallel for O(log L) `(LINE_NUMBER, COLUMN_NUMBER)`.
pub(crate) fn build_line_tables(tu_files: &[String], project_root: Option<&Path>) -> Vec<Vec<u32>> {
    tu_files
        .par_iter()
        .map(|rel| {
            let candidate = Path::new(rel);
            let full = if candidate.is_absolute() {
                candidate.to_path_buf()
            } else if let Some(root) = project_root {
                root.join(rel)
            } else {
                candidate.to_path_buf()
            };
            let Ok(bytes) = fs::read(&full) else {
                return Vec::new();
            };
            let mut nls = Vec::with_capacity(bytes.len() / 36 + 1);
            for (i, &b) in bytes.iter().enumerate() {
                if b == b'\n' {
                    nls.push(i as u32);
                }
            }
            nls
        })
        .collect()
}

#[inline]
pub(crate) fn offset_to_line_col(nls: &[u32], byte_off: u32) -> (i32, i32) {
    if nls.is_empty() {
        return (-1, -1);
    }
    let idx = nls.partition_point(|&nl| nl < byte_off);
    let line = (idx as i32) + 1;
    let line_start = if idx == 0 { 0 } else { nls[idx - 1].saturating_add(1) };
    let col = byte_off.saturating_sub(line_start) as i32 + 1;
    (line, col)
}

/// Computes Joern CPG 1.1 `DOMINATE` immediate dominator edges per function in parallel
/// using the Cooper-Harvey-Kennedy iterative dominator algorithm over `EdgeLayer::Cfg`.
pub(crate) fn compute_dominate_edges_parallel(graph: &MmapGraph) -> Vec<(u32, u32)> {
    let Some(cfg) = graph.edge_layer_raw(EdgeLayer::Cfg.as_u32()) else {
        return Vec::new();
    };
    if cfg.num_edges() == 0 {
        return Vec::new();
    }
    let kinds = graph.node_kinds();
    let entries: Vec<u32> = (0..graph.num_nodes() as u32)
        .filter(|&nid| {
            let k = kinds[nid as usize];
            (k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8())
                && !cfg.neighbors(NodeId(nid)).is_empty()
        })
        .collect();

    entries
        .par_iter()
        .flat_map(|&entry| {
            // DFS to compute RPO (reverse post-order) bounded per function
            let mut visited: FxHashMap<u32, usize> = FxHashMap::default();
            let mut postorder: Vec<u32> = Vec::with_capacity(64);
            let mut stack: Vec<(u32, usize)> = vec![(entry, 0)];
            visited.insert(entry, 0);

            while let Some((u, idx)) = stack.last_mut() {
                let nbrs = cfg.neighbors(NodeId(*u));
                if *idx < nbrs.len() && visited.len() < 4096 {
                    let v = nbrs[*idx].0;
                    *idx += 1;
                    if !visited.contains_key(&v) {
                        visited.insert(v, 0);
                        stack.push((v, 0));
                    }
                } else {
                    let done = stack.pop().unwrap().0;
                    postorder.push(done);
                }
            }
            if postorder.len() <= 1 {
                return Vec::new();
            }
            postorder.reverse(); // Now in RPO: rpo[0] == entry
            let m = postorder.len();
            for (rpo_i, &nid) in postorder.iter().enumerate() {
                visited.insert(nid, rpo_i);
            }

            // Build local predecessor lists in RPO coordinates
            let mut preds: Vec<Vec<usize>> = vec![Vec::new(); m];
            for (u_rpo, &u_nid) in postorder.iter().enumerate() {
                for &v in cfg.neighbors(NodeId(u_nid)) {
                    if let Some(&v_rpo) = visited.get(&v.0) {
                        if v_rpo != 0 {
                            preds[v_rpo].push(u_rpo);
                        }
                    }
                }
            }

            const UNDEF: usize = usize::MAX;
            let mut idom = vec![UNDEF; m];
            idom[0] = 0;

            let intersect = |mut b1: usize, mut b2: usize, idom: &[usize]| -> usize {
                while b1 != b2 {
                    while b1 > b2 {
                        b1 = idom[b1];
                    }
                    while b2 > b1 {
                        b2 = idom[b2];
                    }
                }
                b1
            };

            let mut changed = true;
            let mut iters = 0;
            while changed && iters < 32 {
                changed = false;
                iters += 1;
                for b in 1..m {
                    let mut new_idom = UNDEF;
                    for &p in &preds[b] {
                        if idom[p] != UNDEF {
                            if new_idom == UNDEF {
                                new_idom = p;
                            } else {
                                new_idom = intersect(p, new_idom, &idom);
                            }
                        }
                    }
                    if new_idom != UNDEF && idom[b] != new_idom {
                        idom[b] = new_idom;
                        changed = true;
                    }
                }
            }

            let mut out = Vec::with_capacity(m - 1);
            for b in 1..m {
                if idom[b] != UNDEF {
                    out.push((postorder[idom[b]], postorder[b]));
                }
            }
            out
        })
        .collect()
}

/// Computes AST `ORDER` and `ARGUMENT_INDEX` arrays per Joern CPG 1.1 schema.
pub(crate) fn compute_order_and_arg_idx(graph: &MmapGraph) -> (Vec<i32>, Vec<i32>) {
    let n = graph.num_nodes();
    let kinds = graph.node_kinds();
    let mut order = vec![0i32; n];
    let mut arg_idx = vec![-1i32; n];
    let receiver = graph.edge_layer_raw(EdgeLayer::Receiver.as_u32());
    let receiver = receiver.as_ref();
    if let Some(ast) = graph.edge_layer_raw(EdgeLayer::Ast.as_u32()) {
        for u in 0..n as u32 {
            let nbrs = ast.neighbors(NodeId(u));
            if nbrs.is_empty() {
                continue;
            }
            let pk = kinds[u as usize];
            let is_call = is_call_kind(pk);
            let is_fn = pk == NodeKind::FunctionDecl.as_u8()
                || pk == NodeKind::MethodDecl.as_u8();
            // A member call's object is its receiver, argument 0; the written arguments count from 1.
            let receivers = receiver.map(|r| r.neighbors(NodeId(u))).unwrap_or(&[]);
            let mut p_ord = 1i32;
            let mut a_ord = 1i32;
            for (ci, &v) in nbrs.iter().enumerate() {
                let vi = v.0 as usize;
                if vi < n {
                    order[vi] = (ci as i32) + 1;
                    if is_call && receivers.contains(&v) {
                        arg_idx[vi] = 0;
                    } else if is_call {
                        arg_idx[vi] = a_ord;
                        a_ord += 1;
                    } else if is_fn && kinds[vi] == NodeKind::ParamDecl.as_u8() {
                        arg_idx[vi] = p_ord;
                        p_ord += 1;
                    }
                }
            }
        }
    }
    (order, arg_idx)
}

/// Computes Joern CPG 1.1 `ARGUMENT` edges (`CALL` -> each argument AST child), for function calls
/// and operators alike.
pub(crate) fn compute_argument_edges(graph: &MmapGraph) -> Vec<(u32, u32)> {
    let Some(ast) = graph.edge_layer_raw(EdgeLayer::Ast.as_u32()) else {
        return Vec::new();
    };
    let n = graph.num_nodes();
    let kinds = graph.node_kinds();
    let mut out = Vec::new();
    for u in 0..n as u32 {
        if is_call_kind(kinds[u as usize]) {
            for &v in ast.neighbors(NodeId(u)) {
                if (v.0 as usize) < n {
                    out.push((u, v.0));
                }
            }
        }
    }
    out
}

/// Computes Joern CPG 1.1 `CONTAINS` edges (`METHOD` / `TYPE_DECL` -> all owned AST descendants,
/// stopping at nested `METHOD` boundaries).
pub(crate) fn compute_contains_edges_parallel(graph: &MmapGraph) -> Vec<(u32, u32)> {
    let Some(ast) = graph.edge_layer_raw(EdgeLayer::Ast.as_u32()) else {
        return Vec::new();
    };
    let n = graph.num_nodes();
    let kinds = graph.node_kinds();
    let containers: Vec<u32> = (0..n as u32)
        .filter(|&nid| {
            let k = kinds[nid as usize];
            (k == NodeKind::FunctionDecl.as_u8()
                || k == NodeKind::MethodDecl.as_u8()
                || k == NodeKind::RecordDecl.as_u8())
                && !ast.neighbors(NodeId(nid)).is_empty()
        })
        .collect();

    containers
        .par_iter()
        .flat_map(|&root| {
            let mut out = Vec::with_capacity(32);
            let mut stack: Vec<u32> = Vec::with_capacity(32);
            let mut visited: FxHashMap<u32, ()> = FxHashMap::default();
            for &c in ast.neighbors(NodeId(root)) {
                if (c.0 as usize) < n && visited.insert(c.0, ()).is_none() {
                    stack.push(c.0);
                }
            }
            while let Some(u) = stack.pop() {
                if out.len() >= 4096 {
                    break;
                }
                out.push((root, u));
                let uk = kinds[u as usize];
                // Do not descend through nested methods/functions so each node is owned by its enclosing method.
                if uk == NodeKind::FunctionDecl.as_u8() || uk == NodeKind::MethodDecl.as_u8() {
                    continue;
                }
                for &c in ast.neighbors(NodeId(u)) {
                    if (c.0 as usize) < n && visited.insert(c.0, ()).is_none() {
                        stack.push(c.0);
                    }
                }
            }
            out
        })
        .collect()
}

/// Computes Joern CPG 1.1 `POST_DOMINATE` immediate post-dominator edges per function in parallel
/// using Cooper-Harvey-Kennedy on the reversed per-function CFG with a virtual exit node.
pub(crate) fn compute_post_dominate_edges_parallel(graph: &MmapGraph) -> Vec<(u32, u32)> {
    let Some(cfg) = graph.edge_layer_raw(EdgeLayer::Cfg.as_u32()) else {
        return Vec::new();
    };
    if cfg.num_edges() == 0 {
        return Vec::new();
    }
    let kinds = graph.node_kinds();
    let entries: Vec<u32> = (0..graph.num_nodes() as u32)
        .filter(|&nid| {
            let k = kinds[nid as usize];
            (k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8())
                && !cfg.neighbors(NodeId(nid)).is_empty()
        })
        .collect();

    entries
        .par_iter()
        .flat_map(|&entry| {
            // 1. Collect function CFG nodes via forward DFS bounded at 4096.
            let mut nodes: Vec<u32> = Vec::with_capacity(64);
            let mut idx_map: FxHashMap<u32, usize> = FxHashMap::default();
            let mut stack = vec![entry];
            idx_map.insert(entry, 0);
            nodes.push(entry);
            while let Some(u) = stack.pop() {
                for &v in cfg.neighbors(NodeId(u)) {
                    if nodes.len() >= 4096 {
                        break;
                    }
                    if !idx_map.contains_key(&v.0) {
                        let id = nodes.len();
                        idx_map.insert(v.0, id);
                        nodes.push(v.0);
                        stack.push(v.0);
                    }
                }
            }
            let m_real = nodes.len();
            if m_real <= 1 {
                return Vec::new();
            }
            // Virtual exit node has local index `m_real`.
            let v_exit = m_real;
            let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); m_real + 1];
            let mut has_exit = false;
            for (u_i, &u_nid) in nodes.iter().enumerate() {
                let mut out_in_fn = 0usize;
                for &v in cfg.neighbors(NodeId(u_nid)) {
                    if let Some(&v_i) = idx_map.get(&v.0) {
                        rev_adj[v_i].push(u_i);
                        out_in_fn += 1;
                    }
                }
                if out_in_fn == 0 || kinds[u_nid as usize] == NodeKind::ReturnStmt.as_u8() {
                    rev_adj[v_exit].push(u_i);
                    has_exit = true;
                }
            }
            if !has_exit {
                return Vec::new();
            }

            // 2. Compute RPO on `rev_adj` rooted at `v_exit`.
            let mut rpo_map = vec![usize::MAX; m_real + 1];
            let mut postorder: Vec<usize> = Vec::with_capacity(m_real + 1);
            let mut dfs_st: Vec<(usize, usize)> = vec![(v_exit, 0)];
            rpo_map[v_exit] = 0;
            while let Some((u, ci)) = dfs_st.last_mut() {
                if *ci < rev_adj[*u].len() {
                    let v = rev_adj[*u][*ci];
                    *ci += 1;
                    if rpo_map[v] == usize::MAX {
                        rpo_map[v] = 0;
                        dfs_st.push((v, 0));
                    }
                } else {
                    let done = dfs_st.pop().unwrap().0;
                    postorder.push(done);
                }
            }
            if postorder.len() <= 2 {
                return Vec::new();
            }
            postorder.reverse();
            let m = postorder.len();
            for (r, &loc) in postorder.iter().enumerate() {
                rpo_map[loc] = r;
            }
            // Predecessors in reversed CFG = original CFG successors (plus v_exit -> exits).
            let mut preds: Vec<Vec<usize>> = vec![Vec::new(); m];
            for (u_rpo, &u_loc) in postorder.iter().enumerate() {
                for &v_loc in &rev_adj[u_loc] {
                    let v_rpo = rpo_map[v_loc];
                    if v_rpo != usize::MAX && v_rpo != 0 {
                        preds[v_rpo].push(u_rpo);
                    }
                }
            }

            const UNDEF: usize = usize::MAX;
            let mut ipdom = vec![UNDEF; m];
            ipdom[0] = 0;
            let intersect = |mut b1: usize, mut b2: usize, dom: &[usize]| -> usize {
                while b1 != b2 {
                    while b1 > b2 {
                        b1 = dom[b1];
                    }
                    while b2 > b1 {
                        b2 = dom[b2];
                    }
                }
                b1
            };
            let mut changed = true;
            let mut iters = 0;
            while changed && iters < 32 {
                changed = false;
                iters += 1;
                for b in 1..m {
                    let mut new_d = UNDEF;
                    for &p in &preds[b] {
                        if ipdom[p] != UNDEF {
                            new_d = if new_d == UNDEF { p } else { intersect(p, new_d, &ipdom) };
                        }
                    }
                    if new_d != UNDEF && ipdom[b] != new_d {
                        ipdom[b] = new_d;
                        changed = true;
                    }
                }
            }

            // Emit (post_dominator, dominated) excluding virtual exit node.
            let mut out = Vec::with_capacity(m);
            for b in 1..m {
                let d = ipdom[b];
                if d != UNDEF && d != 0 {
                    let dom_loc = postorder[d];
                    let node_loc = postorder[b];
                    if dom_loc < m_real && node_loc < m_real {
                        out.push((nodes[dom_loc], nodes[node_loc]));
                    }
                }
            }
            out
        })
        .collect()
}

/// Backward-compatible entry point (uses synthetic `tu_<id>` filenames when `tu_files` is omitted).
pub fn export_neo4j_csv_parallel(
    graph: &MmapGraph,
    out_dir: impl AsRef<Path>,
) -> Result<Neo4jExportStats> {
    export_neo4j_csv_joern_parallel_with_root(graph, &[], None, out_dir)
}

/// Exports the entire `MmapGraph` (all nodes & all CSR edge layers + `DOMINATE`) to full Joern CPG 1.1
/// compliant Neo4j bulk-import CSV using zero-allocation parallel chunk formatting and parallel `pwrite`.
pub fn export_neo4j_csv_joern_parallel(
    graph: &MmapGraph,
    tu_files: &[String],
    out_dir: impl AsRef<Path>,
) -> Result<Neo4jExportStats> {
    export_neo4j_csv_joern_parallel_with_root(graph, tu_files, None, out_dir)
}

/// Full Joern CPG 1.1 Neo4j bulk-import CSV exporter with `project_root` for exact `LINE_NUMBER`
/// and `COLUMN_NUMBER` resolution on every AST/CFG/PDG node.
pub fn export_neo4j_csv_joern_parallel_with_root(
    graph: &MmapGraph,
    tu_files: &[String],
    project_root: Option<&Path>,
    out_dir: impl AsRef<Path>,
) -> Result<Neo4jExportStats> {
    let t0 = Instant::now();
    let out_dir = out_dir.as_ref();
    fs::create_dir_all(out_dir)?;

    let n = graph.num_nodes();
    let kinds = graph.node_kinds();
    let flags = graph.node_flags();
    let syms = graph.node_syms();
    let types = graph.node_types();
    let spans = graph.node_spans();

    // 1. Write Joern CPG 1.1 headers, high-parallel-io import script & Cypher audit queries
    let nodes_header = b"id:ID,:LABEL,NAME:string,FULL_NAME:string,CODE:string,TYPE_FULL_NAME:string,FILENAME:string,LINE_NUMBER:int,COLUMN_NUMBER:int,OFFSET:int,OFFSET_END:int,ORDER:int,ARGUMENT_INDEX:int,IS_EXTERNAL:boolean,DISPATCH_TYPE:string,SIGNATURE:string,METHOD_FULL_NAME:string\n";
    let edges_header = b":START_ID,:END_ID,:TYPE\n";
    fs::write(out_dir.join("nodes_header.csv"), nodes_header)?;
    fs::write(out_dir.join("edges_header.csv"), edges_header)?;
    fs::write(
        out_dir.join("import.sh"),
        "#!/usr/bin/env bash\nset -euo pipefail\nDIR=\"$(cd \"$(dirname \"$0\")\" && pwd)\"\nneo4j-admin database import full cpg \\\n  --nodes=\"$DIR/nodes_header.csv,$DIR/nodes_data.csv\" \\\n  --relationships=\"$DIR/edges_header.csv,$DIR/edges_data.csv\" \\\n  --high-parallel-io=on \\\n  --overwrite-destination=true\n",
    )?;
    fs::write(
        out_dir.join("joern_queries.cql"),
        "// Joern CPG 1.1 Compatible Neo4j Cypher Audit Queries\n\
         // 1. All defined methods and their outgoing calls with exact file & line numbers\n\
         MATCH (m:METHOD {IS_EXTERNAL: false})-[:AST*1..8]->(c:CALL) RETURN m.FULL_NAME, c.NAME, c.FILENAME, c.LINE_NUMBER, c.ARGUMENT_INDEX LIMIT 50;\n\
         // 2. Indirect / virtual call targets (CHA+RTA & function pointer tables)\n\
         MATCH (c:CALL)-[:INDIRECT_CALL]->(t:METHOD) RETURN c.NAME, t.FULL_NAME, c.FILENAME, c.LINE_NUMBER LIMIT 50;\n\
         // 3. Dominator tree check (Joern CPG 1.1 DOMINATE edges)\n\
         MATCH (a)-[:DOMINATE]->(b:CALL) RETURN a.CODE, b.NAME, b.FILENAME, b.LINE_NUMBER LIMIT 50;\n\
         // 4. Cross-TU reaching-definition / taint flow\n\
         MATCH p=(src:CALL)-[:REACHING_DEF*1..6]->(dst:CALL) RETURN p LIMIT 25;\n\
         // 5. Method containment & call arguments (Joern CPG 1.1 CONTAINS & ARGUMENT)\n\
         MATCH (m:METHOD)-[:CONTAINS]->(c:CALL)-[:ARGUMENT]->(a) RETURN m.FULL_NAME, c.NAME, a.CODE, a.ARGUMENT_INDEX LIMIT 50;\n\
         // 6. Post-dominator tree (Joern CPG 1.1 POST_DOMINATE)\n\
         MATCH (a)-[:POST_DOMINATE]->(b:CALL) RETURN a.CODE, b.NAME, b.FILENAME, b.LINE_NUMBER LIMIT 50;\n",
    )?;

    // Precompute per-TU line tables, escaped filenames, and AST ORDER / ARGUMENT_INDEX in parallel
    let (line_tables, ((order_arr, arg_idx_arr), names)) = rayon::join(
        || build_line_tables(tu_files, project_root),
        || rayon::join(|| compute_order_and_arg_idx(graph), || JoernNames::compute(graph)),
    );
    let ast = graph.edge_layer_raw(EdgeLayer::Ast.as_u32());

    let escaped_files: Vec<Vec<u8>> = tu_files
        .iter()
        .map(|f| {
            let mut b = Vec::with_capacity(f.len() + 2);
            write_csv_escaped(&mut b, f);
            b
        })
        .collect();

    let mut total_bytes = nodes_header.len() + edges_header.len();

    // 2. Parallel format + parallel `pwrite` for `nodes_data.csv`
    const NODE_CHUNK: usize = 32_768;
    let node_file = File::create(out_dir.join("nodes_data.csv"))?;
    let node_indices: Vec<u32> = (0..n as u32).collect();
    let threads = rayon::current_num_threads().max(1);
    let super_batch = NODE_CHUNK * threads * 4;
    let mut node_written = 0usize;

    for batch in node_indices.chunks(super_batch) {
        let chunks: Vec<Vec<u8>> = batch
            .par_chunks(NODE_CHUNK)
            .map(|chunk| {
                let mut buf = Vec::with_capacity(chunk.len() * 112);
                let mut ib = itoa::Buffer::new();
                for &nid in chunk {
                    let i = nid as usize;
                    let k = kinds[i];
                    let fl = flags[i];
                    let sp = spans[i];
                    let sym_str = graph.symbol_str(syms[i]);
                    let short_name = sym_str.rsplit("::").next().unwrap_or(sym_str);
                    let ty_str = graph.symbol_str(types[i]);
                    let is_call = is_call_kind(k);
                    let op = if is_call { operator_name(graph, ast.as_ref(), nid) } else { None };
                    let method_full = names.method_full_name(nid);

                    // id:ID
                    buf.extend_from_slice(ib.format(nid).as_bytes());
                    buf.push(b',');
                    // :LABEL (Joern CPG 1.1)
                    buf.extend_from_slice(NodeKind::flatgraph_label(k).as_bytes());
                    buf.push(b',');
                    // NAME
                    write_csv_escaped(&mut buf, op.unwrap_or(short_name));
                    buf.push(b',');
                    // FULL_NAME
                    write_csv_escaped(&mut buf, op.or(method_full).unwrap_or(sym_str));
                    buf.push(b',');
                    // CODE
                    write_csv_escaped(&mut buf, sym_str);
                    buf.push(b',');
                    // TYPE_FULL_NAME
                    if ty_str.is_empty() {
                        buf.extend_from_slice(b"ANY");
                    } else {
                        write_csv_escaped(&mut buf, ty_str);
                    }
                    buf.push(b',');
                    // FILENAME
                    if let Some(ef) = escaped_files.get(sp.file_id as usize) {
                        buf.extend_from_slice(ef);
                    } else {
                        buf.extend_from_slice(b"tu_");
                        buf.extend_from_slice(ib.format(sp.file_id).as_bytes());
                    }
                    buf.push(b',');
                    // LINE_NUMBER, COLUMN_NUMBER
                    let (ln, col) = line_tables
                        .get(sp.file_id as usize)
                        .map(|nls| offset_to_line_col(nls, sp.start_byte))
                        .unwrap_or((-1, -1));
                    buf.extend_from_slice(ib.format(ln).as_bytes());
                    buf.push(b',');
                    buf.extend_from_slice(ib.format(col).as_bytes());
                    buf.push(b',');
                    // OFFSET, OFFSET_END
                    buf.extend_from_slice(ib.format(sp.start_byte).as_bytes());
                    buf.push(b',');
                    buf.extend_from_slice(ib.format(sp.start_byte.saturating_add(sp.len)).as_bytes());
                    buf.push(b',');
                    // ORDER, ARGUMENT_INDEX
                    buf.extend_from_slice(ib.format(order_arr[i]).as_bytes());
                    buf.push(b',');
                    buf.extend_from_slice(ib.format(arg_idx_arr[i]).as_bytes());
                    buf.push(b',');
                    // IS_EXTERNAL
                    let is_ext = (k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8())
                        && (fl & NodeFlags::IS_DEFINITION) == 0;
                    buf.extend_from_slice(if is_ext { b"true," } else { b"false," });
                    // DISPATCH_TYPE
                    let is_dyn = (fl & (NodeFlags::IS_VIRTUAL | NodeFlags::IS_INDIRECT)) != 0;
                    buf.extend_from_slice(if is_dyn {
                        b"DYNAMIC_DISPATCH,"
                    } else {
                        b"STATIC_DISPATCH,"
                    });
                    // SIGNATURE (a METHOD's, or that of the METHOD a CALL calls)
                    write_csv_escaped(&mut buf, names.signature(nid).unwrap_or(""));
                    buf.push(b',');
                    // METHOD_FULL_NAME (CALL only)
                    if is_call {
                        write_csv_escaped(&mut buf, op.or(names.called_full_name(nid)).unwrap_or(sym_str));
                    }
                    buf.push(b'\n');
                }
                buf
            })
            .collect();
        node_written += write_chunks_parallel(&node_file, node_written as u64, &chunks)?;
    }
    total_bytes += node_written;

    // 3. Zero-allocation parallel format + parallel `pwrite` for `edges_data.csv` across all CSR layers
    //    + Joern CPG 1.1 `DOMINATE` immediate dominator edges
    let edge_file = File::create(out_dir.join("edges_data.csv"))?;
    let mut edge_written = 0usize;
    let mut total_edges = 0usize;

    for layer_id in graph.edge_layers_present() {
        let Some(csr) = graph.edge_layer_raw(layer_id) else {
            continue;
        };
        if csr.num_edges() == 0 {
            continue;
        }
        total_edges += csr.num_edges();
        let edge_label = EdgeLayer::flatgraph_label(layer_id).as_bytes();

        for batch in node_indices.chunks(super_batch) {
            let chunks: Vec<Vec<u8>> = batch
                .par_chunks(NODE_CHUNK)
                .map(|chunk| {
                    let mut buf = Vec::with_capacity(chunk.len() * 48);
                    let mut ib = itoa::Buffer::new();
                    let mut u_stack = [0u8; 12];
                    for &u in chunk {
                        let nbrs = csr.neighbors(NodeId(u));
                        if nbrs.is_empty() {
                            continue;
                        }
                        let u_bytes = ib.format(u).as_bytes();
                        let u_len = u_bytes.len();
                        u_stack[..u_len].copy_from_slice(u_bytes);
                        for &v in nbrs {
                            buf.extend_from_slice(&u_stack[..u_len]);
                            buf.push(b',');
                            buf.extend_from_slice(ib.format(v.0).as_bytes());
                            buf.push(b',');
                            buf.extend_from_slice(edge_label);
                            buf.push(b'\n');
                        }
                    }
                    buf
                })
                .collect();
            edge_written += write_chunks_parallel(&edge_file, edge_written as u64, &chunks)?;
        }
    }

    // Emit Joern CPG 1.1 derived edges (DOMINATE, POST_DOMINATE, ARGUMENT, CONTAINS) in parallel
    let ((dom_edges, pdom_edges), (arg_edges, contains_edges)) = rayon::join(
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
    );
    for (label_suffix, edges_vec) in [
        (&b",DOMINATE\n"[..], &dom_edges),
        (&b",POST_DOMINATE\n"[..], &pdom_edges),
        (&b",ARGUMENT\n"[..], &arg_edges),
        (&b",CONTAINS\n"[..], &contains_edges),
    ] {
        if edges_vec.is_empty() {
            continue;
        }
        total_edges += edges_vec.len();
        const DERIVED_CHUNK: usize = 32_768;
        let chunks: Vec<Vec<u8>> = edges_vec
            .par_chunks(DERIVED_CHUNK)
            .map(|chunk| {
                let mut buf = Vec::with_capacity(chunk.len() * 28);
                let mut ib = itoa::Buffer::new();
                for &(u, v) in chunk {
                    buf.extend_from_slice(ib.format(u).as_bytes());
                    buf.push(b',');
                    buf.extend_from_slice(ib.format(v).as_bytes());
                    buf.extend_from_slice(label_suffix);
                }
                buf
            })
            .collect();
        edge_written += write_chunks_parallel(&edge_file, edge_written as u64, &chunks)?;
    }

    total_bytes += edge_written;

    let _ = (&node_file).flush();
    let _ = (&edge_file).flush();

    Ok(Neo4jExportStats {
        num_nodes: n,
        num_edges: total_edges,
        total_bytes,
        elapsed: t0.elapsed(),
    })
}
