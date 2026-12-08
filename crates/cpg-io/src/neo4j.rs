//! Blazing-fast parallel `pwrite` Neo4j bulk-import CSV exporter (`neo4j-admin database import`).
//! Produces Joern-compatible `neo4jcsv` files:
//! - `nodes_header.csv` + `nodes_data.csv`
//! - `edges_header.csv` + `edges_data.csv`
//! - `import.sh` (ready-to-run `neo4j-admin database import full` script)

use crate::ndjson::write_chunks_parallel;
use anyhow::Result;
use cpg_core::{EdgeLayer, MmapGraph, NodeId, NodeKind};
use rayon::prelude::*;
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

/// Exports the entire `MmapGraph` (all nodes & all CSR edge layers) to Neo4j bulk-import CSV
/// using parallel chunk formatting (`itoa` + zero-alloc CSV escaping) and parallel `pwrite`.
pub fn export_neo4j_csv_parallel(
    graph: &MmapGraph,
    out_dir: impl AsRef<Path>,
) -> Result<Neo4jExportStats> {
    let t0 = Instant::now();
    let out_dir = out_dir.as_ref();
    fs::create_dir_all(out_dir)?;

    let n = graph.num_nodes();
    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let types = graph.node_types();
    let spans = graph.node_spans();

    // 1. Write headers & import script
    let nodes_header = b":ID,:LABEL,name:string,type:string,file_id:int,offset:int,len:int\n";
    let edges_header = b":START_ID,:END_ID,:TYPE\n";
    fs::write(out_dir.join("nodes_header.csv"), nodes_header)?;
    fs::write(out_dir.join("edges_header.csv"), edges_header)?;
    fs::write(
        out_dir.join("import.sh"),
        "#!/usr/bin/env bash\nset -euo pipefail\nDIR=\"$(cd \"$(dirname \"$0\")\" && pwd)\"\nneo4j-admin database import full cpg \\\n  --nodes=\"$DIR/nodes_header.csv,$DIR/nodes_data.csv\" \\\n  --relationships=\"$DIR/edges_header.csv,$DIR/edges_data.csv\" \\\n  --overwrite-destination=true\n",
    )?;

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
                let mut buf = Vec::with_capacity(chunk.len() * 56);
                let mut ib = itoa::Buffer::new();
                for &nid in chunk {
                    let i = nid as usize;
                    let sp = spans[i];
                    buf.extend_from_slice(ib.format(nid).as_bytes());
                    buf.push(b',');
                    buf.extend_from_slice(NodeKind::flatgraph_label(kinds[i]).as_bytes());
                    buf.push(b',');
                    write_csv_escaped(&mut buf, graph.symbol_str(syms[i]));
                    buf.push(b',');
                    write_csv_escaped(&mut buf, graph.symbol_str(types[i]));
                    buf.push(b',');
                    buf.extend_from_slice(ib.format(sp.file_id).as_bytes());
                    buf.push(b',');
                    buf.extend_from_slice(ib.format(sp.start_byte).as_bytes());
                    buf.push(b',');
                    buf.extend_from_slice(ib.format(sp.len).as_bytes());
                    buf.push(b'\n');
                }
                buf
            })
            .collect();
        node_written += write_chunks_parallel(&node_file, node_written as u64, &chunks)?;
    }
    total_bytes += node_written;

    // 3. Parallel format + parallel `pwrite` for `edges_data.csv` across all CSR layers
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
                    let mut buf = Vec::with_capacity(chunk.len() * 40);
                    let mut ib = itoa::Buffer::new();
                    for &u in chunk {
                        let nbrs = csr.neighbors(NodeId(u));
                        if nbrs.is_empty() {
                            continue;
                        }
                        let u_str = ib.format(u).as_bytes().to_vec();
                        for &v in nbrs {
                            buf.extend_from_slice(&u_str);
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
    total_bytes += edge_written;

    // Ensure files are flushed
    let _ = (&node_file).flush();
    let _ = (&edge_file).flush();

    Ok(Neo4jExportStats {
        num_nodes: n,
        num_edges: total_edges,
        total_bytes,
        elapsed: t0.elapsed(),
    })
}
