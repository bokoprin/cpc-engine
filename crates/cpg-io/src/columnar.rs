use crate::ndjson::write_chunks_parallel;
use anyhow::Result;
use cpg_core::{MmapGraph, NodeId, NodeKind};
use rayon::prelude::*;
use std::fs::File;
use std::io::Write;
use std::path::Path;

/// Ultra-fast parallel TSV exporter directly ingestible by DuckDB (`read_csv_auto(..., delim='\t')`)
/// or Polars without JSON escaping overhead.
pub fn export_nodes_tsv_parallel(
    graph: &MmapGraph,
    nodes: &[NodeId],
    out_path: impl AsRef<Path>,
) -> Result<usize> {
    const CHUNK_SIZE: usize = 65_536;
    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let spans = graph.node_spans();

    let mut file = File::create(out_path)?;
    let header = b"id\tkind\tsym\tfile_id\tstart_byte\tlen\n";
    file.write_all(header)?;
    let mut total_bytes = header.len();

    let threads = rayon::current_num_threads().max(1);
    let super_batch = CHUNK_SIZE * threads * 4;

    for batch in nodes.chunks(super_batch) {
        let chunks: Vec<Vec<u8>> = batch
            .par_chunks(CHUNK_SIZE)
            .map(|chunk| {
                let mut buf = Vec::with_capacity(chunk.len() * 48);
                let mut int_buf = itoa::Buffer::new();
                for &nid in chunk {
                    let i = nid.0 as usize;
                    let sp = spans[i];
                    buf.extend_from_slice(int_buf.format(nid.0).as_bytes());
                    buf.push(b'\t');
                    buf.extend_from_slice(NodeKind::name(kinds[i]).as_bytes());
                    buf.push(b'\t');
                    buf.extend_from_slice(graph.symbol_str(syms[i]).as_bytes());
                    buf.push(b'\t');
                    buf.extend_from_slice(int_buf.format(sp.file_id).as_bytes());
                    buf.push(b'\t');
                    buf.extend_from_slice(int_buf.format(sp.start_byte).as_bytes());
                    buf.push(b'\t');
                    buf.extend_from_slice(int_buf.format(sp.len).as_bytes());
                    buf.push(b'\n');
                }
                buf
            })
            .collect();

        total_bytes += write_chunks_parallel(&file, total_bytes as u64, &chunks)?;
    }

    Ok(total_bytes)
}
