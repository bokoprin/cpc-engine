use anyhow::Result;
use cpg_core::{MmapGraph, NodeId, NodeKind};
use rayon::prelude::*;
use std::fs::File;
#[cfg(not(unix))]
use std::io::{BufWriter, Write};
use std::path::Path;

/// Writes JSON-escaped string bytes directly into `out` without extra allocations.
#[inline]
pub(crate) fn write_json_escaped(out: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    let mut last = 0usize;
    for (i, &b) in bytes.iter().enumerate() {
        let esc: Option<&[u8]> = match b {
            b'"' => Some(b"\\\""),
            b'\\' => Some(b"\\\\"),
            b'\n' => Some(b"\\n"),
            b'\r' => Some(b"\\r"),
            b'\t' => Some(b"\\t"),
            0x00..=0x1f => Some(b" "),
            _ => None,
        };
        if let Some(rep) = esc {
            if i > last {
                out.extend_from_slice(&bytes[last..i]);
            }
            out.extend_from_slice(rep);
            last = i + 1;
        }
    }
    if last < bytes.len() {
        out.extend_from_slice(&bytes[last..]);
    }
}

/// Writes pre-formatted byte chunks to `file` at `base_offset` using parallel `pwrite` on Unix.
pub(crate) fn write_chunks_parallel(
    file: &File,
    base_offset: u64,
    chunks: &[Vec<u8>],
) -> Result<usize> {
    let mut offsets = Vec::with_capacity(chunks.len());
    let mut acc = base_offset;
    for c in chunks {
        offsets.push(acc);
        acc += c.len() as u64;
    }
    let batch_bytes = (acc - base_offset) as usize;

    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt;
        file.set_len(acc)?;
        chunks
            .par_iter()
            .zip(offsets.par_iter())
            .try_for_each(|(buf, &off)| -> Result<()> {
                if !buf.is_empty() {
                    file.write_all_at(buf, off)?;
                }
                Ok(())
            })?;
    }

    #[cfg(not(unix))]
    {
        let mut w = BufWriter::with_capacity(4 * 1024 * 1024, file);
        for c in chunks {
            w.write_all(c)?;
        }
        w.flush()?;
    }

    Ok(batch_bytes)
}

/// Formats `nodes` into NDJSON in parallel chunks using `itoa` + fast escaping,
/// then writes chunks directly in parallel via `pwrite` (`write_all_at`) on Unix.
pub fn export_nodes_ndjson_parallel(
    graph: &MmapGraph,
    nodes: &[NodeId],
    out_path: impl AsRef<Path>,
) -> Result<usize> {
    const CHUNK_SIZE: usize = 65_536;
    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let spans = graph.node_spans();

    let file = File::create(out_path)?;
    let mut total_bytes = 0usize;

    let threads = rayon::current_num_threads().max(1);
    let super_batch = CHUNK_SIZE * threads * 4;

    for batch in nodes.chunks(super_batch) {
        let formatted_chunks: Vec<Vec<u8>> = batch
            .par_chunks(CHUNK_SIZE)
            .map(|chunk| {
                let mut buf = Vec::with_capacity(chunk.len() * 80);
                let mut int_buf = itoa::Buffer::new();
                for &nid in chunk {
                    let i = nid.0 as usize;
                    let kind_name = NodeKind::name(kinds[i]);
                    let sym_str = graph.symbol_str(syms[i]);
                    let sp = spans[i];

                    buf.extend_from_slice(b"{\"id\":");
                    buf.extend_from_slice(int_buf.format(nid.0).as_bytes());
                    buf.extend_from_slice(b",\"kind\":\"");
                    buf.extend_from_slice(kind_name.as_bytes());
                    buf.extend_from_slice(b"\",\"sym\":\"");
                    write_json_escaped(&mut buf, sym_str);
                    buf.extend_from_slice(b"\",\"file\":");
                    buf.extend_from_slice(int_buf.format(sp.file_id).as_bytes());
                    buf.extend_from_slice(b",\"off\":");
                    buf.extend_from_slice(int_buf.format(sp.start_byte).as_bytes());
                    buf.extend_from_slice(b",\"len\":");
                    buf.extend_from_slice(int_buf.format(sp.len).as_bytes());
                    buf.extend_from_slice(b"}\n");
                }
                buf
            })
            .collect();

        total_bytes += write_chunks_parallel(&file, total_bytes as u64, &formatted_chunks)?;
    }

    Ok(total_bytes)
}
