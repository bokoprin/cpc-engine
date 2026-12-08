use crate::ndjson::{write_chunks_parallel, write_json_escaped};
use anyhow::Result;
use cpg_core::NodeId;
use rayon::prelude::*;
use std::fs::File;
use std::io::Write;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct Finding {
    pub rule_id: String,
    pub message: String,
    pub file_uri: String,
    pub byte_offset: u32,
    pub byte_length: u32,
    pub node_id: NodeId,
}

/// High-speed parallel SARIF 2.1.0 writer using parallel formatting + parallel `pwrite`.
pub fn export_findings_sarif_parallel(
    tool_name: &str,
    findings: &[Finding],
    out_path: impl AsRef<Path>,
) -> Result<usize> {
    const CHUNK_SIZE: usize = 16_384;
    let mut file = File::create(out_path)?;

    let mut header = Vec::with_capacity(256);
    header.extend_from_slice(
        b"{\"version\":\"2.1.0\",\"$schema\":\"https://json.schemastore.org/sarif-2.1.0.json\",\"runs\":[{\"tool\":{\"driver\":{\"name\":\"",
    );
    write_json_escaped(&mut header, tool_name);
    header.extend_from_slice(b"\"}},\"results\":[");
    file.write_all(&header)?;

    let mut chunks: Vec<Vec<u8>> = findings
        .par_chunks(CHUNK_SIZE)
        .enumerate()
        .map(|(chunk_idx, chunk)| {
            let mut buf = Vec::with_capacity(chunk.len() * 192);
            let mut int_buf = itoa::Buffer::new();
            for (local_idx, f) in chunk.iter().enumerate() {
                if chunk_idx > 0 || local_idx > 0 {
                    buf.push(b',');
                }
                buf.extend_from_slice(b"{\"ruleId\":\"");
                write_json_escaped(&mut buf, &f.rule_id);
                buf.extend_from_slice(b"\",\"message\":{\"text\":\"");
                write_json_escaped(&mut buf, &f.message);
                buf.extend_from_slice(
                    b"\"},\"locations\":[{\"physicalLocation\":{\"artifactLocation\":{\"uri\":\"",
                );
                write_json_escaped(&mut buf, &f.file_uri);
                buf.extend_from_slice(b"\"},\"region\":{\"byteOffset\":");
                buf.extend_from_slice(int_buf.format(f.byte_offset).as_bytes());
                buf.extend_from_slice(b",\"byteLength\":");
                buf.extend_from_slice(int_buf.format(f.byte_length).as_bytes());
                buf.extend_from_slice(b"}}}],\"properties\":{\"nodeId\":");
                buf.extend_from_slice(int_buf.format(f.node_id.0).as_bytes());
                buf.extend_from_slice(b"}}");
            }
            buf
        })
        .collect();

    chunks.push(b"]}]}\n".to_vec());
    let body_bytes = write_chunks_parallel(&file, header.len() as u64, &chunks)?;
    Ok(header.len() + body_bytes)
}

/// Resolves byte offset to 1-based (line, col) using binary search over newline positions.
pub fn resolve_line_col(newline_offsets: &[u32], byte_off: u32) -> (u32, u32) {
    let idx = newline_offsets.partition_point(|&nl| nl < byte_off);
    let line = (idx + 1) as u32;
    let line_start = if idx == 0 { 0 } else { newline_offsets[idx - 1] + 1 };
    let col = byte_off.saturating_sub(line_start) + 1;
    (line, col)
}

/// Builds a newline byte-offset index for a source file in O(file_len).
pub fn build_newline_index(bytes: &[u8]) -> Vec<u32> {
    let mut out = Vec::with_capacity(bytes.len() / 40);
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'\n' {
            out.push(i as u32);
        }
    }
    out
}
