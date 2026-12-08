use crate::ndjson::{write_chunks_parallel, write_json_escaped};
use anyhow::Result;
use cpg_core::NodeId;
use rayon::prelude::*;
use std::fs::File;
use std::io::Write;
use std::path::Path;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Confidence {
    Must,
    May,
}

impl Default for Confidence {
    fn default() -> Self {
        Self::May
    }
}

impl Confidence {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Must => "must",
            Self::May => "may",
        }
    }
}

#[derive(Debug, Clone)]
pub struct TraceStep {
    pub file_uri: String,
    pub byte_offset: u32,
    pub byte_length: u32,
    pub message: String,
    pub node_id: NodeId,
}

#[derive(Debug, Clone)]
pub struct Finding {
    pub rule_id: String,
    pub message: String,
    pub file_uri: String,
    pub byte_offset: u32,
    pub byte_length: u32,
    pub node_id: NodeId,
    pub confidence: Confidence,
    pub code_flow: Vec<TraceStep>,
}

impl Finding {
    pub fn new(
        rule_id: impl Into<String>,
        message: impl Into<String>,
        file_uri: impl Into<String>,
        byte_offset: u32,
        byte_length: u32,
        node_id: NodeId,
    ) -> Self {
        Self {
            rule_id: rule_id.into(),
            message: message.into(),
            file_uri: file_uri.into(),
            byte_offset,
            byte_length,
            node_id,
            confidence: Confidence::May,
            code_flow: Vec::new(),
        }
    }

    pub fn with_confidence(mut self, confidence: Confidence) -> Self {
        self.confidence = confidence;
        self
    }

    pub fn with_code_flow(mut self, code_flow: Vec<TraceStep>) -> Self {
        self.code_flow = code_flow;
        self
    }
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
                buf.extend_from_slice(b"}}}]");
                if !f.code_flow.is_empty() {
                    buf.extend_from_slice(b",\"codeFlows\":[{\"threadFlows\":[{\"locations\":[");
                    for (si, step) in f.code_flow.iter().enumerate() {
                        if si > 0 {
                            buf.push(b',');
                        }
                        buf.extend_from_slice(b"{\"location\":{\"physicalLocation\":{\"artifactLocation\":{\"uri\":\"");
                        write_json_escaped(&mut buf, &step.file_uri);
                        buf.extend_from_slice(b"\"},\"region\":{\"byteOffset\":");
                        buf.extend_from_slice(int_buf.format(step.byte_offset).as_bytes());
                        buf.extend_from_slice(b",\"byteLength\":");
                        buf.extend_from_slice(int_buf.format(step.byte_length).as_bytes());
                        buf.extend_from_slice(b"}},\"message\":{\"text\":\"");
                        write_json_escaped(&mut buf, &step.message);
                        buf.extend_from_slice(b"\"}}}");
                    }
                    buf.extend_from_slice(b"]}]}]");
                }
                buf.extend_from_slice(b",\"properties\":{\"nodeId\":");
                buf.extend_from_slice(int_buf.format(f.node_id.0).as_bytes());
                buf.extend_from_slice(b",\"confidence\":\"");
                buf.extend_from_slice(f.confidence.as_str().as_bytes());
                buf.extend_from_slice(b"\"}}");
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
