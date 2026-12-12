use crate::ndjson::{write_chunks_parallel, write_json_escaped};
use anyhow::Result;
use cpg_core::NodeId;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Confidence {
    Must,
    May,
    Low,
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
            Self::Low => "low",
        }
    }

    pub fn rank(self) -> u8 {
        match self {
            Self::Must => 2,
            Self::May => 1,
            Self::Low => 0,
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

/// Deduplicates identical `(rule_id, file_uri, byte_offset, message)` findings while
/// keeping `Confidence::Must` over `Confidence::May` and preserving deterministic order.
pub fn dedup_findings(findings: Vec<Finding>) -> Vec<Finding> {
    let mut index_by_key: HashMap<(String, String, u32, String), usize> =
        HashMap::with_capacity(findings.len());
    let mut out: Vec<Finding> = Vec::with_capacity(findings.len());
    for f in findings {
        let key = (
            f.rule_id.clone(),
            f.file_uri.clone(),
            f.byte_offset,
            f.message.clone(),
        );
        if let Some(&idx) = index_by_key.get(&key) {
            if f.confidence.rank() > out[idx].confidence.rank() {
                out[idx].confidence = f.confidence;
            }
            if out[idx].code_flow.is_empty() && !f.code_flow.is_empty() {
                out[idx].code_flow = f.code_flow;
            }
        } else {
            index_by_key.insert(key, out.len());
            out.push(f);
        }
    }
    out
}

fn write_region(
    buf: &mut Vec<u8>,
    int_buf: &mut itoa::Buffer,
    line_map: &HashMap<String, Vec<u32>>,
    file_uri: &str,
    byte_offset: u32,
    byte_length: u32,
) {
    buf.extend_from_slice(b"{\"");
    if let Some(nls) = line_map.get(file_uri) {
        let (sl, sc) = resolve_line_col(nls, byte_offset);
        let end_off = byte_offset.saturating_add(byte_length.max(1));
        let (el, ec) = resolve_line_col(nls, end_off);
        buf.extend_from_slice(b"startLine\":");
        buf.extend_from_slice(int_buf.format(sl).as_bytes());
        buf.extend_from_slice(b",\"startColumn\":");
        buf.extend_from_slice(int_buf.format(sc).as_bytes());
        buf.extend_from_slice(b",\"endLine\":");
        buf.extend_from_slice(int_buf.format(el).as_bytes());
        buf.extend_from_slice(b",\"endColumn\":");
        buf.extend_from_slice(int_buf.format(ec).as_bytes());
        buf.extend_from_slice(b",\"byteOffset\":");
    } else {
        buf.extend_from_slice(b"byteOffset\":");
    }
    buf.extend_from_slice(int_buf.format(byte_offset).as_bytes());
    buf.extend_from_slice(b",\"byteLength\":");
    buf.extend_from_slice(int_buf.format(byte_length).as_bytes());
    buf.push(b'}');
}

/// High-speed parallel SARIF 2.1.0 writer using parallel formatting + parallel `pwrite`.
pub fn export_findings_sarif_parallel(
    tool_name: &str,
    findings: &[Finding],
    out_path: impl AsRef<Path>,
) -> Result<usize> {
    export_findings_sarif_with_root(tool_name, findings, None, out_path)
}

/// Parallel SARIF 2.1.0 writer that resolves `byteOffset`/`byteLength` to 1-based
/// `startLine`/`startColumn`/`endLine`/`endColumn` using source files under `source_root`.
pub fn export_findings_sarif_with_root(
    tool_name: &str,
    findings: &[Finding],
    source_root: Option<&Path>,
    out_path: impl AsRef<Path>,
) -> Result<usize> {
    const CHUNK_SIZE: usize = 16_384;

    // Collect unique file URIs across findings and code flows, then index newlines in parallel
    let mut unique_uris: HashSet<&str> = HashSet::new();
    for f in findings {
        if !f.file_uri.is_empty() {
            unique_uris.insert(f.file_uri.as_str());
        }
        for st in &f.code_flow {
            if !st.file_uri.is_empty() {
                unique_uris.insert(st.file_uri.as_str());
            }
        }
    }
    let uri_list: Vec<&str> = unique_uris.into_iter().collect();
    let line_map: HashMap<String, Vec<u32>> = uri_list
        .par_iter()
        .filter_map(|&uri| {
            let candidate = if let Some(root) = source_root {
                let joined = root.join(uri);
                if joined.is_file() {
                    joined
                } else {
                    Path::new(uri).to_path_buf()
                }
            } else {
                Path::new(uri).to_path_buf()
            };
            let bytes = fs::read(&candidate).ok()?;
            Some((uri.to_string(), build_newline_index(&bytes)))
        })
        .collect();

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
            let mut buf = Vec::with_capacity(chunk.len() * 256);
            let mut int_buf = itoa::Buffer::new();
            for (local_idx, f) in chunk.iter().enumerate() {
                if chunk_idx > 0 || local_idx > 0 {
                    buf.push(b',');
                }
                let sarif_level = match f.confidence {
                    Confidence::Must => "error",
                    Confidence::May => "warning",
                    Confidence::Low => "note",
                };
                buf.extend_from_slice(b"{\"ruleId\":\"");
                write_json_escaped(&mut buf, &f.rule_id);
                buf.extend_from_slice(b"\",\"level\":\"");
                buf.extend_from_slice(sarif_level.as_bytes());
                buf.extend_from_slice(b"\",\"message\":{\"text\":\"");
                write_json_escaped(&mut buf, &f.message);
                buf.extend_from_slice(
                    b"\"},\"locations\":[{\"physicalLocation\":{\"artifactLocation\":{\"uri\":\"",
                );
                write_json_escaped(&mut buf, &f.file_uri);
                buf.extend_from_slice(b"\"},\"region\":");
                write_region(
                    &mut buf,
                    &mut int_buf,
                    &line_map,
                    &f.file_uri,
                    f.byte_offset,
                    f.byte_length,
                );
                buf.extend_from_slice(b"}}]");
                if !f.code_flow.is_empty() {
                    buf.extend_from_slice(b",\"codeFlows\":[{\"threadFlows\":[{\"locations\":[");
                    for (si, step) in f.code_flow.iter().enumerate() {
                        if si > 0 {
                            buf.push(b',');
                        }
                        buf.extend_from_slice(
                            b"{\"location\":{\"physicalLocation\":{\"artifactLocation\":{\"uri\":\"",
                        );
                        write_json_escaped(&mut buf, &step.file_uri);
                        buf.extend_from_slice(b"\"},\"region\":");
                        write_region(
                            &mut buf,
                            &mut int_buf,
                            &line_map,
                            &step.file_uri,
                            step.byte_offset,
                            step.byte_length,
                        );
                        buf.extend_from_slice(b"},\"message\":{\"text\":\"");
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sarif_emits_start_line_and_column_with_root() {
        let dir = std::env::temp_dir().join("cpg_sarif_line_test");
        let _ = fs::create_dir_all(&dir);
        let src = b"int main() {\n    int *p = 0;\n    return *p;\n}\n";
        let src_path = dir.join("sample.c");
        fs::write(&src_path, src).unwrap();
        let off = src.windows(2).rposition(|w| w == b"*p").unwrap() as u32;
        let f = Finding::new("CWE-476-NULL-DEREF", "null deref", "sample.c", off, 2, NodeId(1));
        let out_sarif = dir.join("out.sarif");
        export_findings_sarif_with_root("cpg-engine", &[f], Some(&dir), &out_sarif).unwrap();
        let text = fs::read_to_string(&out_sarif).unwrap();
        assert!(text.contains("\"startLine\":3"), "expected startLine:3 in {}", text);
        assert!(text.contains("\"startColumn\":12"), "expected startColumn:12 in {}", text);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn dedup_findings_merges_duplicates_and_keeps_must() {
        let f1 = Finding::new("R1", "msg", "a.c", 10, 4, NodeId(1)).with_confidence(Confidence::May);
        let f2 = Finding::new("R1", "msg", "a.c", 10, 4, NodeId(2)).with_confidence(Confidence::Must);
        let f3 = Finding::new("R1", "msg", "a.c", 20, 4, NodeId(3));
        let out = dedup_findings(vec![f1, f2, f3]);
        assert_eq!(out.len(), 2);
        assert_eq!(out[0].confidence, Confidence::Must);
    }
}
