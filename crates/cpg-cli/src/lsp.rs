//! Minimal JSON-RPC 2.0 Language Server Protocol (LSP) server over stdio.
//! Supports `initialize`, `textDocument/didOpen`, `textDocument/didSave` (publishes SARIF diagnostics),
//! `shutdown`, and `exit`.

use anyhow::{bail, Result};
use serde_json::{json, Value};
use std::fs;
use std::io::{self, BufRead, Read, Write};
use std::path::Path;

const MAX_LSP_CONTENT_LEN: usize = 16 * 1024 * 1024;

fn load_sarif(sarif_path: &Path) -> Value {
    if !sarif_path.exists() {
        return json!({"runs": []});
    }
    fs::read_to_string(sarif_path)
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_else(|| json!({"runs": []}))
}

fn uri_matches_sarif_path(doc_uri: &str, sarif_uri: &str) -> bool {
    if doc_uri.is_empty() || sarif_uri.is_empty() {
        return false;
    }
    let norm_doc = doc_uri.replace('\\', "/");
    let norm_sarif = sarif_uri.replace('\\', "/");
    let norm_sarif = norm_sarif.trim_start_matches("./");
    if norm_doc == norm_sarif {
        return true;
    }
    if let Some(prefix) = norm_doc.strip_suffix(norm_sarif) {
        return prefix.is_empty() || prefix.ends_with('/');
    }
    false
}

fn sarif_level_to_lsp_severity(level: Option<&str>) -> u64 {
    match level.unwrap_or("warning") {
        "error" => 1,
        "warning" => 2,
        "note" => 3,
        _ => 2,
    }
}

fn sarif_region_to_lsp_range(region: Option<&Value>) -> Value {
    let start_line = region
        .and_then(|r| r.get("startLine"))
        .and_then(|v| v.as_u64())
        .unwrap_or(1)
        .saturating_sub(1);
    let start_col = region
        .and_then(|r| r.get("startColumn"))
        .and_then(|v| v.as_u64())
        .unwrap_or(1)
        .saturating_sub(1);
    let end_line = region
        .and_then(|r| r.get("endLine"))
        .and_then(|v| v.as_u64())
        .map(|l| l.saturating_sub(1))
        .unwrap_or(start_line);
    let end_col = region
        .and_then(|r| r.get("endColumn"))
        .and_then(|v| v.as_u64())
        .map(|c| c.saturating_sub(1))
        .unwrap_or(start_col + 1);
    json!({
        "start": {"line": start_line, "character": start_col},
        "end": {"line": end_line, "character": end_col}
    })
}

pub fn run_lsp_server(sarif_path: &Path) -> Result<()> {
    let mut sarif_val = load_sarif(sarif_path);

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();

    loop {
        let mut content_len: usize = 0;
        let mut line = String::new();
        loop {
            line.clear();
            let n = reader.read_line(&mut line)?;
            if n == 0 {
                return Ok(());
            }
            let trimmed = line.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some((k, v)) = trimmed.split_once(':') {
                if k.trim().eq_ignore_ascii_case("content-length") {
                    content_len = v.trim().parse().unwrap_or(0);
                }
            }
        }
        if content_len == 0 {
            continue;
        }
        if content_len > MAX_LSP_CONTENT_LEN {
            bail!(
                "LSP Content-Length {} exceeds maximum allowed ({})",
                content_len,
                MAX_LSP_CONTENT_LEN
            );
        }
        let mut body = vec![0u8; content_len];
        reader.read_exact(&mut body)?;
        let msg: Value = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                let err_resp = json!({
                    "jsonrpc": "2.0",
                    "id": Value::Null,
                    "error": {
                        "code": -32700,
                        "message": format!("Parse error: {}", e)
                    }
                });
                write_lsp(&mut writer, &err_resp)?;
                continue;
            }
        };
        let method = msg.get("method").and_then(|m| m.as_str()).unwrap_or("");
        let id = msg.get("id").cloned();

        match method {
            "initialize" => {
                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": {
                        "capabilities": {
                            "textDocumentSync": 1
                        },
                        "serverInfo": {
                            "name": "cpg-engine-lsp",
                            "version": "0.3.0"
                        }
                    }
                });
                write_lsp(&mut writer, &resp)?;
            }
            "textDocument/didOpen" | "textDocument/didSave" => {
                if method == "textDocument/didSave" {
                    sarif_val = load_sarif(sarif_path);
                }
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(|u| u.as_str())
                    .unwrap_or("");
                let mut diags = Vec::new();
                if let Some(results) = sarif_val.pointer("/runs/0/results").and_then(|r| r.as_array())
                {
                    for r in results {
                        let f_uri = r
                            .pointer("/locations/0/physicalLocation/artifactLocation/uri")
                            .and_then(|u| u.as_str())
                            .unwrap_or("");
                        if uri_matches_sarif_path(uri, f_uri) {
                            let rule = r.get("ruleId").and_then(|x| x.as_str()).unwrap_or("CPG");
                            let text = r
                                .pointer("/message/text")
                                .and_then(|x| x.as_str())
                                .unwrap_or("");
                            let severity =
                                sarif_level_to_lsp_severity(r.get("level").and_then(|x| x.as_str()));
                            let range = sarif_region_to_lsp_range(
                                r.pointer("/locations/0/physicalLocation/region"),
                            );
                            diags.push(json!({
                                "range": range,
                                "severity": severity,
                                "code": rule,
                                "source": "cpg-engine",
                                "message": text
                            }));
                        }
                    }
                }
                let notif = json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/publishDiagnostics",
                    "params": {
                        "uri": uri,
                        "diagnostics": diags
                    }
                });
                write_lsp(&mut writer, &notif)?;
            }
            "shutdown" => {
                let resp = json!({"jsonrpc": "2.0", "id": id, "result": Value::Null});
                write_lsp(&mut writer, &resp)?;
            }
            "exit" => return Ok(()),
            _ => {
                // Only respond to requests (messages with an `id`); notifications get no response.
                if let Some(req_id) = id {
                    let resp = json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "error": {
                            "code": -32601,
                            "message": format!("Method not found: {}", method)
                        }
                    });
                    write_lsp(&mut writer, &resp)?;
                }
            }
        }
    }
}

fn write_lsp<W: Write>(w: &mut W, msg: &Value) -> Result<()> {
    let body = serde_json::to_string(msg)?;
    write!(w, "Content-Length: {}\r\n\r\n{}", body.len(), body)?;
    w.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uri_matching_respects_path_segment_boundaries() {
        assert!(uri_matches_sarif_path("file:///proj/src/foo.c", "foo.c"));
        assert!(uri_matches_sarif_path("file:///proj/src/foo.c", "src/foo.c"));
        assert!(!uri_matches_sarif_path("file:///proj/src/b_foo.c", "foo.c"));
    }

    #[test]
    fn sarif_region_and_severity_are_mapped_to_lsp() {
        let reg = json!({"startLine": 10, "startColumn": 5, "endLine": 10, "endColumn": 12});
        let range = sarif_region_to_lsp_range(Some(&reg));
        assert_eq!(range["start"]["line"], 9);
        assert_eq!(range["start"]["character"], 4);
        assert_eq!(range["end"]["line"], 9);
        assert_eq!(range["end"]["character"], 11);
        assert_eq!(sarif_level_to_lsp_severity(Some("error")), 1);
        assert_eq!(sarif_level_to_lsp_severity(Some("note")), 3);
    }
}
