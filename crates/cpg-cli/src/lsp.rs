//! Minimal JSON-RPC 2.0 Language Server Protocol (LSP) server over stdio.
//! Supports `initialize`, `textDocument/didOpen` (publishes SARIF diagnostics), `shutdown`, `exit`.

use anyhow::Result;
use serde_json::{json, Value};
use std::fs;
use std::io::{self, BufRead, Read, Write};
use std::path::Path;

pub fn run_lsp_server(sarif_path: &Path) -> Result<()> {
    let sarif_val: Value = if sarif_path.exists() {
        serde_json::from_str(&fs::read_to_string(sarif_path)?)?
    } else {
        json!({"runs": []})
    };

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
            if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
                content_len = rest.trim().parse().unwrap_or(0);
            }
        }
        if content_len == 0 {
            continue;
        }
        let mut body = vec![0u8; content_len];
        reader.read_exact(&mut body)?;
        let msg: Value = serde_json::from_slice(&body)?;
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
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(|u| u.as_str())
                    .unwrap_or("");
                let mut diags = Vec::new();
                if let Some(results) = sarif_val.pointer("/runs/0/results").and_then(|r| r.as_array()) {
                    for r in results {
                        let f_uri = r
                            .pointer("/locations/0/physicalLocation/artifactLocation/uri")
                            .and_then(|u| u.as_str())
                            .unwrap_or("");
                        if !f_uri.is_empty() && uri.ends_with(f_uri) {
                            let rule = r.get("ruleId").and_then(|x| x.as_str()).unwrap_or("CPG");
                            let text = r.pointer("/message/text").and_then(|x| x.as_str()).unwrap_or("");
                            diags.push(json!({
                                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}},
                                "severity": 2,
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
            _ => {}
        }
    }
}

fn write_lsp<W: Write>(w: &mut W, msg: &Value) -> Result<()> {
    let body = serde_json::to_string(msg)?;
    write!(w, "Content-Length: {}\r\n\r\n{}", body.len(), body)?;
    w.flush()?;
    Ok(())
}
