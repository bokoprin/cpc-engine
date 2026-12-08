use crate::sarif::Finding;
use anyhow::Result;
use cpg_core::{EdgeLayer, MmapGraph, NodeId, NodeKind};
use serde::Serialize;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

#[derive(Serialize)]
struct UiNode {
    id: u32,
    kind: &'static str,
    sym: String,
    ty: String,
}

#[derive(Serialize)]
struct UiEdge {
    src: u32,
    dst: u32,
    layer: &'static str,
}

#[derive(Serialize)]
struct UiFinding {
    rule: String,
    file: String,
    off: u32,
    msg: String,
}

/// Generates a self-contained interactive HTML5 Graph & Findings Explorer (`graph_explorer.html`).
pub fn export_interactive_webui(
    project_name: &str,
    graph: &MmapGraph,
    findings: &[Finding],
    out_path: impl AsRef<Path>,
) -> Result<usize> {
    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let types = graph.node_types();

    // Collect key architectural edges (STM, MsgFlow, IndirectCall, plus top Direct Calls)
    let mut ui_edges: Vec<UiEdge> = Vec::new();
    let mut active_nodes: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let focus_layers = [
        (EdgeLayer::StateTransition, "STM", 500usize),
        (EdgeLayer::MsgFlow, "MSG", 500usize),
        (EdgeLayer::IndirectCall, "INDIRECT_CALL", 500usize),
        (EdgeLayer::Call, "CALL", 400usize),
    ];

    for (layer, lbl, cap) in focus_layers {
        if let Some(csr) = graph.edge_layer(layer) {
            let mut cnt = 0usize;
            for u in 0..graph.num_nodes() {
                if cnt >= cap {
                    break;
                }
                for &v in csr.neighbors(NodeId(u as u32)) {
                    if cnt >= cap {
                        break;
                    }
                    active_nodes.insert(u as u32);
                    active_nodes.insert(v.0);
                    ui_edges.push(UiEdge {
                        src: u as u32,
                        dst: v.0,
                        layer: lbl,
                    });
                    cnt += 1;
                }
            }
        }
    }

    let ui_nodes: Vec<UiNode> = active_nodes
        .into_iter()
        .map(|id| UiNode {
            id,
            kind: NodeKind::name(kinds[id as usize]),
            sym: graph.symbol_str(syms[id as usize]).to_string(),
            ty: graph.symbol_str(types[id as usize]).to_string(),
        })
        .collect();

    let ui_findings: Vec<UiFinding> = findings
        .iter()
        .take(1000)
        .map(|f| UiFinding {
            rule: f.rule_id.clone(),
            file: f.file_uri.clone(),
            off: f.byte_offset,
            msg: f.message.clone(),
        })
        .collect();

    let nodes_json = serde_json::to_string(&ui_nodes)?;
    let edges_json = serde_json::to_string(&ui_edges)?;
    let findings_json = serde_json::to_string(&ui_findings)?;

    let html = format!(
        r##"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>CPG-Engine Explorer — {proj}</title>
<style>
  body {{ margin:0; font-family: system-ui, -apple-system, sans-serif; background:#0f172a; color:#e2e8f0; display:flex; height:100vh; }}
  #sidebar {{ width:360px; background:#1e293b; border-right:1px solid #334155; display:flex; flex-direction:column; padding:12px; overflow:hidden; }}
  #main {{ flex:1; display:flex; flex-direction:column; overflow:hidden; }}
  h2 {{ margin:0 0 8px 0; font-size:16px; color:#38bdf8; }}
  input, select {{ width:100%; box-sizing:border-box; padding:8px; margin-bottom:8px; background:#0f172a; color:#e2e8f0; border:1px solid #475569; border-radius:6px; }}
  .list {{ flex:1; overflow-y:auto; font-size:12px; }}
  .item {{ padding:6px 8px; border-bottom:1px solid #334155; cursor:pointer; }}
  .item:hover {{ background:#334155; }}
  .badge {{ display:inline-block; padding:1px 6px; border-radius:4px; font-size:10px; font-weight:600; margin-right:6px; }}
  .STM {{ background:#1d4ed8; }} .MSG {{ background:#047857; }} .INDIRECT_CALL {{ background:#c2410c; }} .CALL {{ background:#475569; }}
  #edges {{ flex:1; overflow-y:auto; padding:12px; font-size:13px; }}
  #findings {{ height:38%; border-top:1px solid #334155; overflow-y:auto; padding:12px; background:#0b1220; font-size:12px; }}
  table {{ width:100%; border-collapse:collapse; }}
  th, td {{ text-align:left; padding:5px 8px; border-bottom:1px solid #1e293b; }}
  th {{ color:#94a3b8; position:sticky; top:0; background:#0b1220; }}
</style>
</head>
<body>
<div id="sidebar">
  <h2>CPG-Engine: {proj}</h2>
  <input id="q" placeholder="Filter symbol / rule..." oninput="render()"/>
  <select id="layerSel" onchange="render()">
    <option value="">All Edge Layers</option>
    <option value="STM">STM (State Transitions)</option>
    <option value="MSG">MSG (Message Flow)</option>
    <option value="INDIRECT_CALL">INDIRECT_CALL (FnPtr / Ops / vtable)</option>
    <option value="CALL">CALL (Direct Calls)</option>
  </select>
  <div class="list" id="nodeList"></div>
</div>
<div id="main">
  <div id="edges"></div>
  <div id="findings">
    <h2>Findings ({fcnt})</h2>
    <table><thead><tr><th>Rule</th><th>File:Off</th><th>Message</th></tr></thead><tbody id="ftbody"></tbody></table>
  </div>
</div>
<script>
const NODES = {nodes_json};
const EDGES = {edges_json};
const FINDINGS = {findings_json};
const nodeMap = new Map(NODES.map(n => [n.id, n]));
let selectedId = null;

function esc(s) {{ return String(s).replace(/[&<>"]/g, c => ({{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}}[c])); }}

function render() {{
  const q = document.getElementById('q').value.toLowerCase();
  const layer = document.getElementById('layerSel').value;
  const nl = document.getElementById('nodeList');
  nl.innerHTML = NODES.filter(n => !q || n.sym.toLowerCase().includes(q) || n.kind.toLowerCase().includes(q))
    .slice(0, 300).map(n => `<div class="item" onclick="selectedId=${{n.id}};render()"><span class="badge CALL">${{esc(n.kind)}}</span><b>${{esc(n.sym || ('#'+n.id))}}</b></div>`).join('');

  const el = document.getElementById('edges');
  const filteredEdges = EDGES.filter(e => {{
    if (layer && e.layer !== layer) return false;
    if (selectedId !== null && e.src !== selectedId && e.dst !== selectedId) return false;
    if (q) {{
      const s = nodeMap.get(e.src)?.sym.toLowerCase() || '';
      const d = nodeMap.get(e.dst)?.sym.toLowerCase() || '';
      return s.includes(q) || d.includes(q) || e.layer.toLowerCase().includes(q);
    }}
    return true;
  }});
  el.innerHTML = `<h2>Graph Edges (${{filteredEdges.length}} shown)${{selectedId!==null?' <a href="#" style="color:#38bdf8" onclick="selectedId=null;render()">[clear selection]</a>':''}}</h2>` +
    filteredEdges.slice(0, 300).map(e => {{
      const s = nodeMap.get(e.src), d = nodeMap.get(e.dst);
      return `<div class="item"><span class="badge ${{e.layer}}">${{e.layer}}</span> <b>${{esc(s?.sym||e.src)}}</b> &rarr; <b>${{esc(d?.sym||e.dst)}}</b></div>`;
    }}).join('');

  document.getElementById('ftbody').innerHTML = FINDINGS.filter(f => !q || f.rule.toLowerCase().includes(q) || f.msg.toLowerCase().includes(q) || f.file.toLowerCase().includes(q))
    .slice(0, 300).map(f => `<tr><td><b>${{esc(f.rule)}}</b></td><td>${{esc(f.file)}}:${{f.off}}</td><td>${{esc(f.msg)}}</td></tr>`).join('');
}}
render();
</script>
</body>
</html>"##,
        proj = project_name,
        fcnt = ui_findings.len(),
        nodes_json = nodes_json,
        edges_json = edges_json,
        findings_json = findings_json
    );

    let file = File::create(out_path)?;
    let mut w = BufWriter::new(file);
    w.write_all(html.as_bytes())?;
    w.flush()?;
    Ok(html.len())
}
