use anyhow::Result;
use cpg_core::{EdgeLayer, MmapGraph, NodeId, NodeKind};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

fn sanitize_id(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        "anon".to_string()
    } else {
        out
    }
}

/// Exports STM transitions, Message Flows, and Indirect/Direct Call edges to a Mermaid diagram.
pub fn export_mermaid(graph: &MmapGraph, out_path: impl AsRef<Path>, max_edges: usize) -> Result<usize> {
    let file = File::create(out_path)?;
    let mut w = BufWriter::new(file);
    let mut written = 0usize;

    let kinds = graph.node_kinds();
    let syms = graph.node_syms();

    writeln!(w, "flowchart LR")?;

    // 1. STM State Transitions
    if let Some(stm) = graph.edge_layer(EdgeLayer::StateTransition) {
        for u in 0..graph.num_nodes() {
            if written >= max_edges {
                break;
            }
            for &v in stm.neighbors(NodeId(u as u32)) {
                if written >= max_edges {
                    break;
                }
                let u_lbl = graph.symbol_str(syms[u]);
                let v_lbl = graph.symbol_str(syms[v.0 as usize]);
                writeln!(
                    w,
                    "  N{}[\"{}: {}\"] -->|STM| N{}[\"{}: {}\"]",
                    u,
                    NodeKind::name(kinds[u]),
                    u_lbl.replace('"', "'"),
                    v.0,
                    NodeKind::name(kinds[v.0 as usize]),
                    v_lbl.replace('"', "'")
                )?;
                written += 1;
            }
        }
    }

    // 2. Message Flows
    if let Some(msg) = graph.edge_layer(EdgeLayer::MsgFlow) {
        for u in 0..graph.num_nodes() {
            if written >= max_edges {
                break;
            }
            for &v in msg.neighbors(NodeId(u as u32)) {
                if written >= max_edges {
                    break;
                }
                let u_lbl = graph.symbol_str(syms[u]);
                let v_lbl = graph.symbol_str(syms[v.0 as usize]);
                writeln!(
                    w,
                    "  N{}[\"{}\"] -.->|MSG| N{}[\"{}\"]",
                    u,
                    u_lbl.replace('"', "'"),
                    v.0,
                    v_lbl.replace('"', "'")
                )?;
                written += 1;
            }
        }
    }

    // 3. Indirect Calls (Function Pointer Tables / Ops / vtable)
    if let Some(icall) = graph.edge_layer(EdgeLayer::IndirectCall) {
        for u in 0..graph.num_nodes() {
            if written >= max_edges {
                break;
            }
            for &v in icall.neighbors(NodeId(u as u32)) {
                if written >= max_edges {
                    break;
                }
                let u_lbl = graph.symbol_str(syms[u]);
                let v_lbl = graph.symbol_str(syms[v.0 as usize]);
                writeln!(
                    w,
                    "  N{}[\"{}\"] ==>|INDIRECT_CALL| N{}[\"{}\"]",
                    u,
                    u_lbl.replace('"', "'"),
                    v.0,
                    v_lbl.replace('"', "'")
                )?;
                written += 1;
            }
        }
    }

    w.flush()?;
    Ok(written)
}

/// Exports IndirectCall, MsgFlow, and StateTransition edges to Graphviz DOT format.
pub fn export_dot(graph: &MmapGraph, out_path: impl AsRef<Path>, max_edges: usize) -> Result<usize> {
    let file = File::create(out_path)?;
    let mut w = BufWriter::new(file);
    let syms = graph.node_syms();
    let mut written = 0usize;

    writeln!(w, "digraph CPG {{")?;
    writeln!(w, "  rankdir=LR;")?;

    let layers = [
        (EdgeLayer::StateTransition, "STM", "blue"),
        (EdgeLayer::MsgFlow, "MSG", "darkgreen"),
        (EdgeLayer::IndirectCall, "INDIRECT_CALL", "darkorange"),
    ];

    for (layer, label, color) in layers {
        if let Some(csr) = graph.edge_layer(layer) {
            for u in 0..graph.num_nodes() {
                if written >= max_edges {
                    break;
                }
                for &v in csr.neighbors(NodeId(u as u32)) {
                    if written >= max_edges {
                        break;
                    }
                    let us = sanitize_id(graph.symbol_str(syms[u]));
                    let vs = sanitize_id(graph.symbol_str(syms[v.0 as usize]));
                    writeln!(
                        w,
                        "  \"n{}_{}\" -> \"n{}_{}\" [label=\"{}\", color=\"{}\"];",
                        u, us, v.0, vs, label, color
                    )?;
                    written += 1;
                }
            }
        }
    }

    writeln!(w, "}}")?;
    w.flush()?;
    Ok(written)
}
