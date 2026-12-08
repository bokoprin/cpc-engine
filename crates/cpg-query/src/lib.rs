//! Declarative graph / Datalog-style pipeline query engine operating directly on `MmapGraph`.
//!
//! Example queries:
//! - `NODES(kind=FunctionDecl)`
//! - `CALLS(name='memcpy') | BACKWARD(layer=Call+IndirectCall+MsgFlow, depth=6)`
//! - `NODES(kind=State) | REACH(layer=StateTransition+IndirectCall, depth=8)`
//! - `NODES(name~='uv_async') | OUT(layer=MsgFlow) | LIMIT(20)`

pub mod datalog;
pub use datalog::{execute_datalog, DatalogResult};

use anyhow::{bail, Result};
use cpg_core::algo::{backward_slice, build_reverse_csr, forward_slice};
use cpg_core::{EdgeLayer, MmapGraph, NodeId, NodeKind};
use rustc_hash::FxHashSet;

#[derive(Debug, Clone)]
pub struct QueryRow {
    pub node_id: u32,
    pub kind: &'static str,
    pub symbol: String,
    pub ty: String,
    pub file_id: u32,
    pub offset: u32,
}

#[derive(Debug, Clone)]
pub struct QueryResult {
    pub rows: Vec<QueryRow>,
    pub total_matched: usize,
}

fn parse_kind(s: &str) -> Option<NodeKind> {
    match s.to_ascii_lowercase().as_str() {
        "file" | "translationunit" => Some(NodeKind::TranslationUnit),
        "namespace" => Some(NodeKind::Namespace),
        "record" | "recorddecl" | "struct" | "class" => Some(NodeKind::RecordDecl),
        "fn" | "func" | "function" | "functiondecl" | "method" => Some(NodeKind::FunctionDecl),
        "methoddecl" => Some(NodeKind::MethodDecl),
        "param" | "paramdecl" => Some(NodeKind::ParamDecl),
        "var" | "vardecl" | "local" => Some(NodeKind::VarDecl),
        "field" | "fielddecl" => Some(NodeKind::FieldDecl),
        "call" | "callexpr" => Some(NodeKind::CallExpr),
        "state" => Some(NodeKind::State),
        "event" => Some(NodeKind::Event),
        "stm" | "stmtransition" => Some(NodeKind::StmTransition),
        "msg" | "msgchannel" => Some(NodeKind::MsgChannel),
        "case" | "casestmt" => Some(NodeKind::CaseStmt),
        _ => None,
    }
}

fn parse_layers(s: &str) -> Vec<EdgeLayer> {
    let mut out = Vec::new();
    for part in s.split('+') {
        match part.trim().to_ascii_lowercase().as_str() {
            "ast" => out.push(EdgeLayer::Ast),
            "cfg" => out.push(EdgeLayer::Cfg),
            "cdg" => out.push(EdgeLayer::Cdg),
            "call" => out.push(EdgeLayer::Call),
            "indirect" | "indirectcall" => out.push(EdgeLayer::IndirectCall),
            "pointsto" | "pts" => out.push(EdgeLayer::PointsTo),
            "df" | "dataflow" | "reaching_def" => out.push(EdgeLayer::DataFlow),
            "stm" | "statetransition" => out.push(EdgeLayer::StateTransition),
            "msg" | "msgflow" => out.push(EdgeLayer::MsgFlow),
            "all" => return EdgeLayer::ALL.to_vec(),
            _ => {}
        }
    }
    if out.is_empty() {
        out.push(EdgeLayer::Call);
    }
    out
}

fn parse_kv(args_str: &str) -> Vec<(String, String, bool)> {
    // Returns (key, value, is_contains_match)
    let mut out = Vec::new();
    for part in args_str.split(',') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if let Some((k, v)) = p.split_once("~=") {
            out.push((
                k.trim().to_ascii_lowercase(),
                v.trim().trim_matches('\'').trim_matches('"').to_string(),
                true,
            ));
        } else if let Some((k, v)) = p.split_once('=') {
            out.push((
                k.trim().to_ascii_lowercase(),
                v.trim().trim_matches('\'').trim_matches('"').to_string(),
                false,
            ));
        }
    }
    out
}

/// Evaluates a declarative pipeline query directly on `MmapGraph`.
pub fn execute_query(graph: &MmapGraph, query: &str) -> Result<QueryResult> {
    let stages: Vec<&str> = query.split('|').map(|s| s.trim()).filter(|s| !s.is_empty()).collect();
    if stages.is_empty() {
        bail!("empty query");
    }

    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let types = graph.node_types();
    let spans = graph.node_spans();

    let mut current: Vec<NodeId> = Vec::new();
    let mut limit: Option<usize> = None;

    for (idx, stage) in stages.iter().enumerate() {
        let (op_raw, args_raw) = match stage.find('(') {
            Some(pos) if stage.ends_with(')') => (&stage[..pos], &stage[pos + 1..stage.len() - 1]),
            _ => (*stage, ""),
        };
        let op = op_raw.trim().to_ascii_uppercase();
        let kvs = parse_kv(args_raw);

        match op.as_str() {
            "NODES" | "CALLS" | "FUNCS" => {
                let mut target_kind = if op == "CALLS" {
                    Some(NodeKind::CallExpr)
                } else if op == "FUNCS" {
                    Some(NodeKind::FunctionDecl)
                } else {
                    None
                };
                let mut name_eq: Option<String> = None;
                let mut name_sub: Option<String> = None;

                for (k, v, is_sub) in &kvs {
                    match k.as_str() {
                        "kind" => target_kind = parse_kind(v),
                        "name" | "sym" => {
                            if *is_sub {
                                name_sub = Some(v.clone());
                            } else {
                                name_eq = Some(v.clone());
                            }
                        }
                        _ => {}
                    }
                }

                current.clear();
                for i in 0..graph.num_nodes() {
                    if let Some(tk) = target_kind {
                        if kinds[i] != tk.as_u8() {
                            continue;
                        }
                    }
                    if name_eq.is_some() || name_sub.is_some() {
                        let s = graph.symbol_str(syms[i]);
                        if let Some(ref eq) = name_eq {
                            if s != eq {
                                continue;
                            }
                        }
                        if let Some(ref sub) = name_sub {
                            if !s.contains(sub.as_str()) {
                                continue;
                            }
                        }
                    }
                    current.push(NodeId(i as u32));
                }
            }
            "FILTER" => {
                let mut target_kind = None;
                let mut name_eq = None;
                let mut name_sub = None;
                for (k, v, is_sub) in &kvs {
                    match k.as_str() {
                        "kind" => target_kind = parse_kind(v),
                        "name" | "sym" => {
                            if *is_sub {
                                name_sub = Some(v.clone());
                            } else {
                                name_eq = Some(v.clone());
                            }
                        }
                        _ => {}
                    }
                }
                current.retain(|&nid| {
                    let i = nid.0 as usize;
                    if let Some(tk) = target_kind {
                        if kinds[i] != tk.as_u8() {
                            return false;
                        }
                    }
                    let s = graph.symbol_str(syms[i]);
                    if let Some(ref eq) = name_eq {
                        if s != eq {
                            return false;
                        }
                    }
                    if let Some(ref sub) = name_sub {
                        if !s.contains(sub.as_str()) {
                            return false;
                        }
                    }
                    true
                });
            }
            "OUT" => {
                let layers = kvs
                    .iter()
                    .find(|(k, _, _)| k == "layer")
                    .map(|(_, v, _)| parse_layers(v))
                    .unwrap_or_else(|| vec![EdgeLayer::Call]);
                let mut next = Vec::new();
                let mut seen: FxHashSet<NodeId> = FxHashSet::default();
                for l in layers {
                    if let Some(csr) = graph.edge_layer(l) {
                        for &u in &current {
                            for &v in csr.neighbors(u) {
                                if seen.insert(v) {
                                    next.push(v);
                                }
                            }
                        }
                    }
                }
                current = next;
            }
            "IN" => {
                let layers = kvs
                    .iter()
                    .find(|(k, _, _)| k == "layer")
                    .map(|(_, v, _)| parse_layers(v))
                    .unwrap_or_else(|| vec![EdgeLayer::Call]);
                let mut next = Vec::new();
                let mut seen: FxHashSet<NodeId> = FxHashSet::default();
                for l in layers {
                    if let Some(csr) = graph.edge_layer(l) {
                        let rev = build_reverse_csr(csr);
                        let rv = rev.as_view();
                        for &u in &current {
                            for &v in rv.neighbors(u) {
                                if seen.insert(v) {
                                    next.push(v);
                                }
                            }
                        }
                    }
                }
                current = next;
            }
            "REACH" | "FORWARD" => {
                let layers = kvs
                    .iter()
                    .find(|(k, _, _)| k == "layer")
                    .map(|(_, v, _)| parse_layers(v))
                    .unwrap_or_else(|| {
                        vec![
                            EdgeLayer::Call,
                            EdgeLayer::IndirectCall,
                            EdgeLayer::MsgFlow,
                            EdgeLayer::StateTransition,
                            EdgeLayer::DataFlow,
                        ]
                    });
                let depth = kvs
                    .iter()
                    .find(|(k, _, _)| k == "depth")
                    .and_then(|(_, v, _)| v.parse::<usize>().ok())
                    .unwrap_or(8);
                current = forward_slice(graph, &layers, &current, depth);
            }
            "BACKWARD" => {
                let layers = kvs
                    .iter()
                    .find(|(k, _, _)| k == "layer")
                    .map(|(_, v, _)| parse_layers(v))
                    .unwrap_or_else(|| {
                        vec![
                            EdgeLayer::Call,
                            EdgeLayer::IndirectCall,
                            EdgeLayer::MsgFlow,
                            EdgeLayer::StateTransition,
                            EdgeLayer::DataFlow,
                        ]
                    });
                let depth = kvs
                    .iter()
                    .find(|(k, _, _)| k == "depth")
                    .and_then(|(_, v, _)| v.parse::<usize>().ok())
                    .unwrap_or(8);
                let rev_owned: Vec<_> = layers
                    .iter()
                    .filter_map(|&l| graph.edge_layer(l).map(build_reverse_csr))
                    .collect();
                let rev_views: Vec<_> = rev_owned.iter().map(|r| r.as_view()).collect();
                current = backward_slice(&rev_views, graph.num_nodes(), &current, depth);
            }
            "LIMIT" => {
                if let Ok(n) = args_raw.trim().parse::<usize>() {
                    limit = Some(n);
                }
            }
            other => {
                if idx == 0 {
                    bail!("unknown query operator `{}`", other);
                }
            }
        }
    }

    let total_matched = current.len();
    let take_n = limit.unwrap_or(total_matched).min(total_matched);
    let rows: Vec<QueryRow> = current[..take_n]
        .iter()
        .map(|&nid| {
            let i = nid.0 as usize;
            let sp = spans[i];
            QueryRow {
                node_id: nid.0,
                kind: NodeKind::name(kinds[i]),
                symbol: graph.symbol_str(syms[i]).to_string(),
                ty: graph.symbol_str(types[i]).to_string(),
                file_id: sp.file_id,
                offset: sp.start_byte,
            }
        })
        .collect();

    Ok(QueryResult {
        rows,
        total_matched,
    })
}
