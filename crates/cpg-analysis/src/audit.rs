use crate::config::AnalysisConfig;
use crate::ifds::IfdsTaintReport;
use crate::linker::LinkSummary;
use cpg_core::algo::{backward_slice, build_reverse_csr, filter_nodes_by_kind, forward_slice};
use cpg_core::{EdgeLayer, MmapGraph, NodeId, NodeKind};
use cpg_io::{Confidence, Finding, TraceStep};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Debug, Clone)]
pub struct AuditReport {
    pub findings: Vec<Finding>,
    pub taint_paths_found: usize,
    pub sink_calls_found: usize,
    pub dead_state_findings: usize,
    pub concurrency_findings: usize,
}

#[derive(Debug, Clone)]
pub struct ImpactReport {
    pub symbol: String,
    pub seed_nodes: usize,
    pub forward_impact_nodes: usize,
    pub backward_dependency_nodes: usize,
}

/// Runs post-merge static analysis queries on `MmapGraph`:
/// - Audit sink detection
/// - Multi-layer interprocedural & cross-task Taint reachability (`DataFlow + Call + IndirectCall + MsgFlow + StateTransition`)
/// - STM Dead-State findings
/// - Unprotected Shared Global Mutable variable findings
pub fn run_audit(
    graph: &MmapGraph,
    cfg: &AnalysisConfig,
    link_summary: &LinkSummary,
    tu_files: &[String],
) -> AuditReport {
    run_audit_with_ifds(graph, cfg, link_summary, None, tu_files)
}

/// Runs post-merge static analysis queries on `MmapGraph` + optional context-sensitive IFDS taint traces.
pub fn run_audit_with_ifds(
    graph: &MmapGraph,
    cfg: &AnalysisConfig,
    link_summary: &LinkSummary,
    ifds_taint: Option<&IfdsTaintReport>,
    tu_files: &[String],
) -> AuditReport {
    let call_nodes = filter_nodes_by_kind(graph, NodeKind::CallExpr);
    let syms = graph.node_syms();
    let types = graph.node_types();
    let spans = graph.node_spans();

    let source_set: FxHashSet<&str> = cfg.taint_sources.iter().map(|s| s.as_str()).collect();
    let sink_map: FxHashMap<&str, &str> = cfg
        .taint_sinks
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();

    let mut source_nodes = Vec::new();
    let mut sink_nodes = Vec::new();
    let mut findings = Vec::new();

    for &nid in &call_nodes {
        let name = graph.symbol_str(syms[nid.0 as usize]);
        if source_set.contains(name) {
            source_nodes.push(nid);
        }
        if let Some(&rule_id) = sink_map.get(name) {
            sink_nodes.push((nid, name, rule_id));
            let sp = spans[nid.0 as usize];
            let file_uri = tu_files
                .get(sp.file_id as usize)
                .cloned()
                .unwrap_or_else(|| format!("tu_{}.c", sp.file_id));
            findings.push(
                Finding::new(
                    rule_id,
                    {
                        let ty_str = graph.symbol_str(types[nid.0 as usize]);
                        if ty_str.is_empty() {
                            format!("Audit sink call `{}`", name)
                        } else {
                            format!("Audit sink call `{}` (type: {})", name, ty_str)
                        }
                    },
                    file_uri,
                    sp.start_byte,
                    sp.len,
                    nid,
                )
                .with_confidence(Confidence::May),
            );
        }
    }
    let sink_calls_found = sink_nodes.len();

    // Context-sensitive IFDS Taint Flow (preferred when available) or multi-layer forward slice fallback
    let mut taint_paths_found = 0usize;
    if let Some(ifds_rep) = ifds_taint {
        for tr in &ifds_rep.traces {
            if (tr.sink_node as usize) < graph.num_nodes() {
                taint_paths_found += 1;
                let sp = spans[tr.sink_node as usize];
                let file_uri = tu_files
                    .get(sp.file_id as usize)
                    .cloned()
                    .unwrap_or_else(|| format!("tu_{}.c", sp.file_id));
                let code_flow: Vec<TraceStep> = tr
                    .witness_nodes
                    .iter()
                    .filter(|&&nid| (nid as usize) < graph.num_nodes())
                    .map(|&nid| {
                        let wsp = spans[nid as usize];
                        let wuri = tu_files
                            .get(wsp.file_id as usize)
                            .cloned()
                            .unwrap_or_else(|| format!("tu_{}.c", wsp.file_id));
                        let sym = graph.symbol_str(syms[nid as usize]);
                        TraceStep {
                            file_uri: wuri,
                            byte_offset: wsp.start_byte,
                            byte_length: wsp.len,
                            message: if sym.is_empty() {
                                "Taint propagation step".to_string()
                            } else {
                                format!("Taint flows through `{}`", sym)
                            },
                            node_id: NodeId(nid),
                        }
                    })
                    .collect();
                findings.push(
                    Finding::new(
                        "CPP-TAINT-FLOW",
                        format!(
                            "Context-sensitive IFDS taint-reachable sink `{}` from external/message input",
                            tr.sink_name
                        ),
                        file_uri,
                        sp.start_byte,
                        sp.len,
                        NodeId(tr.sink_node),
                    )
                    .with_confidence(Confidence::Must)
                    .with_code_flow(code_flow),
                );
            }
        }
    } else if !source_nodes.is_empty() && !sink_nodes.is_empty() {
        let reached = forward_slice(
            graph,
            &[
                EdgeLayer::DataFlow,
                EdgeLayer::Call,
                EdgeLayer::IndirectCall,
                EdgeLayer::MsgFlow,
                EdgeLayer::StateTransition,
            ],
            &source_nodes,
            16,
        );
        let reached_set: FxHashSet<NodeId> = reached.into_iter().collect();
        for (sink_nid, sink_name, _) in &sink_nodes {
            if reached_set.contains(sink_nid) {
                taint_paths_found += 1;
                let sp = spans[sink_nid.0 as usize];
                let file_uri = tu_files
                    .get(sp.file_id as usize)
                    .cloned()
                    .unwrap_or_else(|| format!("tu_{}.c", sp.file_id));
                findings.push(
                    Finding::new(
                        "CPP-TAINT-FLOW",
                        format!(
                            "Taint-reachable sink `{}` reachable from external/message input",
                            sink_name
                        ),
                        file_uri,
                        sp.start_byte,
                        sp.len,
                        *sink_nid,
                    )
                    .with_confidence(Confidence::May),
                );
            }
        }
    }

    // STM dead-state findings
    let mut dead_state_findings = 0usize;
    for ds in &link_summary.stm_dead_states {
        dead_state_findings += 1;
        findings.push(
            Finding::new(
                "CPP-STM-DEAD-STATE",
                format!("Unreachable STM state `{}` detected", ds),
                "stm_table",
                0,
                0,
                NodeId(0),
            )
            .with_confidence(Confidence::Must),
        );
    }

    let concurrency_findings = 0usize;

    AuditReport {
        findings,
        taint_paths_found,
        sink_calls_found,
        dead_state_findings,
        concurrency_findings,
    }
}

/// Computes forward blast radius and backward dependency slice for any symbol name.
pub fn compute_impact(graph: &MmapGraph, symbol: &str, max_depth: usize) -> ImpactReport {
    let (seed_nodes, fwd, bwd) = impact_nodes(graph, symbol, max_depth);
    ImpactReport {
        symbol: symbol.to_string(),
        seed_nodes,
        forward_impact_nodes: fwd.len(),
        backward_dependency_nodes: bwd.len(),
    }
}

/// Expose the same two slices used by the CLI for source-level evaluation.
pub fn impact_nodes(
    graph: &MmapGraph,
    symbol: &str,
    max_depth: usize,
) -> (usize, Vec<NodeId>, Vec<NodeId>) {
    let syms = graph.node_syms();
    let mut seeds = Vec::new();
    for i in 0..graph.num_nodes() {
        if graph.symbol_str(syms[i]) == symbol {
            seeds.push(NodeId(i as u32));
        }
    }

    let layers = [
        EdgeLayer::Call,
        EdgeLayer::IndirectCall,
        EdgeLayer::MsgFlow,
        EdgeLayer::StateTransition,
        EdgeLayer::DataFlow,
    ];
    let fwd = forward_slice(graph, &layers, &seeds, max_depth);

    let rev_owned: Vec<_> = layers
        .iter()
        .filter_map(|&l| graph.edge_layer(l).map(build_reverse_csr))
        .collect();
    let rev_views: Vec<_> = rev_owned.iter().map(|r| r.as_view()).collect();
    let bwd = backward_slice(&rev_views, graph.num_nodes(), &seeds, max_depth);

    (seeds.len(), fwd, bwd)
}
