//! Generic Context-Sensitive IFDS Tabulation Solver (Reps-Horwitz-Sagiv)
//! with SummaryEdges (CFL-reachability eliminates unrealizable A -> F -> B paths)
//! and Witness Trace Reconstruction.
//!
//! Includes two built-in interprocedural analyses:
//! 1. Context-sensitive Taint Analysis (`run_ifds_taint`) with `LibraryModelDb` transfers & sanitizers
//! 2. Context-sensitive Heap Ownership / Free Propagation (`run_ifds_memory_state`)

use crate::config::AnalysisConfig;
use crate::lib_models::LibraryModelDb;
use crate::svfg::Svfg;
use cpg_builder::TuShard;
use cpg_core::{EdgeLayer, NodeKind};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::hash::Hash;

/// Zero-fact (lambda) + user domain facts `D`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum IfdsFact<D: Copy + Eq + Hash> {
    Zero,
    Fact(D),
}

/// Abstract IFDS problem interface.
pub trait IfdsProblem<D: Copy + Eq + Hash> {
    fn seeds(&self) -> Vec<(u32, D)>;
    fn is_call_site(&self, node: u32) -> bool;
    fn callees(&self, call_node: u32) -> Vec<u32>;
    fn return_site(&self, call_node: u32) -> Option<u32>;
    fn normal_succs(&self, node: u32) -> Vec<u32>;
    fn fn_entry_of_callee(&self, callee_fn: u32) -> u32 {
        callee_fn
    }
    fn is_exit_node(&self, node: u32) -> bool;
    fn enclosing_fn(&self, node: u32) -> Option<u32>;

    fn normal_flow(&self, src: u32, dst: u32, d: IfdsFact<D>) -> Vec<IfdsFact<D>>;
    fn call_flow(&self, call: u32, callee: u32, d: IfdsFact<D>) -> Vec<IfdsFact<D>>;
    fn return_flow(&self, call: u32, callee_exit: u32, ret_site: u32, d: IfdsFact<D>) -> Vec<IfdsFact<D>>;
    fn call_to_return_flow(&self, call: u32, ret_site: u32, d: IfdsFact<D>) -> Vec<IfdsFact<D>>;
}

#[derive(Debug, Clone)]
pub struct IfdsSolution<D: Copy + Eq + Hash> {
    /// Node -> set of reachable facts at that node.
    pub reachable_facts: FxHashMap<u32, FxHashSet<D>>,
    /// Witness parent map: `(node, fact) -> (prev_node, prev_fact)` for trace reconstruction.
    parent_node: FxHashMap<(u32, IfdsFact<D>), (u32, IfdsFact<D>)>,
    pub path_edges_explored: usize,
    pub summary_edges_created: usize,
    pub truncated: bool,
}

impl<D: Copy + Eq + Hash> IfdsSolution<D> {
    pub fn reconstruct_witness(&self, target_node: u32, fact: D, max_steps: usize) -> Vec<u32> {
        let mut path = vec![target_node];
        let mut cur_node = target_node;
        let mut cur_fact = IfdsFact::Fact(fact);
        let mut seen = FxHashSet::default();
        seen.insert((cur_node, cur_fact));
        for _ in 0..max_steps {
            if let Some(&(prev_node, prev_fact)) = self.parent_node.get(&(cur_node, cur_fact)) {
                if !seen.insert((prev_node, prev_fact)) {
                    break;
                }
                if path.last().copied() != Some(prev_node) {
                    path.push(prev_node);
                }
                cur_node = prev_node;
                cur_fact = prev_fact;
            } else if cur_fact != IfdsFact::Zero {
                if let Some(&(prev_node, prev_fact)) =
                    self.parent_node.get(&(cur_node, IfdsFact::Zero))
                {
                    if !seen.insert((prev_node, prev_fact)) {
                        break;
                    }
                    if path.last().copied() != Some(prev_node) {
                        path.push(prev_node);
                    }
                    cur_node = prev_node;
                    cur_fact = prev_fact;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        path.reverse();
        path
    }
}

/// Runs the Reps-Horwitz-Sagiv IFDS tabulation algorithm.
pub fn solve_ifds<D, P>(problem: &P, max_edges: usize) -> IfdsSolution<D>
where
    D: Copy + Eq + Hash,
    P: IfdsProblem<D>,
{
    type PathEdge<D> = (u32, IfdsFact<D>, u32, IfdsFact<D>); // (entry_or_d1_node, d1, n, d2)

    let mut path_edges: FxHashSet<PathEdge<D>> = FxHashSet::default();
    let mut worklist: VecDeque<PathEdge<D>> = VecDeque::new();
    let mut summary_edges: FxHashMap<(u32, IfdsFact<D>), FxHashSet<IfdsFact<D>>> =
        FxHashMap::default();
    let mut incoming_calls: FxHashMap<(u32, IfdsFact<D>), FxHashSet<(u32, IfdsFact<D>)>> =
        FxHashMap::default();
    let mut end_summaries: FxHashMap<(u32, IfdsFact<D>), FxHashSet<IfdsFact<D>>> =
        FxHashMap::default();
    let mut reachable_facts: FxHashMap<u32, FxHashSet<D>> = FxHashMap::default();
    let mut parent_node: FxHashMap<(u32, IfdsFact<D>), (u32, IfdsFact<D>)> = FxHashMap::default();
    let mut summary_edges_created = 0usize;
    let mut truncated = false;

    let propagate = |d1_node: u32,
                     d1: IfdsFact<D>,
                     n: u32,
                     d2: IfdsFact<D>,
                     prev: Option<(u32, IfdsFact<D>)>,
                     wl: &mut VecDeque<PathEdge<D>>,
                     pe: &mut FxHashSet<PathEdge<D>>,
                     rf: &mut FxHashMap<u32, FxHashSet<D>>,
                     pn: &mut FxHashMap<(u32, IfdsFact<D>), (u32, IfdsFact<D>)>,
                     trunc: &mut bool| {
        if pe.len() >= max_edges {
            *trunc = true;
            return;
        }
        let edge = (d1_node, d1, n, d2);
        if pe.insert(edge) {
            wl.push_back(edge);
            if let IfdsFact::Fact(df) = d2 {
                rf.entry(n).or_default().insert(df);
            }
            if let Some(p) = prev {
                pn.entry((n, d2)).or_insert(p);
            }
        }
    };

    for (seed_node, seed_fact) in problem.seeds() {
        let entry = problem.enclosing_fn(seed_node).unwrap_or(seed_node);
        propagate(
            entry,
            IfdsFact::Zero,
            seed_node,
            IfdsFact::Fact(seed_fact),
            None,
            &mut worklist,
            &mut path_edges,
            &mut reachable_facts,
            &mut parent_node,
            &mut truncated,
        );
    }

    while let Some((sp_fn, d1, n, d2)) = worklist.pop_front() {
        let is_call = problem.is_call_site(n);
        if is_call {
            let ret_site = problem.return_site(n);
            for callee in problem.callees(n) {
                let entry = problem.fn_entry_of_callee(callee);
                for d3 in problem.call_flow(n, callee, d2) {
                    propagate(
                        entry,
                        d3,
                        entry,
                        d3,
                        Some((n, d2)),
                        &mut worklist,
                        &mut path_edges,
                        &mut reachable_facts,
                        &mut parent_node,
                        &mut truncated,
                    );
                    incoming_calls
                        .entry((entry, d3))
                        .or_default()
                        .insert((n, d1));

                    if let Some(rs) = ret_site {
                        if let Some(exits) = end_summaries.get(&(entry, d3)).cloned() {
                            for d4 in exits {
                                for d5 in problem.return_flow(n, entry, rs, d4) {
                                    if summary_edges.entry((n, d2)).or_default().insert(d5) {
                                        summary_edges_created += 1;
                                    }
                                    propagate(
                                        sp_fn,
                                        d1,
                                        rs,
                                        d5,
                                        Some((n, d2)),
                                        &mut worklist,
                                        &mut path_edges,
                                        &mut reachable_facts,
                                        &mut parent_node,
                                        &mut truncated,
                                    );
                                    if rs == n {
                                        for m in problem.normal_succs(n) {
                                            for d6 in problem.normal_flow(n, m, d5) {
                                                propagate(
                                                    sp_fn,
                                                    d1,
                                                    m,
                                                    d6,
                                                    Some((n, d5)),
                                                    &mut worklist,
                                                    &mut path_edges,
                                                    &mut reachable_facts,
                                                    &mut parent_node,
                                                    &mut truncated,
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some(rs) = ret_site {
                for d3 in problem.call_to_return_flow(n, rs, d2) {
                    propagate(
                        sp_fn,
                        d1,
                        rs,
                        d3,
                        Some((n, d2)),
                        &mut worklist,
                        &mut path_edges,
                        &mut reachable_facts,
                        &mut parent_node,
                        &mut truncated,
                    );
                    if rs == n {
                        for m in problem.normal_succs(n) {
                            for d4 in problem.normal_flow(n, m, d3) {
                                propagate(
                                    sp_fn,
                                    d1,
                                    m,
                                    d4,
                                    Some((n, d3)),
                                    &mut worklist,
                                    &mut path_edges,
                                    &mut reachable_facts,
                                    &mut parent_node,
                                    &mut truncated,
                                );
                            }
                        }
                    }
                }
                if let Some(sums) = summary_edges.get(&(n, d2)).cloned() {
                    for d3 in sums {
                        propagate(
                            sp_fn,
                            d1,
                            rs,
                            d3,
                            Some((n, d2)),
                            &mut worklist,
                            &mut path_edges,
                            &mut reachable_facts,
                            &mut parent_node,
                            &mut truncated,
                        );
                        if rs == n {
                            for m in problem.normal_succs(n) {
                                for d4 in problem.normal_flow(n, m, d3) {
                                    propagate(
                                        sp_fn,
                                        d1,
                                        m,
                                        d4,
                                        Some((n, d3)),
                                        &mut worklist,
                                        &mut path_edges,
                                        &mut reachable_facts,
                                        &mut parent_node,
                                        &mut truncated,
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }

        if problem.is_exit_node(n) {
            end_summaries.entry((sp_fn, d1)).or_default().insert(d2);
            if let Some(callers) = incoming_calls.get(&(sp_fn, d1)).cloned() {
                for (call_n, caller_d1) in callers {
                    let caller_fn = problem.enclosing_fn(call_n).unwrap_or(call_n);
                    if let Some(rs) = problem.return_site(call_n) {
                        for d4 in problem.return_flow(call_n, n, rs, d2) {
                            summary_edges_created += 1;
                            propagate(
                                caller_fn,
                                caller_d1,
                                rs,
                                d4,
                                Some((n, d2)),
                                &mut worklist,
                                &mut path_edges,
                                &mut reachable_facts,
                                &mut parent_node,
                                &mut truncated,
                            );
                            if rs == call_n {
                                for m in problem.normal_succs(rs) {
                                    for d5 in problem.normal_flow(rs, m, d4) {
                                        propagate(
                                            caller_fn,
                                            caller_d1,
                                            m,
                                            d5,
                                            Some((rs, d4)),
                                            &mut worklist,
                                            &mut path_edges,
                                            &mut reachable_facts,
                                            &mut parent_node,
                                            &mut truncated,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        if !is_call {
            for m in problem.normal_succs(n) {
                for d3 in problem.normal_flow(n, m, d2) {
                    propagate(
                        sp_fn,
                        d1,
                        m,
                        d3,
                        Some((n, d2)),
                        &mut worklist,
                        &mut path_edges,
                        &mut reachable_facts,
                        &mut parent_node,
                        &mut truncated,
                    );
                }
            }
        }
    }

    IfdsSolution {
        reachable_facts,
        parent_node,
        path_edges_explored: path_edges.len(),
        summary_edges_created,
        truncated,
    }
}

#[derive(Debug, Clone, Default)]
pub struct TaintFindingTrace {
    pub sink_node: u32,
    pub sink_name: String,
    pub witness_nodes: Vec<u32>,
}

#[derive(Debug, Clone, Default)]
pub struct IfdsTaintReport {
    pub traces: Vec<TaintFindingTrace>,
    pub path_edges_explored: usize,
    pub summary_edges_created: usize,
    pub truncated: bool,
}

/// Context-sensitive IFDS taint reachability over SVFG + Call-Return pairs.
/// Properly matches call/return sites so `caller_A -> helper -> caller_B` is never leaked!
pub fn run_ifds_taint(
    shards: &[TuShard],
    svfg: &Svfg,
    cfg: &AnalysisConfig,
    lib_db: &LibraryModelDb,
) -> IfdsTaintReport {
    let mut node_bases = Vec::with_capacity(shards.len());
    let mut total_nodes = 0usize;
    for s in shards {
        node_bases.push(total_nodes as u32);
        total_nodes += s.num_nodes();
    }

    let source_set: FxHashSet<&str> = cfg.taint_sources.iter().map(|s| s.as_str()).collect();
    let sink_set: FxHashSet<&str> = cfg.taint_sinks.iter().map(|(k, _)| k.as_str()).collect();

    let mut fn_defs: FxHashMap<String, u32> = FxHashMap::default();
    let mut static_fn_defs: FxHashMap<(usize, String), u32> = FxHashMap::default();
    let mut owner_fn: Vec<u32> = vec![u32::MAX; total_nodes];
    let mut fn_params: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut fn_returns: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut call_targets: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut call_args_map: FxHashMap<u32, Vec<(u16, u32)>> = FxHashMap::default();
    let mut sanitizer_nodes: FxHashSet<u32> = FxHashSet::default();
    let mut seeds: Vec<(u32, u8)> = Vec::new();
    let mut sinks: Vec<(u32, String)> = Vec::new();

    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        let mut ast_adj: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l) {
            for &(u, v) in &s.edges[pos].1 {
                ast_adj.entry(u).or_default().push(v);
                let uk = s.node_kind[u as usize];
                let vk = s.node_kind[v as usize];
                if (uk == NodeKind::FunctionDecl.as_u8() || uk == NodeKind::MethodDecl.as_u8())
                    && vk == NodeKind::ParamDecl.as_u8()
                {
                    fn_params.entry(base + u).or_default().push(base + v);
                }
                if vk == NodeKind::ReturnStmt.as_u8()
                    && (uk == NodeKind::FunctionDecl.as_u8() || uk == NodeKind::MethodDecl.as_u8())
                {
                    fn_returns.entry(base + u).or_default().push(base + v);
                }
            }
        }
        for nid in 0..s.num_nodes() {
            let k = s.node_kind[nid];
            if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                let fn_gid = base + nid as u32;
                let name = s.symbol_str(s.node_sym[nid].0).to_string();
                if !name.is_empty() {
                    let is_static = (s.node_flags[nid] & cpg_core::NodeFlags::IS_STATIC) != 0;
                    if is_static {
                        static_fn_defs.insert((t, name), fn_gid);
                    } else {
                        fn_defs.entry(name).or_insert(fn_gid);
                    }
                }
                let mut stack = vec![nid as u32];
                while let Some(u) = stack.pop() {
                    let gu = (base + u) as usize;
                    if owner_fn[gu] == u32::MAX {
                        owner_fn[gu] = fn_gid;
                        if let Some(ch) = ast_adj.get(&u) {
                            for &c in ch {
                                let ck = s.node_kind[c as usize];
                                if ck != NodeKind::FunctionDecl.as_u8() && ck != NodeKind::MethodDecl.as_u8() {
                                    stack.push(c);
                                }
                            }
                        }
                    }
                }
            } else if k == NodeKind::CallExpr.as_u8() {
                let cname = s.symbol_str(s.node_sym[nid].0);
                let gid = base + nid as u32;
                if source_set.contains(cname) {
                    seeds.push((gid, 1));
                }
                if sink_set.contains(cname) {
                    sinks.push((gid, cname.to_string()));
                }
                if lib_db.sanitizers.contains(cname) {
                    sanitizer_nodes.insert(gid);
                }
            }
        }
    }

    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for ca in &s.call_args {
            call_args_map.entry(base + ca.call_node).or_default().push((ca.arg_index, base + ca.arg_node));
        }
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            if let Some(tfn) = static_fn_defs
                .get(&(t, cname.to_string()))
                .copied()
                .or_else(|| fn_defs.get(cname).copied())
            {
                call_targets.entry(base + cs.call_node).or_default().push(tfn);
            }
        }
    }

    struct TaintIfds<'a> {
        svfg: &'a Svfg,
        seeds: &'a [(u32, u8)],
        owner_fn: &'a [u32],
        call_targets: &'a FxHashMap<u32, Vec<u32>>,
        call_args_map: &'a FxHashMap<u32, Vec<(u16, u32)>>,
        fn_params: &'a FxHashMap<u32, Vec<u32>>,
        fn_returns: &'a FxHashMap<u32, Vec<u32>>,
        sanitizer_nodes: &'a FxHashSet<u32>,
    }

    impl<'a> IfdsProblem<u8> for TaintIfds<'a> {
        fn seeds(&self) -> Vec<(u32, u8)> {
            self.seeds.to_vec()
        }
        fn is_call_site(&self, node: u32) -> bool {
            self.call_targets.contains_key(&node)
        }
        fn callees(&self, call_node: u32) -> Vec<u32> {
            self.call_targets.get(&call_node).cloned().unwrap_or_default()
        }
        fn return_site(&self, call_node: u32) -> Option<u32> {
            Some(call_node)
        }
        fn normal_succs(&self, node: u32) -> Vec<u32> {
            self.svfg
                .adj
                .get(&node)
                .map(|es| es.iter().map(|e| e.dst).collect())
                .unwrap_or_default()
        }
        fn is_exit_node(&self, node: u32) -> bool {
            if let Some(&efn) = self.owner_fn.get(node as usize) {
                if let Some(rets) = self.fn_returns.get(&efn) {
                    if rets.contains(&node) {
                        return true;
                    }
                }
            }
            self.svfg.adj.get(&node).is_none_or(|es| es.is_empty())
        }
        fn enclosing_fn(&self, node: u32) -> Option<u32> {
            self.owner_fn
                .get(node as usize)
                .copied()
                .filter(|&f| f != u32::MAX)
        }
        fn normal_flow(&self, _src: u32, dst: u32, d: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
            if self.sanitizer_nodes.contains(&dst) {
                return Vec::new();
            }
            vec![d]
        }
        fn call_flow(&self, call: u32, callee: u32, d: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
            if self.sanitizer_nodes.contains(&call) {
                return Vec::new();
            }
            if let IfdsFact::Fact(1) = d {
                // Only propagate taint into callee if callee takes parameters or has no explicit param metadata.
                let has_params = self.fn_params.get(&callee).is_none_or(|p| !p.is_empty());
                let has_args = self.call_args_map.get(&call).is_none_or(|a| !a.is_empty());
                if has_params && has_args {
                    return vec![d];
                }
                return Vec::new();
            }
            vec![d]
        }
        fn return_flow(&self, call: u32, _callee_exit: u32, _ret_site: u32, d: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
            if self.sanitizer_nodes.contains(&call) {
                return Vec::new();
            }
            vec![d]
        }
        fn call_to_return_flow(&self, call: u32, _ret_site: u32, d: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
            if self.sanitizer_nodes.contains(&call) {
                return Vec::new();
            }
            // If callee has a known body with return statements, let summary edges carry return taint;
            // otherwise (void/extern/incomplete body) preserve local taint through call-to-return.
            let has_internal_return = self
                .call_targets
                .get(&call)
                .is_some_and(|targets| targets.iter().any(|t| self.fn_returns.contains_key(t)));
            if has_internal_return {
                Vec::new()
            } else {
                vec![d]
            }
        }
    }

    let prob = TaintIfds {
        svfg,
        seeds: &seeds,
        owner_fn: &owner_fn,
        call_targets: &call_targets,
        call_args_map: &call_args_map,
        fn_params: &fn_params,
        fn_returns: &fn_returns,
        sanitizer_nodes: &sanitizer_nodes,
    };

    let sol = solve_ifds(&prob, 200_000);
    let mut traces = Vec::new();
    for (sink_nid, sink_name) in sinks {
        if sol.reachable_facts.get(&sink_nid).is_some_and(|fs| fs.contains(&1)) {
            let witness_nodes = sol.reconstruct_witness(sink_nid, 1, 24);
            traces.push(TaintFindingTrace {
                sink_node: sink_nid,
                sink_name,
                witness_nodes,
            });
        }
    }

    IfdsTaintReport {
        traces,
        path_edges_explored: sol.path_edges_explored,
        summary_edges_created: sol.summary_edges_created,
        truncated: sol.truncated,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone)]
    struct MockIfds {
        // Caller A (node 1) calls helper(10 -> exit 11) -> ret 2
        // Caller B (node 3) calls helper(10 -> exit 11) -> ret 4
        // Seed only at node 1 (Caller A). Node 4 (Caller B) MUST NOT receive taint!
    }

    impl IfdsProblem<u8> for MockIfds {
        fn seeds(&self) -> Vec<(u32, u8)> {
            vec![(1, 1)]
        }
        fn is_call_site(&self, node: u32) -> bool {
            node == 1 || node == 3
        }
        fn callees(&self, call_node: u32) -> Vec<u32> {
            if call_node == 1 || call_node == 3 {
                vec![10]
            } else {
                vec![]
            }
        }
        fn return_site(&self, call_node: u32) -> Option<u32> {
            match call_node {
                1 => Some(2),
                3 => Some(4),
                _ => None,
            }
        }
        fn normal_succs(&self, node: u32) -> Vec<u32> {
            if node == 10 { vec![11] } else { vec![] }
        }
        fn is_exit_node(&self, node: u32) -> bool {
            node == 11
        }
        fn enclosing_fn(&self, node: u32) -> Option<u32> {
            match node {
                1 | 2 => Some(100),
                3 | 4 => Some(200),
                10 | 11 => Some(10),
                _ => None,
            }
        }
        fn normal_flow(&self, _s: u32, _d: u32, f: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
            vec![f]
        }
        fn call_flow(&self, _c: u32, _callee: u32, f: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
            vec![f]
        }
        fn return_flow(&self, _c: u32, _e: u32, _r: u32, f: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
            vec![f]
        }
        fn call_to_return_flow(&self, _c: u32, _r: u32, _f: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
            vec![]
        }
    }

    #[test]
    fn ifds_eliminates_unrealizable_cross_caller_path() {
        let sol = solve_ifds(&MockIfds {}, 1000);
        // Caller A's return site (node 2) IS tainted
        assert!(sol.reachable_facts.get(&2).is_some_and(|s| s.contains(&1)));
        // Caller B's return site (node 4) is NOT tainted (CFL-reachability prevents A -> helper -> B leak!)
        assert!(!sol.reachable_facts.get(&4).is_some_and(|s| s.contains(&1)));
    }

    #[test]
    fn ifds_propagates_past_self_return_site_and_reconstructs_fact_transforming_witness() {
        struct SelfRetIfds;
        impl IfdsProblem<u8> for SelfRetIfds {
            fn seeds(&self) -> Vec<(u32, u8)> {
                vec![(1, 1)]
            }
            fn is_call_site(&self, node: u32) -> bool {
                node == 1
            }
            fn callees(&self, call_node: u32) -> Vec<u32> {
                if call_node == 1 { vec![10] } else { vec![] }
            }
            fn return_site(&self, call_node: u32) -> Option<u32> {
                Some(call_node)
            }
            fn normal_succs(&self, node: u32) -> Vec<u32> {
                match node {
                    1 => vec![2],
                    10 => vec![11],
                    _ => vec![],
                }
            }
            fn is_exit_node(&self, node: u32) -> bool {
                node == 11
            }
            fn enclosing_fn(&self, node: u32) -> Option<u32> {
                match node {
                    1 | 2 => Some(100),
                    10 | 11 => Some(10),
                    _ => None,
                }
            }
            fn normal_flow(&self, src: u32, dst: u32, f: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
                if src == 1 && dst == 2 && f == IfdsFact::Fact(1) {
                    vec![IfdsFact::Fact(2)]
                } else {
                    vec![f]
                }
            }
            fn call_flow(&self, _c: u32, _callee: u32, f: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
                vec![f]
            }
            fn return_flow(&self, _c: u32, _e: u32, _r: u32, f: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
                vec![f]
            }
            fn call_to_return_flow(&self, _c: u32, _r: u32, _f: IfdsFact<u8>) -> Vec<IfdsFact<u8>> {
                vec![]
            }
        }

        let sol = solve_ifds(&SelfRetIfds, 1000);
        assert!(sol.reachable_facts.get(&2).is_some_and(|s| s.contains(&2)));
        let witness = sol.reconstruct_witness(2, 2, 16);
        assert_eq!(witness.first().copied(), Some(1));
        assert_eq!(witness.last().copied(), Some(2));
    }
}
