//! Memory SSA (`mu`/`chi`) + Sparse Value-Flow Graph (`Svfg`).
//! Combines direct def-use / positional call-arg flows with indirect alias-mediated
//! memory store->load flows (using `AndersenResult` and `LibraryModelDb`).

use crate::interner::FastInterner;
use crate::lib_models::LibraryModelDb;
use crate::points_to::AndersenResult;
use cpg_builder::TuShard;
use cpg_core::{EdgeLayer, NodeKind};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum SvfgEdgeKind {
    DirectDefUse,
    PositionalCallArg,
    CallReturn,
    IndirectMemoryChiMu,
    GlobalWriteRead,
    LibrarySummaryFlow,
}

#[derive(Debug, Clone)]
pub struct SvfgEdge {
    pub dst: u32,
    pub kind: SvfgEdgeKind,
}

#[derive(Debug, Clone, Default)]
pub struct Svfg {
    pub num_nodes: usize,
    pub adj: FxHashMap<u32, Vec<SvfgEdge>>,
    pub rev_adj: FxHashMap<u32, Vec<u32>>,
    pub direct_edges: usize,
    pub indirect_mem_edges: usize,
    pub lib_model_edges: usize,
}

impl Svfg {
    /// Builds the whole-program Memory SSA / Sparse Value-Flow Graph across all TUs.
    pub fn build(shards: &[TuShard], andersen: &AndersenResult, lib_db: &LibraryModelDb) -> Self {
        let mut node_bases = Vec::with_capacity(shards.len());
        let mut total_nodes = 0usize;
        for s in shards {
            node_bases.push(total_nodes as u32);
            total_nodes += s.num_nodes();
        }

        // 1. Parallel per-TU direct DataFlow + Memory SSA mu/chi collection
        struct PerTuPart {
            edges: Vec<(u32, u32, SvfgEdgeKind)>,
            /// (abstract_mem_target, store_node)
            chi_defs: Vec<(String, u32)>,
            /// (abstract_mem_target, load_node)
            mu_uses: Vec<(String, u32)>,
            /// (global_var, node)
            global_writes: Vec<(String, u32)>,
            global_reads: Vec<(String, u32)>,
        }

        let parts: Vec<PerTuPart> = shards
            .par_iter()
            .enumerate()
            .map(|(t, s)| {
                let base = node_bases[t];
                let mut part = PerTuPart {
                    edges: Vec::new(),
                    chi_defs: Vec::new(),
                    mu_uses: Vec::new(),
                    global_writes: Vec::new(),
                    global_reads: Vec::new(),
                };

                if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::DataFlow.as_u32(), |(l, _)| *l) {
                    for &(u, v) in &s.edges[pos].1 {
                        part.edges.push((base + u, base + v, SvfgEdgeKind::DirectDefUse));
                    }
                }

                // Memory SSA mu/chi from PtrConstraint Store/Load via Andersen points-to
                for &pc in &s.ptr_constraints {
                    let gnid = base + pc.node_id;
                    if pc.kind == 3 {
                        // Store: *lhs = rhs (chi def on targets of lhs)
                        let lhs = s.symbol_str(pc.lhs_sym);
                        if let Some(tgts) = andersen.pts.get(lhs) {
                            for tgt in tgts {
                                part.chi_defs.push((tgt.clone(), gnid));
                            }
                        } else if !lhs.is_empty() {
                            part.chi_defs.push((format!("mem::{}", lhs), gnid));
                        }
                    } else if pc.kind == 2 {
                        // Load: lhs = *rhs (mu use on targets of rhs)
                        let rhs = s.symbol_str(pc.rhs_sym);
                        if let Some(tgts) = andersen.pts.get(rhs) {
                            for tgt in tgts {
                                part.mu_uses.push((tgt.clone(), gnid));
                            }
                        } else if !rhs.is_empty() {
                            part.mu_uses.push((format!("mem::{}", rhs), gnid));
                        }
                    }
                }

                // Global variable writes/reads
                for &g in &s.global_accesses {
                    if g.is_global == 1 {
                        let v = s.symbol_str(g.var_sym);
                        if !v.is_empty() {
                            let gnid = base + g.access_node;
                            if g.is_write == 1 {
                                part.global_writes.push((v.to_string(), gnid));
                            } else {
                                part.global_reads.push((v.to_string(), gnid));
                            }
                        }
                    }
                }

                // LibraryModelDb taint transfer edges at call sites (src_arg -> dst_arg / call_node)
                let mut call_args_by_call: FxHashMap<u32, Vec<(u16, u32, &str)>> = FxHashMap::default();
                for ca in &s.call_args {
                    call_args_by_call.entry(ca.call_node).or_default().push((
                        ca.arg_index,
                        base + ca.arg_node,
                        s.symbol_str(ca.arg_sym),
                    ));
                }
                for &cs in &s.call_sites {
                    let cname = s.symbol_str(cs.callee_sym);
                    if let Some(models) = lib_db.taint_transfers.get(cname) {
                        let call_gid = base + cs.call_node;
                        if let Some(args) = call_args_by_call.get(&cs.call_node) {
                            for m in models {
                                let dst_gid = match m.dst_arg {
                                    None => Some(call_gid),
                                    Some(di) => args.iter().find(|a| a.0 as usize == di).map(|a| a.1),
                                };
                                if let Some(dgid) = dst_gid {
                                    for &si in &m.src_args {
                                        if let Some(sgid) = args.iter().find(|a| a.0 as usize == si).map(|a| a.1) {
                                            part.edges.push((sgid, dgid, SvfgEdgeKind::LibrarySummaryFlow));
                                        }
                                    }
                                    if let Some(di) = m.dst_arg {
                                        if let Some(&(_, _, dst_sym)) = args.iter().find(|a| a.0 as usize == di) {
                                            if !dst_sym.is_empty() {
                                                let d_local = dgid - base;
                                                let limit = (d_local as usize + 512).min(s.num_nodes());
                                                for u_nid in (d_local as usize + 1)..limit {
                                                    let uk = s.node_kind[u_nid];
                                                    if uk == NodeKind::FunctionDecl.as_u8() || uk == NodeKind::MethodDecl.as_u8() {
                                                        break;
                                                    }
                                                    if s.symbol_str(s.node_sym[u_nid].0) == dst_sym {
                                                        part.edges.push((dgid, base + u_nid as u32, SvfgEdgeKind::LibrarySummaryFlow));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                part
            })
            .collect();

        // 2. Interprocedural positional call-arg & return linking with dense u32 symbol IDs
        let mut sym_pool = FastInterner::with_capacity(4096);
        let mut fn_defs: FxHashMap<u32, u32> = FxHashMap::default();
        let mut static_fn_defs: FxHashMap<(usize, u32), u32> = FxHashMap::default();
        let mut fn_params: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut fn_returns: FxHashMap<u32, Vec<u32>> = FxHashMap::default();

        for (t, s) in shards.iter().enumerate() {
            let base = node_bases[t];
            if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l) {
                for &(src, dst) in &s.edges[pos].1 {
                    let sk = s.node_kind[src as usize];
                    let dk = s.node_kind[dst as usize];
                    if (sk == NodeKind::FunctionDecl.as_u8() || sk == NodeKind::MethodDecl.as_u8())
                        && dk == NodeKind::ParamDecl.as_u8()
                    {
                        fn_params.entry(base + src).or_default().push(base + dst);
                    }
                    if dk == NodeKind::ReturnStmt.as_u8()
                        && (sk == NodeKind::FunctionDecl.as_u8() || sk == NodeKind::MethodDecl.as_u8())
                    {
                        fn_returns.entry(base + src).or_default().push(base + dst);
                    }
                }
            }
            for nid in 0..s.num_nodes() {
                let k = s.node_kind[nid];
                if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                    let name = s.symbol_str(s.node_sym[nid].0);
                    if name.is_empty() {
                        continue;
                    }
                    let name_id = sym_pool.intern(name);
                    let gid = base + nid as u32;
                    let is_static = (s.node_flags[nid] & cpg_core::NodeFlags::IS_STATIC) != 0;
                    if is_static {
                        static_fn_defs.insert((t, name_id), gid);
                    } else {
                        fn_defs.entry(name_id).or_insert(gid);
                    }
                }
            }
        }

        let mut svfg = Self {
            num_nodes: total_nodes,
            ..Default::default()
        };

        let mut chi_by_mem: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut mu_by_mem: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut gwrites_by_var: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut greads_by_var: FxHashMap<u32, Vec<u32>> = FxHashMap::default();

        for part in parts {
            for (u, v, k) in part.edges {
                svfg.add_edge(u, v, k);
            }
            for (mem, nid) in part.chi_defs {
                let id = sym_pool.intern(&mem);
                chi_by_mem.entry(id).or_default().push(nid);
            }
            for (mem, nid) in part.mu_uses {
                let id = sym_pool.intern(&mem);
                mu_by_mem.entry(id).or_default().push(nid);
            }
            for (v, nid) in part.global_writes {
                let id = sym_pool.intern(&v);
                gwrites_by_var.entry(id).or_default().push(nid);
            }
            for (v, nid) in part.global_reads {
                let id = sym_pool.intern(&v);
                greads_by_var.entry(id).or_default().push(nid);
            }
        }

        // Connect Memory SSA chi -> mu edges per abstract memory object (capped fanout to avoid blowup)
        for (mem_id, defs) in &chi_by_mem {
            if let Some(uses) = mu_by_mem.get(mem_id) {
                for &d in defs.iter().take(64) {
                    for &u in uses.iter().take(64) {
                        if d != u {
                            svfg.add_edge(d, u, SvfgEdgeKind::IndirectMemoryChiMu);
                        }
                    }
                }
            }
        }
        for (var_id, ws) in &gwrites_by_var {
            if let Some(rs) = greads_by_var.get(var_id) {
                for &w in ws.iter().take(64) {
                    for &r in rs.iter().take(64) {
                        if w != r {
                            svfg.add_edge(w, r, SvfgEdgeKind::GlobalWriteRead);
                        }
                    }
                }
            }
        }

        // Positional call args & returns
        for (t, s) in shards.iter().enumerate() {
            let base = node_bases[t];
            let mut call_args_map: FxHashMap<u32, Vec<(u16, u32)>> = FxHashMap::default();
            for ca in &s.call_args {
                call_args_map.entry(ca.call_node).or_default().push((ca.arg_index, base + ca.arg_node));
            }
            for &cs in &s.call_sites {
                let cname = s.symbol_str(cs.callee_sym);
                let Some(cid) = sym_pool.get(cname) else {
                    continue;
                };
                let target = static_fn_defs
                    .get(&(t, cid))
                    .copied()
                    .or_else(|| fn_defs.get(&cid).copied());
                let Some(tfn) = target else { continue };
                let call_gid = base + cs.call_node;
                if let Some(params) = fn_params.get(&tfn) {
                    if let Some(args) = call_args_map.get(&cs.call_node) {
                        for &(idx, agid) in args {
                            if let Some(&pgid) = params.get(idx as usize) {
                                svfg.add_edge(agid, pgid, SvfgEdgeKind::PositionalCallArg);
                            }
                        }
                    }
                }
                if let Some(rets) = fn_returns.get(&tfn) {
                    for &rgid in rets {
                        svfg.add_edge(rgid, call_gid, SvfgEdgeKind::CallReturn);
                    }
                }
            }
        }

        svfg
    }

    #[inline]
    fn add_edge(&mut self, src: u32, dst: u32, kind: SvfgEdgeKind) {
        self.adj.entry(src).or_default().push(SvfgEdge { dst, kind });
        self.rev_adj.entry(dst).or_default().push(src);
        match kind {
            SvfgEdgeKind::IndirectMemoryChiMu | SvfgEdgeKind::GlobalWriteRead => {
                self.indirect_mem_edges += 1;
            }
            SvfgEdgeKind::LibrarySummaryFlow => {
                self.lib_model_edges += 1;
            }
            _ => {
                self.direct_edges += 1;
            }
        }
    }

    pub fn total_edges(&self) -> usize {
        self.direct_edges + self.indirect_mem_edges + self.lib_model_edges
    }

    /// Finds shortest SVFG path from any seed in `sources` to `target` (for witness construction).
    pub fn shortest_path(&self, sources: &[u32], target: u32, max_depth: usize) -> Option<Vec<u32>> {
        let mut parent: FxHashMap<u32, u32> = FxHashMap::default();
        let mut visited: FxHashSet<u32> = FxHashSet::default();
        let mut q: VecDeque<(u32, usize)> = VecDeque::new();
        for &s in sources {
            if visited.insert(s) {
                q.push_back((s, 0));
                if s == target {
                    return Some(vec![s]);
                }
            }
        }
        while let Some((u, d)) = q.pop_front() {
            if d >= max_depth {
                continue;
            }
            if let Some(nbrs) = self.adj.get(&u) {
                for e in nbrs {
                    if visited.insert(e.dst) {
                        parent.insert(e.dst, u);
                        if e.dst == target {
                            let mut path = vec![target];
                            let mut cur = target;
                            while let Some(&p) = parent.get(&cur) {
                                path.push(p);
                                cur = p;
                            }
                            path.reverse();
                            return Some(path);
                        }
                        q.push_back((e.dst, d + 1));
                    }
                }
            }
        }
        None
    }
}
