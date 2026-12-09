use crate::config::AnalysisConfig;
use crate::interner::FastInterner;
use crate::points_to::AndersenResult;
use cpg_builder::{
    CallSiteMeta, GlobalEdgeList, InitBinding, SyntheticNode, TuShard, NO_INT_VAL,
};
use cpg_core::{EdgeLayer, NodeFlags, NodeKind, Span};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Default)]
pub struct LinkSummary {
    pub cross_tu_direct_calls: usize,
    pub fn_ptr_table_entries: usize,
    pub indirect_calls_resolved: usize,
    pub points_to_edges: usize,
    pub stm_tables_detected: usize,
    pub stm_states: usize,
    pub stm_events: usize,
    pub stm_transitions: usize,
    pub stm_dead_states: Vec<String>,
    pub msg_channels: usize,
    pub msg_flow_edges: usize,
    pub interproc_df_edges: usize,
    pub shared_global_races: Vec<SharedGlobalIssue>,
}

#[derive(Debug, Clone)]
pub struct SharedGlobalIssue {
    pub var_name: String,
    pub writers: Vec<String>,
    pub readers: Vec<String>,
    pub unprotected: bool,
}

pub struct LinkedProgram {
    pub extra_nodes: Vec<SyntheticNode>,
    pub extra_edges: Vec<GlobalEdgeList>,
    pub summary: LinkSummary,
}

/// Executes all whole-program cross-TU linking passes over extracted `TuShard`s:
/// 1. Cross-TU Direct Call linking (`EdgeLayer::Call`)
/// 2. Function Pointer Tables / Ops structs / Dynamic assignments / Callbacks / C++ vtable (`EdgeLayer::IndirectCall` + `PointsTo`)
/// 3. STM (State Transition Matrix) 1D/2D table extraction & Dead-State check (`EdgeLayer::StateTransition`)
/// 4. Message Send/Receive & Event Bus matching (`EdgeLayer::MsgFlow`)
/// 5. Interprocedural DataFlow (`EdgeLayer::DataFlow`) & Shared Global Concurrency check
pub fn link_whole_program(shards: &[TuShard], cfg: &AnalysisConfig, andersen: &AndersenResult) -> LinkedProgram {
    let mut node_bases = Vec::with_capacity(shards.len() + 1);
    let mut total_tu_nodes = 0usize;
    for s in shards {
        node_bases.push(total_tu_nodes as u32);
        total_tu_nodes += s.num_nodes();
    }

    let mut summary = LinkSummary::default();
    let mut extra_nodes: Vec<SyntheticNode> = Vec::new();
    let mut alloc_node = |n: SyntheticNode| -> u32 {
        let id = (total_tu_nodes + extra_nodes.len()) as u32;
        extra_nodes.push(n);
        id
    };

    let mut call_edges: Vec<(u32, u32)> = Vec::new();
    let mut indirect_edges: Vec<(u32, u32)> = Vec::new();
    let mut points_to_edges: Vec<(u32, u32)> = Vec::new();
    let mut stm_edges: Vec<(u32, u32)> = Vec::new();
    let mut msg_edges: Vec<(u32, u32)> = Vec::new();
    let mut df_edges: Vec<(u32, u32)> = Vec::new();

    // -------------------------------------------------------------------------
    // Pass 1: Parallel Global Function Definition Index (dense u32 IDs) & Params/Returns
    // -------------------------------------------------------------------------
    struct TuFnPart {
        tu_idx: usize,
        defs: Vec<(String, u32, bool, bool, usize, Vec<String>, Option<(String, String, bool)>)>,
        params: Vec<(u32, Vec<u32>)>,
        param_names: Vec<(u32, Vec<String>)>,
        returns: Vec<(u32, Vec<u32>)>,
    }

    let tu_parts: Vec<TuFnPart> = shards
        .par_iter()
        .enumerate()
        .map(|(t, s)| {
            let base = node_bases[t];
            let mut local_params: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
            let mut local_returns: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
            if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l) {
                for &(src, dst) in &s.edges[pos].1 {
                    let sk = s.node_kind[src as usize];
                    let dk = s.node_kind[dst as usize];
                    if (sk == NodeKind::FunctionDecl.as_u8() || sk == NodeKind::MethodDecl.as_u8())
                        && dk == NodeKind::ParamDecl.as_u8()
                    {
                        local_params.entry(base + src).or_default().push(base + dst);
                    }
                    if dk == NodeKind::ReturnStmt.as_u8()
                        && (sk == NodeKind::FunctionDecl.as_u8() || sk == NodeKind::MethodDecl.as_u8())
                    {
                        local_returns.entry(base + src).or_default().push(base + dst);
                    }
                }
            }
            let mut usr_by_node: FxHashMap<u32, (&str, &str, bool)> = FxHashMap::default();
            for um in &s.symbol_usrs {
                usr_by_node.insert(
                    um.node_id,
                    (
                        s.symbol_str(um.usr_sym),
                        s.symbol_str(um.scoped_sym),
                        um.is_static != 0,
                    ),
                );
            }
            let mut defs = Vec::new();
            for local_id in 0..s.num_nodes() {
                let k = s.node_kind[local_id];
                if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                    let name = s.symbol_str(s.node_sym[local_id].0);
                    if name.is_empty() {
                        continue;
                    }
                    let gid = base + local_id as u32;
                    let is_def = (s.node_flags[local_id] & NodeFlags::IS_DEFINITION) != 0;
                    let is_static = (s.node_flags[local_id] & NodeFlags::IS_STATIC) != 0;
                    let param_types: Vec<String> = local_params
                        .get(&gid)
                        .map(|ps| {
                            ps.iter()
                                .map(|&pgid| {
                                    let lid = (pgid - base) as usize;
                                    normalize_overload_type(s.symbol_str(s.node_type[lid].0))
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    let arity = param_types.len();
                    let usr_info = usr_by_node
                        .get(&(local_id as u32))
                        .map(|&(u, sc, us)| (u.to_string(), sc.to_string(), us));
                    defs.push((name.to_string(), gid, is_def, is_static, arity, param_types, usr_info));
                }
            }
            let param_names: Vec<(u32, Vec<String>)> = local_params
                .iter()
                .map(|(&fn_gid, ps)| {
                    let names = ps
                        .iter()
                        .map(|&pgid| {
                            let lid = (pgid - base) as usize;
                            s.symbol_str(s.node_sym[lid].0).to_string()
                        })
                        .collect();
                    (fn_gid, names)
                })
                .collect();
            TuFnPart {
                tu_idx: t,
                defs,
                params: local_params.into_iter().collect(),
                param_names,
                returns: local_returns.into_iter().collect(),
            }
        })
        .collect();

    let mut sym_pool = FastInterner::with_capacity(4096);
    let mut fn_defs: FxHashMap<u32, u32> = FxHashMap::default();
    let mut fn_def_counts: FxHashMap<u32, usize> = FxHashMap::default();
    let mut static_fn_defs: FxHashMap<(usize, u32), u32> = FxHashMap::default();
    let mut overload_fn_defs: FxHashMap<(u32, usize), u32> = FxHashMap::default();
    let mut overload_typed_defs: FxHashMap<(u32, usize), Vec<(u32, Vec<String>, bool)>> = FxHashMap::default();
    let mut usr_fn_defs: FxHashMap<u32, u32> = FxHashMap::default();
    let mut fn_params: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut fn_param_names: FxHashMap<u32, Vec<String>> = FxHashMap::default();
    let mut fn_returns: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut fn_id_to_name: FxHashMap<u32, String> = FxHashMap::default();

    for part in tu_parts {
        for (k, v) in part.params {
            fn_params.insert(k, v);
        }
        for (k, v) in part.param_names {
            fn_param_names.insert(k, v);
        }
        for (k, v) in part.returns {
            fn_returns.insert(k, v);
        }
        let t = part.tu_idx;
        for (name, gid, is_def, is_static, arity, param_types, usr_info) in part.defs {
            fn_id_to_name.insert(gid, name.clone());
            let nid_sym = sym_pool.intern(&name);
            if let Some((usr, scoped, u_static)) = usr_info {
                if !usr.is_empty() {
                    let uid = sym_pool.intern(&usr);
                    if is_def || !usr_fn_defs.contains_key(&uid) {
                        usr_fn_defs.insert(uid, gid);
                    }
                }
                if !scoped.is_empty() {
                    let scid = sym_pool.intern(&scoped);
                    if is_def || !usr_fn_defs.contains_key(&scid) {
                        usr_fn_defs.insert(scid, gid);
                    }
                }
                if u_static || is_static {
                    static_fn_defs.insert((t, nid_sym), gid);
                    continue;
                }
            } else if is_static {
                static_fn_defs.insert((t, nid_sym), gid);
                continue;
            }

            if is_def || !overload_fn_defs.contains_key(&(nid_sym, arity)) {
                overload_fn_defs.insert((nid_sym, arity), gid);
            }
            overload_typed_defs
                .entry((nid_sym, arity))
                .or_default()
                .push((gid, param_types.clone(), is_def));
            if is_def {
                *fn_def_counts.entry(nid_sym).or_insert(0) += 1;
            }
            if is_def || !fn_defs.contains_key(&nid_sym) {
                fn_defs.insert(nid_sym, gid);
            }
            if let Some(short) = name.rsplit("::").next() {
                if short != name {
                    let sid = sym_pool.intern(short);
                    if is_def || !overload_fn_defs.contains_key(&(sid, arity)) {
                        overload_fn_defs.insert((sid, arity), gid);
                    }
                    overload_typed_defs
                        .entry((sid, arity))
                        .or_default()
                        .push((gid, param_types.clone(), is_def));
                    if is_def || !fn_defs.contains_key(&sid) {
                        fn_defs.insert(sid, gid);
                    }
                }
            }
        }
    }

    let resolve_fn_typed = |tu_idx: usize, callee_name: &str, arity: Option<usize>, arg_types: Option<&[String]>| -> Option<u32> {
        let cid = sym_pool.get(callee_name)?;
        if let Some(&gid) = static_fn_defs.get(&(tu_idx, cid)) {
            return Some(gid);
        }
        if let Some(ar) = arity {
            if let (Some(atypes), Some(cands)) = (arg_types, overload_typed_defs.get(&(cid, ar))) {
                if cands.len() > 1 && atypes.iter().any(|t| !t.is_empty()) {
                    let mut best: Option<(usize, bool, u32)> = None;
                    for (gid, ptypes, is_def) in cands {
                        let score = atypes
                            .iter()
                            .zip(ptypes.iter())
                            .filter(|(a, p)| !a.is_empty() && !p.is_empty() && (a == p || p.ends_with(a.as_str()) || a.ends_with(p.as_str())))
                            .count();
                        let better = match best {
                            None => true,
                            Some((bs, bdef, _)) => score > bs || (score == bs && *is_def && !bdef),
                        };
                        if better {
                            best = Some((score, *is_def, *gid));
                        }
                    }
                    if let Some((score, _, gid)) = best {
                        if score > 0 {
                            return Some(gid);
                        }
                    }
                }
            }
            if let Some(&gid) = overload_fn_defs.get(&(cid, ar)) {
                return Some(gid);
            }
        }
        if let Some(&gid) = usr_fn_defs.get(&cid) {
            return Some(gid);
        }
        fn_defs.get(&cid).copied()
    };
    let resolve_fn = |tu_idx: usize, callee_name: &str, arity: Option<usize>| -> Option<u32> {
        resolve_fn_typed(tu_idx, callee_name, arity, None)
    };

    // -------------------------------------------------------------------------
    // Pass 2: Collect Function Pointer Tables, Ops Structs, vtable Overrides & Dynamic Callbacks
    // -------------------------------------------------------------------------
    // Key -> set of resolved target function global NodeIds
    let mut ptr_key_to_fns: FxHashMap<String, FxHashSet<u32>> = FxHashMap::default();
    let mut all_table_bindings: BTreeMap<String, Vec<(usize, u32, InitBinding)>> = BTreeMap::new();
    let mut extern_fn_nodes: FxHashMap<String, u32> = FxHashMap::default();
    let mut get_or_alloc_extern_fn = |name: &str, alloc_node: &mut dyn FnMut(SyntheticNode) -> u32| -> u32 {
        if let Some(&gid) = extern_fn_nodes.get(name) {
            gid
        } else {
            let gid = alloc_node(SyntheticNode {
                kind: NodeKind::FunctionDecl,
                flags: NodeFlags::NONE,
                sym: name.to_string(),
                ty: "extern_fn".to_string(),
                span: Span::default(),
            });
            extern_fn_nodes.insert(name.to_string(), gid);
            gid
        }
    };

    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &b in &s.init_bindings {
            let table_name = s.symbol_str(b.table_sym).to_string();
            let field_name = s.symbol_str(b.field_sym).to_string();
            let val_name = s.symbol_str(b.val_sym).to_string();

            if !table_name.is_empty() {
                all_table_bindings
                    .entry(table_name.clone())
                    .or_default()
                    .push((t, base, b));
            }

            if b.is_func_ptr == 1 && !val_name.is_empty() {
                let resolved = resolve_fn(t, &val_name, None).or_else(|| {
                    if matches!(
                        val_name.as_str(),
                        "malloc" | "calloc" | "realloc" | "free" | "memcpy" | "memmove" | "memset"
                            | "strcmp" | "strncmp" | "strlen" | "qsort" | "bsearch"
                    ) {
                        Some(get_or_alloc_extern_fn(&val_name, &mut alloc_node))
                    } else {
                        None
                    }
                });
                if let Some(target_fn) = resolved {
                    summary.fn_ptr_table_entries += 1;
                    let tbl_node = base + b.node_id;
                    points_to_edges.push((tbl_node, target_fn));

                    if !table_name.is_empty() {
                        ptr_key_to_fns.entry(table_name.clone()).or_default().insert(target_fn);
                    }
                    if !field_name.is_empty() {
                        ptr_key_to_fns.entry(field_name.clone()).or_default().insert(target_fn);
                        if !table_name.is_empty() {
                            ptr_key_to_fns
                                .entry(format!("{}.{}", table_name, field_name))
                                .or_default()
                                .insert(target_fn);
                        }
                    }
                }
            }
        }

        // Dynamic function pointer assignments (`obj->cb = my_handler`)
        for &g in &s.global_accesses {
            if g.rhs_fn_sym != u32::MAX {
                let lhs = s.symbol_str(g.var_sym).to_string();
                let rhs_fn = s.symbol_str(g.rhs_fn_sym);
                let resolved = resolve_fn(t, rhs_fn, None).or_else(|| {
                    if matches!(
                        rhs_fn,
                        "malloc" | "calloc" | "realloc" | "free" | "memcpy" | "memmove" | "memset"
                            | "strcmp" | "strncmp" | "strlen"
                    ) {
                        Some(get_or_alloc_extern_fn(rhs_fn, &mut alloc_node))
                    } else {
                        None
                    }
                });
                if let Some(target_fn) = resolved {
                    points_to_edges.push((base + g.access_node, target_fn));
                    if !lhs.is_empty() {
                        ptr_key_to_fns.entry(lhs.clone()).or_default().insert(target_fn);
                        for sep in ['.', ':'] {
                            if let Some(field_part) = lhs.rsplit(sep).next() {
                                if !field_part.is_empty() {
                                    ptr_key_to_fns
                                        .entry(field_part.to_string())
                                        .or_default()
                                        .insert(target_fn);
                                }
                            }
                        }
                        if let Some(field_part) = lhs.rsplit("->").next() {
                            if !field_part.is_empty() {
                                ptr_key_to_fns
                                    .entry(field_part.to_string())
                                    .or_default()
                                    .insert(target_fn);
                            }
                        }
                    }
                }
            }
        }
    }

    // Multi-round propagation: callback arguments (`foo(my_cb)` -> `callee::cb`)
    // and Copy / FieldStore (`D->writer = writer`, `f = G(L)->frealloc`)
    let mut seen_pts_edges: FxHashSet<(u32, u32)> = points_to_edges.iter().copied().collect();
    for _round in 0..4 {
        let mut changed = false;
        for (t, s) in shards.iter().enumerate() {
            let base = node_bases[t];
            let mut call_arg_syms: FxHashMap<u32, Vec<(u16, String)>> = FxHashMap::default();
            for ca in &s.call_args {
                let asym = s.symbol_str(ca.arg_sym);
                if !asym.is_empty() {
                    call_arg_syms
                        .entry(ca.call_node)
                        .or_default()
                        .push((ca.arg_index, asym.to_string()));
                }
            }

            for &cs in &s.call_sites {
                if cs.is_indirect != 0 {
                    continue;
                }
                let callee_name = s.symbol_str(cs.callee_sym);
                if callee_name.is_empty() {
                    continue;
                }
                let caller_name = fn_id_to_name
                    .get(&(base + cs.enclosing_fn))
                    .map(|n| n.as_str())
                    .unwrap_or("");
                let arity = call_arg_syms.get(&cs.call_node).map(|v| v.len());
                let Some(callee_fn) = resolve_fn(t, callee_name, arity) else {
                    continue;
                };
                let Some(pnames) = fn_param_names.get(&callee_fn) else {
                    continue;
                };
                let Some(callee_fn_name) = fn_id_to_name.get(&callee_fn) else {
                    continue;
                };

                let mut args_iter: Vec<(usize, String)> = Vec::new();
                if let Some(ca_list) = call_arg_syms.get(&cs.call_node) {
                    for (idx, asym) in ca_list {
                        args_iter.push((*idx as usize, asym.clone()));
                    }
                } else {
                    for idx in 0..3usize {
                        let asym = get_arg_sym(s, &cs, idx);
                        if !asym.is_empty() {
                            args_iter.push((idx, asym.to_string()));
                        }
                    }
                }

                for (idx, raw_arg) in args_iter {
                    let Some(pname) = pnames.get(idx) else {
                        continue;
                    };
                    if pname.is_empty() {
                        continue;
                    }
                    let arg_clean = strip_fn_ptr_expr(&raw_arg);
                    if arg_clean.is_empty() {
                        continue;
                    }
                    let mut cands: Vec<u32> = Vec::new();
                    if let Some(tf) = resolve_fn(t, arg_clean, None) {
                        cands.push(tf);
                    } else {
                        if !caller_name.is_empty() {
                            let scoped_arg = format!("{}::{}", caller_name, arg_clean);
                            if let Some(set) = ptr_key_to_fns.get(&scoped_arg) {
                                cands.extend(set.iter().copied());
                            }
                        }
                        if cands.is_empty() {
                            if let Some(set) = ptr_key_to_fns.get(arg_clean) {
                                cands.extend(set.iter().copied());
                            }
                        }
                    }
                    if !cands.is_empty() {
                        let key = format!("{}::{}", callee_fn_name, pname);
                        let entry = ptr_key_to_fns.entry(key).or_default();
                        for tf in cands {
                            if entry.insert(tf) {
                                changed = true;
                            }
                            if seen_pts_edges.insert((base + cs.call_node, tf)) {
                                points_to_edges.push((base + cs.call_node, tf));
                            }
                        }
                    }
                }
            }

            // Copy (`kind = 1`) and FieldStore (`kind = 6`) propagation for function pointers
            for &pc in &s.ptr_constraints {
                if pc.kind != 1 && pc.kind != 6 {
                    continue;
                }
                let lhs = s.symbol_str(pc.lhs_sym);
                let rhs = strip_fn_ptr_expr(s.symbol_str(pc.rhs_sym));
                if lhs.is_empty() || rhs.is_empty() {
                    continue;
                }
                let enc_name = fn_id_to_name
                    .get(&(base + pc.enclosing_fn))
                    .map(|n| n.as_str())
                    .unwrap_or("");
                let mut rhs_fns: Vec<u32> = Vec::new();
                if let Some(tf) = resolve_fn(t, rhs, None) {
                    rhs_fns.push(tf);
                }
                if !enc_name.is_empty() {
                    let scoped_r = format!("{}::{}", enc_name, rhs);
                    if let Some(set) = ptr_key_to_fns.get(&scoped_r) {
                        rhs_fns.extend(set.iter().copied());
                    }
                }
                if rhs_fns.is_empty() {
                    if let Some(set) = ptr_key_to_fns.get(rhs) {
                        rhs_fns.extend(set.iter().copied());
                    }
                }
                if rhs_fns.is_empty() {
                    continue;
                }
                if pc.kind == 6 {
                    let fld = s.symbol_str(pc.field_sym);
                    if !fld.is_empty() {
                        for key in [fld.to_string(), format!("{}.{}", lhs, fld)] {
                            let entry = ptr_key_to_fns.entry(key).or_default();
                            for &tf in &rhs_fns {
                                if entry.insert(tf) {
                                    changed = true;
                                }
                            }
                        }
                    }
                } else {
                    let target_key = if !enc_name.is_empty()
                        && !lhs.contains("::")
                        && !lhs.contains('.')
                        && !lhs.contains("->")
                    {
                        format!("{}::{}", enc_name, lhs)
                    } else {
                        lhs.to_string()
                    };
                    let entry = ptr_key_to_fns.entry(target_key).or_default();
                    for &tf in &rhs_fns {
                        if entry.insert(tf) {
                            changed = true;
                        }
                    }
                    if let Some(fld) = lhs.rsplit("->").next().filter(|f| *f != lhs) {
                        let e2 = ptr_key_to_fns.entry(fld.to_string()).or_default();
                        for &tf in &rhs_fns {
                            if e2.insert(tf) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Also register callbacks from `register_cb_apis` (e.g. `uv_async_init`, `register_handler`)
    let mut msg_key_to_callbacks: FxHashMap<String, Vec<u32>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            for rule in &cfg.register_cb_apis {
                if cname == rule.func_name {
                    let cb_sym = get_arg_sym(s, &cs, rule.cb_arg);
                    let key_sym = get_arg_key(s, &cs, rule.key_arg);
                    if let Some(target_fn) = resolve_fn(t, cb_sym, None) {
                        let call_gid = base + cs.call_node;
                        points_to_edges.push((call_gid, target_fn));
                        if !key_sym.is_empty() {
                            ptr_key_to_fns.entry(key_sym.clone()).or_default().insert(target_fn);
                            msg_key_to_callbacks.entry(key_sym).or_default().push(target_fn);
                        }
                    }
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Pass 3: Parallel Cross-TU Direct Call Linking + Indirect Call Resolution + Positional Interproc DataFlow
    // -------------------------------------------------------------------------
    struct Pass3Part {
        calls: Vec<(u32, u32)>,
        indirects: Vec<(u32, u32)>,
        dfs: Vec<(u32, u32)>,
    }

    let p3_parts: Vec<Pass3Part> = shards
        .par_iter()
        .enumerate()
        .map(|(t, s)| {
            let base = node_bases[t];
            let mut part = Pass3Part {
                calls: Vec::new(),
                indirects: Vec::new(),
                dfs: Vec::new(),
            };
            let mut call_args_map: FxHashMap<u32, Vec<(u16, u32)>> = FxHashMap::default();
            for ca in &s.call_args {
                call_args_map
                    .entry(ca.call_node)
                    .or_default()
                    .push((ca.arg_index, base + ca.arg_node));
            }
            let mut intra_call_target: FxHashMap<u32, u32> = FxHashMap::default();
            if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Call.as_u32(), |(l, _)| *l) {
                for &(u, v) in &s.edges[pos].1 {
                    intra_call_target.entry(u).or_insert(base + v);
                }
            }

            for &cs in &s.call_sites {
                let call_gid = base + cs.call_node;
                let callee_name = s.symbol_str(cs.callee_sym);
                if callee_name.is_empty() {
                    continue;
                }
                let arity = call_args_map.get(&cs.call_node).map(|v| v.len());

                if cs.is_indirect == 0 {
                    let arg_types_opt: Option<Vec<String>> = call_args_map.get(&cs.call_node).map(|args| {
                        let mut sorted = args.clone();
                        sorted.sort_by_key(|&(idx, _)| idx);
                        sorted
                            .iter()
                            .map(|&(_, arg_gid)| {
                                let lid = (arg_gid - base) as usize;
                                normalize_overload_type(s.symbol_str(s.node_type[lid].0))
                            })
                            .collect()
                    });
                    let resolved_target = if let Some(&intra_t) = intra_call_target.get(&cs.call_node).filter(|_| callee_name.contains("::")) {
                        Some(intra_t)
                    } else {
                        let cand = resolve_fn_typed(t, callee_name, arity, arg_types_opt.as_deref());
                        if let Some(tf) = cand {
                            let is_overloaded = callee_name.contains("::") && sym_pool.get(callee_name).and_then(|cid| fn_def_counts.get(&cid)).is_some_and(|&c| c > 1);
                            if is_overloaded && tf == base + cs.enclosing_fn {
                                None
                            } else {
                                part.calls.push((call_gid, tf));
                                Some(tf)
                            }
                        } else {
                            None
                        }
                    };
                    if let Some(target_fn) = resolved_target {
                        if let Some(params) = fn_params.get(&target_fn) {
                            if let Some(actual_args) = call_args_map.get(&cs.call_node) {
                                for &(idx, arg_gid) in actual_args {
                                    if let Some(&param_gid) = params.get(idx as usize) {
                                        part.dfs.push((arg_gid, param_gid));
                                    }
                                }
                            } else {
                                for &p in params {
                                    part.dfs.push((call_gid, p));
                                }
                            }
                        }
                        if let Some(rets) = fn_returns.get(&target_fn) {
                            for &r in rets {
                                part.dfs.push((r, call_gid));
                            }
                        }
                    }
                } else {
                    let mut targets: FxHashSet<u32> = FxHashSet::default();
                    let clean_callee = strip_fn_ptr_expr(callee_name);
                    let enc_fn_name = fn_id_to_name
                        .get(&(base + cs.enclosing_fn))
                        .map(|n| n.as_str())
                        .unwrap_or("");
                    if !enc_fn_name.is_empty() && !clean_callee.contains("::") {
                        let scoped_key = format!("{}::{}", enc_fn_name, clean_callee);
                        if let Some(set) = ptr_key_to_fns.get(&scoped_key) {
                            targets.extend(set.iter().copied());
                        }
                    }
                    if targets.is_empty() {
                        for cand in [callee_name, clean_callee] {
                            if let Some(set) = ptr_key_to_fns.get(cand) {
                                targets.extend(set.iter().copied());
                            }
                            if let Some(field_only) = cand.rsplit('.').next() {
                                if let Some(set) = ptr_key_to_fns.get(field_only) {
                                    targets.extend(set.iter().copied());
                                }
                            }
                            if let Some(field_only) = cand.rsplit("->").next() {
                                if let Some(set) = ptr_key_to_fns.get(field_only) {
                                    targets.extend(set.iter().copied());
                                }
                            }
                            if let Some(field_only) = cand.rsplit("::").next() {
                                if let Some(set) = ptr_key_to_fns.get(field_only) {
                                    targets.extend(set.iter().copied());
                                }
                            }
                        }
                    }
                    for key in [
                        callee_name,
                        clean_callee,
                        clean_callee.rsplit("::").next().unwrap_or(""),
                        clean_callee.rsplit("->").next().unwrap_or(""),
                        clean_callee.rsplit('.').next().unwrap_or(""),
                    ] {
                        if let Some(pts_set) = andersen.pts.get(key) {
                            for target_name in pts_set {
                                if let Some(target_fn) = resolve_fn(t, target_name, arity) {
                                    targets.insert(target_fn);
                                }
                            }
                        }
                    }
                    for target_fn in targets {
                        part.indirects.push((call_gid, target_fn));
                    }
                }
            }
            part
        })
        .collect();

    for p in p3_parts {
        summary.cross_tu_direct_calls += p.calls.len();
        summary.indirect_calls_resolved += p.indirects.len();
        summary.interproc_df_edges += p.dfs.len();
        call_edges.extend(p.calls);
        indirect_edges.extend(p.indirects);
        df_edges.extend(p.dfs);
    }

    // -------------------------------------------------------------------------
    // Pass 4: STM (State Transition Matrix) Table Extraction & Dead-State Analysis
    // -------------------------------------------------------------------------
    let mut stm_event_nodes: FxHashMap<String, u32> = FxHashMap::default();

    for (table_name, bindings) in &all_table_bindings {
        let lower_name = table_name.to_ascii_lowercase();
        let matched_rule = cfg
            .stm_tables
            .iter()
            .find(|r| lower_name.contains(&r.table_name_contains.to_ascii_lowercase()));

        // Auto-detect 2D STM table: has >=2 entries with row_idx >= 0 && col_idx >= 0 and function pointers
        let has_2d_fn_ptrs = bindings
            .iter()
            .filter(|(_, _, b)| b.row_idx >= 0 && b.col_idx >= 0 && b.is_func_ptr == 1)
            .count()
            >= 2;

        if matched_rule.is_none() && !has_2d_fn_ptrs {
            continue;
        }

        summary.stm_tables_detected += 1;

        // Group bindings by `(row_idx, col_idx)` -> one transition cell
        let mut cells: BTreeMap<(i64, i64), Vec<(usize, u32, InitBinding)>> = BTreeMap::new();
        for &(t, base, b) in bindings {
            if b.row_idx >= 0 {
                cells.entry((b.row_idx, b.col_idx)).or_default().push((t, base, b));
            }
        }

        let mut state_nodes: FxHashMap<String, u32> = FxHashMap::default();
        let mut outgoing_states: FxHashMap<String, Vec<String>> = FxHashMap::default();
        let mut initial_state: Option<String> = None;

        for ((row, col), cell_bindings) in cells {
            let mut cur_state = if col >= 0 {
                format!("{}::S{}", table_name, row)
            } else {
                String::new()
            };
            let mut event_name = if col >= 0 {
                format!("{}::E{}", table_name, col)
            } else {
                String::new()
            };
            let mut next_state = String::new();
            let mut action_fn: Option<String> = None;
            let mut guard_fn: Option<String> = None;

            for &(t, _, b) in &cell_bindings {
                let s = &shards[t];
                let fname = s.symbol_str(b.field_sym);
                let vname = s.symbol_str(b.val_sym);
                let vstr = if !vname.is_empty() {
                    vname.to_string()
                } else if b.val_int != NO_INT_VAL {
                    b.val_int.to_string()
                } else {
                    String::new()
                };

                if let Some(rule) = matched_rule {
                    if rule.cur_state_field.as_deref() == Some(fname) && !vstr.is_empty() {
                        cur_state = vstr.clone();
                    } else if rule.event_field.as_deref() == Some(fname) && !vstr.is_empty() {
                        event_name = vstr.clone();
                    } else if rule.next_state_field.as_deref() == Some(fname) && !vstr.is_empty() {
                        next_state = vstr.clone();
                    } else if rule.action_field.as_deref() == Some(fname) && b.is_func_ptr == 1 {
                        action_fn = Some(vname.to_string());
                    } else if rule.guard_field.as_deref() == Some(fname) && b.is_func_ptr == 1 {
                        guard_fn = Some(vname.to_string());
                    } else if b.is_func_ptr == 1 && action_fn.is_none() {
                        action_fn = Some(vname.to_string());
                    }
                } else if b.is_func_ptr == 1 && action_fn.is_none() {
                    action_fn = Some(vname.to_string());
                } else if fname.contains("next") && !vstr.is_empty() {
                    next_state = vstr.clone();
                } else if fname.contains("event") && !vstr.is_empty() {
                    event_name = vstr.clone();
                } else if fname.contains("state") && cur_state.is_empty() && !vstr.is_empty() {
                    cur_state = vstr.clone();
                }
            }

            if cur_state.is_empty() || (next_state.is_empty() && action_fn.is_none()) {
                continue;
            }
            if next_state.is_empty() {
                next_state = cur_state.clone();
            }
            if event_name.is_empty() {
                event_name = format!("EV_{}", row);
            }
            if initial_state.is_none() {
                initial_state = Some(cur_state.clone());
            }

            let cur_nid = *state_nodes.entry(cur_state.clone()).or_insert_with(|| {
                summary.stm_states += 1;
                alloc_node(SyntheticNode {
                    kind: NodeKind::State,
                    flags: NodeFlags::NONE,
                    sym: cur_state.clone(),
                    ty: table_name.clone(),
                    span: Span::default(),
                })
            });

            let next_nid = *state_nodes.entry(next_state.clone()).or_insert_with(|| {
                summary.stm_states += 1;
                alloc_node(SyntheticNode {
                    kind: NodeKind::State,
                    flags: NodeFlags::NONE,
                    sym: next_state.clone(),
                    ty: table_name.clone(),
                    span: Span::default(),
                })
            });

            let ev_nid = *stm_event_nodes.entry(event_name.clone()).or_insert_with(|| {
                summary.stm_events += 1;
                alloc_node(SyntheticNode {
                    kind: NodeKind::Event,
                    flags: NodeFlags::NONE,
                    sym: event_name.clone(),
                    ty: table_name.clone(),
                    span: Span::default(),
                })
            });

            let trans_label = format!("{} --[{}]--> {}", cur_state, event_name, next_state);
            let trans_nid = alloc_node(SyntheticNode {
                kind: NodeKind::StmTransition,
                flags: NodeFlags::NONE,
                sym: trans_label,
                ty: table_name.clone(),
                span: Span::default(),
            });
            summary.stm_transitions += 1;

            stm_edges.push((cur_nid, trans_nid));
            stm_edges.push((ev_nid, trans_nid));
            stm_edges.push((trans_nid, next_nid));
            outgoing_states
                .entry(cur_state)
                .or_default()
                .push(next_state);

            if let Some(afn) = action_fn {
                let opt_gid = resolve_fn(0, &afn, None).or_else(|| {
                    sym_pool.get(&afn).and_then(|cid| {
                        (0..shards.len()).find_map(|ti| static_fn_defs.get(&(ti, cid)).copied())
                    })
                });
                if let Some(fn_gid) = opt_gid {
                    indirect_edges.push((trans_nid, fn_gid));
                    summary.indirect_calls_resolved += 1;
                }
            }
            if let Some(gfn) = guard_fn {
                let opt_gid = resolve_fn(0, &gfn, None).or_else(|| {
                    sym_pool.get(&gfn).and_then(|cid| {
                        (0..shards.len()).find_map(|ti| static_fn_defs.get(&(ti, cid)).copied())
                    })
                });
                if let Some(fn_gid) = opt_gid {
                    indirect_edges.push((trans_nid, fn_gid));
                    summary.indirect_calls_resolved += 1;
                }
            }
        }

        // Dead-state reachability check from initial state
        if let Some(init) = initial_state {
            let mut visited: FxHashSet<String> = FxHashSet::default();
            let mut stack = vec![init];
            while let Some(st) = stack.pop() {
                if visited.insert(st.clone()) {
                    if let Some(nexts) = outgoing_states.get(&st) {
                        for n in nexts {
                            if !visited.contains(n) {
                                stack.push(n.clone());
                            }
                        }
                    }
                }
            }
            for st in state_nodes.keys() {
                if !visited.contains(st) {
                    summary.stm_dead_states.push(st.clone());
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Pass 5: Message Send/Receive & Async Event Bus Linking (`EdgeLayer::MsgFlow`)
    // -------------------------------------------------------------------------
    // Collect switch cases by `(case_sym)` and `(case_int)` for message dispatchers
    let mut case_by_key: FxHashMap<String, Vec<u32>> = FxHashMap::default();
    let mut recv_fns: FxHashSet<u32> = FxHashSet::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            if cfg.recv_apis.iter().any(|r| r.func_name == cname) && cs.enclosing_fn != u32::MAX {
                recv_fns.insert(base + cs.enclosing_fn);
            }
        }
        for &sc in &s.switch_cases {
            let csym = s.symbol_str(sc.case_sym);
            if !csym.is_empty() {
                case_by_key.entry(csym.to_string()).or_default().push(base + sc.case_node);
            }
            if sc.case_int != NO_INT_VAL {
                case_by_key
                    .entry(format!("INT:{}", sc.case_int))
                    .or_default()
                    .push(base + sc.case_node);
            }
        }
    }

    let mut msg_channel_nodes: FxHashMap<String, u32> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            for rule in &cfg.send_apis {
                if cname != rule.func_name {
                    continue;
                }
                let primary_key = if let Some(mid_arg) = rule.msg_id_arg {
                    get_arg_key(s, &cs, mid_arg)
                } else {
                    get_arg_key(s, &cs, rule.channel_arg)
                };
                let int_key = rule
                    .msg_id_arg
                    .or(Some(rule.channel_arg))
                    .and_then(|idx| get_arg_int(&cs, idx))
                    .map(|v| format!("INT:{}", v));
                let chan_key = get_arg_key(s, &cs, rule.channel_arg);

                let mut receivers: Vec<u32> = Vec::new();
                if !primary_key.is_empty() {
                    if let Some(cases) = case_by_key.get(&primary_key) {
                        receivers.extend(cases.iter().copied());
                    }
                    if let Some(cbs) = msg_key_to_callbacks.get(&primary_key) {
                        receivers.extend(cbs.iter().copied());
                    }
                    if let Some(&ev_nid) = stm_event_nodes.get(&primary_key) {
                        receivers.push(ev_nid);
                    }
                }
                if receivers.is_empty() {
                    if let Some(ref ik) = int_key {
                        if let Some(cases) = case_by_key.get(ik) {
                            receivers.extend(cases.iter().copied());
                        }
                    }
                }
                if !chan_key.is_empty() && chan_key != primary_key {
                    if let Some(cbs) = msg_key_to_callbacks.get(&chan_key) {
                        receivers.extend(cbs.iter().copied());
                    }
                }

                if !receivers.is_empty() {
                    let hub_key = if !primary_key.is_empty() {
                        primary_key
                    } else if let Some(ik) = int_key {
                        ik
                    } else {
                        chan_key
                    };
                    let hub_nid = *msg_channel_nodes.entry(hub_key.clone()).or_insert_with(|| {
                        summary.msg_channels += 1;
                        alloc_node(SyntheticNode {
                            kind: NodeKind::MsgChannel,
                            flags: NodeFlags::NONE,
                            sym: hub_key.clone(),
                            ty: cname.to_string(),
                            span: Span::default(),
                        })
                    });

                    let sender_gid = base + cs.call_node;
                    msg_edges.push((sender_gid, hub_nid));
                    summary.msg_flow_edges += 1;
                    for r_gid in receivers {
                        msg_edges.push((hub_nid, r_gid));
                        summary.msg_flow_edges += 1;
                    }
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Pass 6: Concurrency / Shared Mutable Global Access Check
    // -------------------------------------------------------------------------
    let lock_set: FxHashSet<&str> = cfg.lock_apis.iter().map(|s| s.as_str()).collect();
    let mut locked_fns: FxHashSet<u32> = FxHashSet::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &cs in &s.call_sites {
            if cs.enclosing_fn != u32::MAX && lock_set.contains(s.symbol_str(cs.callee_sym)) {
                locked_fns.insert(base + cs.enclosing_fn);
            }
        }
    }

    let mut global_writers: FxHashMap<String, FxHashSet<u32>> = FxHashMap::default();
    let mut global_readers: FxHashMap<String, FxHashSet<u32>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &g in &s.global_accesses {
            if g.is_global == 1 && g.enclosing_fn != u32::MAX {
                let vname = s.symbol_str(g.var_sym).to_string();
                if vname.is_empty() {
                    continue;
                }
                let fn_gid = base + g.enclosing_fn;
                if g.is_write == 1 {
                    global_writers.entry(vname).or_default().insert(fn_gid);
                } else {
                    global_readers.entry(vname).or_default().insert(fn_gid);
                }
            }
        }
    }

    for (var_name, writers) in &global_writers {
        let readers = global_readers.get(var_name);
        let mut all_fns: FxHashSet<u32> = writers.clone();
        if let Some(r) = readers {
            all_fns.extend(r.iter().copied());
        }
        if all_fns.len() >= 2 {
            let unprotected = writers.iter().any(|fn_id| !locked_fns.contains(fn_id));
            let w_names: Vec<String> = writers
                .iter()
                .filter_map(|id| fn_id_to_name.get(id).cloned())
                .collect();
            let r_names: Vec<String> = readers
                .map(|rs| {
                    rs.iter()
                        .filter_map(|id| fn_id_to_name.get(id).cloned())
                        .collect()
                })
                .unwrap_or_default();
            summary.shared_global_races.push(SharedGlobalIssue {
                var_name: var_name.clone(),
                writers: w_names,
                readers: r_names,
                unprotected,
            });
        }
    }

    summary.points_to_edges = points_to_edges.len();

    let extra_edges = vec![
        GlobalEdgeList { layer_id: EdgeLayer::Call.as_u32(), edges: call_edges },
        GlobalEdgeList { layer_id: EdgeLayer::IndirectCall.as_u32(), edges: indirect_edges },
        GlobalEdgeList { layer_id: EdgeLayer::PointsTo.as_u32(), edges: points_to_edges },
        GlobalEdgeList { layer_id: EdgeLayer::StateTransition.as_u32(), edges: stm_edges },
        GlobalEdgeList { layer_id: EdgeLayer::MsgFlow.as_u32(), edges: msg_edges },
        GlobalEdgeList { layer_id: EdgeLayer::DataFlow.as_u32(), edges: df_edges },
    ];

    LinkedProgram {
        extra_nodes,
        extra_edges,
        summary,
    }
}

fn get_arg_sym<'a>(s: &'a TuShard, cs: &CallSiteMeta, idx: usize) -> &'a str {
    let raw = match idx {
        0 => cs.arg0_sym,
        1 => cs.arg1_sym,
        2 => cs.arg2_sym,
        _ => u32::MAX,
    };
    s.symbol_str(raw)
}

fn get_arg_int(cs: &CallSiteMeta, idx: usize) -> Option<i64> {
    let v = match idx {
        0 => cs.arg0_int,
        1 => cs.arg1_int,
        2 => cs.arg2_int,
        _ => NO_INT_VAL,
    };
    if v == NO_INT_VAL { None } else { Some(v) }
}

fn get_arg_key(s: &TuShard, cs: &CallSiteMeta, idx: usize) -> String {
    let sym = get_arg_sym(s, cs, idx);
    if !sym.is_empty() {
        return sym.to_string();
    }
    if let Some(v) = get_arg_int(cs, idx) {
        return format!("INT:{}", v);
    }
    String::new()
}


fn normalize_overload_type(ty: &str) -> String {
    ty.replace("const ", "")
        .replace("volatile ", "")
        .replace("struct ", "")
        .replace("class ", "")
        .replace('&', "")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

fn strip_fn_ptr_expr(mut s: &str) -> &str {
    loop {
        s = s.trim();
        if let Some(rest) = s.strip_prefix('&') {
            s = rest;
            continue;
        }
        if s.starts_with('(') {
            let mut depth = 0i32;
            let mut close_idx = None;
            for (i, ch) in s.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 {
                            close_idx = Some(i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(ci) = close_idx {
                let after = s[ci + 1..].trim();
                if !after.is_empty() {
                    s = after;
                    continue;
                }
                if s.ends_with(')') {
                    s = &s[1..ci];
                    continue;
                }
            }
        }
        if let Some(rest) = s.strip_prefix('*') {
            s = rest;
            continue;
        }
        break;
    }
    s.trim()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::points_to::solve_andersen_points_to;
    use cpg_builder::{CallSiteMeta, PtrConstraint, TuShardBuilder};
    use cpg_core::{EdgeLayer, NodeFlags, NodeKind, Span, SymbolId};

    #[test]
    fn resolves_multihop_callback_param_and_star_member_field_indirect_calls() {
        let mut b = TuShardBuilder::with_capacity("cb_link.c", 32, 32);
        let sp = Span { file_id: 0, start_byte: 0, len: 10 };
        let tu = b.add_node(NodeKind::TranslationUnit, NodeFlags::IS_DEFINITION, SymbolId::NONE, SymbolId::NONE, sp);

        let my_cb_sym = b.intern("my_cb");
        let my_cb = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, my_cb_sym, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, my_cb);

        let disp_sym = b.intern("dispatch");
        let disp = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, disp_sym, SymbolId::NONE, sp);
        let cb_sym = b.intern("cb");
        let cb_param = b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, cb_sym, SymbolId::NONE, sp);
        let d_sym = b.intern("D");
        let writer_sym = b.intern("writer");
        let star_d_writer = b.intern("(*D->writer)");
        let cb_call = b.add_node(NodeKind::CallExpr, NodeFlags::IS_INDIRECT, cb_sym, SymbolId::NONE, sp);
        let w_call = b.add_node(NodeKind::CallExpr, NodeFlags::IS_INDIRECT, star_d_writer, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, disp);
        b.add_edge(EdgeLayer::Ast, disp, cb_param);
        b.add_edge(EdgeLayer::Ast, disp, cb_call);
        b.add_edge(EdgeLayer::Ast, disp, w_call);
        b.add_ptr_constraint(PtrConstraint {
            node_id: disp.0,
            enclosing_fn: disp.0,
            lhs_sym: d_sym.0,
            rhs_sym: cb_sym.0,
            field_sym: writer_sym.0,
            kind: 6,
            _pad: [0; 3],
        });
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            call_node: cb_call.0, enclosing_fn: disp.0, callee_sym: cb_sym.0,
            arg0_sym: u32::MAX, arg1_sym: u32::MAX, arg2_sym: u32::MAX,
            is_indirect: 1, _pad: [0; 7],
        });
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            call_node: w_call.0, enclosing_fn: disp.0, callee_sym: star_d_writer.0,
            arg0_sym: u32::MAX, arg1_sym: u32::MAX, arg2_sym: u32::MAX,
            is_indirect: 1, _pad: [0; 7],
        });

        let reg_sym = b.intern("register_cb");
        let reg = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, reg_sym, SymbolId::NONE, sp);
        let rcb_param = b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, cb_sym, SymbolId::NONE, sp);
        let call_disp = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, disp_sym, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, reg);
        b.add_edge(EdgeLayer::Ast, reg, rcb_param);
        b.add_edge(EdgeLayer::Ast, reg, call_disp);
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            call_node: call_disp.0, enclosing_fn: reg.0, callee_sym: disp_sym.0,
            arg0_sym: cb_sym.0, arg1_sym: u32::MAX, arg2_sym: u32::MAX,
            is_indirect: 0, _pad: [0; 7],
        });

        let app_sym = b.intern("app");
        let app = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, app_sym, SymbolId::NONE, sp);
        let call_reg = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, reg_sym, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, app);
        b.add_edge(EdgeLayer::Ast, app, call_reg);
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            call_node: call_reg.0, enclosing_fn: app.0, callee_sym: reg_sym.0,
            arg0_sym: my_cb_sym.0, arg1_sym: u32::MAX, arg2_sym: u32::MAX,
            is_indirect: 0, _pad: [0; 7],
        });

        let shards = vec![b.finish()];
        let andersen = solve_andersen_points_to(&shards);
        let linked = link_whole_program(&shards, &AnalysisConfig::default(), &andersen);
        let ind_edges = &linked.extra_edges.iter().find(|e| e.layer_id == EdgeLayer::IndirectCall.as_u32()).unwrap().edges;
        assert!(
            ind_edges.contains(&(cb_call.0, my_cb.0)),
            "expected cb_call -> my_cb indirect edge, got {:?}",
            ind_edges
        );
        assert!(
            ind_edges.contains(&(w_call.0, my_cb.0)),
            "expected (*D->writer) -> my_cb indirect edge, got {:?}",
            ind_edges
        );
    }
}
