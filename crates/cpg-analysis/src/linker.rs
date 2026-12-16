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

#[inline]
fn is_std_extern_fn(name: &str) -> bool {
    matches!(
        name,
        "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "memcpy"
            | "memmove"
            | "memset"
            | "strcmp"
            | "strncmp"
            | "strcasecmp"
            | "strncasecmp"
            | "strlen"
            | "qsort"
            | "bsearch"
    )
}

#[inline]
fn is_msg_id_field(field: &str) -> bool {
    let f = field.to_ascii_lowercase();
    matches!(
        f.as_str(),
        "type" | "id" | "cmd" | "event" | "evt" | "kind" | "opcode" | "msg_id" | "msg_type" | "code"
    )
}

#[inline]
fn is_initial_state_hint(state: &str) -> bool {
    let u = state.to_ascii_uppercase();
    u.contains("INIT")
        || u.contains("IDLE")
        || u.contains("START")
        || u.contains("CLOSED")
        || u.contains("BOOT")
        || u.contains("RESET")
}

/// Normalize channel / message variable names (strip `&`, `*`, parens, and macro wrappers like `MACRO(x)`).
fn normalize_msg_key(raw: &str) -> String {
    let mut s = strip_fn_ptr_expr(raw).trim();
    // Unwrap single-argument uppercase macro calls such as `TCPIP_MSG_VAR_REF(msg)`
    if let Some(open) = s.find('(') {
        if s.ends_with(')') {
            let prefix = s[..open].trim();
            if !prefix.is_empty()
                && prefix
                    .chars()
                    .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
            {
                let inner = s[open + 1..s.len() - 1].trim();
                if !inner.is_empty() && !inner.contains(',') {
                    s = strip_fn_ptr_expr(inner).trim();
                }
            }
        }
    }
    s.to_string()
}

/// Executes all whole-program cross-TU linking passes over extracted `TuShard`s:
/// 1. Cross-TU Direct Call linking (`EdgeLayer::Call`)
/// 2. Function Pointer Tables / Ops structs / Dynamic assignments / Callbacks / C++ vtable (`EdgeLayer::IndirectCall` + `PointsTo`)
/// 3. STM (State Transition Matrix) 1D/2D table extraction & Dead-State check (`EdgeLayer::StateTransition`)
/// 4. Message Send/Receive & Event Bus matching (`EdgeLayer::MsgFlow`)
/// 5. Interprocedural DataFlow (`EdgeLayer::DataFlow`) & Shared Global Concurrency check
pub fn link_whole_program(
    shards: &[TuShard],
    cfg: &AnalysisConfig,
    andersen: &AndersenResult,
) -> LinkedProgram {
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

    // Pre-index CallArgMeta per shard for arbitrary-index argument lookups (arg_index >= 0)
    let shard_call_args: Vec<FxHashMap<u32, Vec<(u16, u32, i64)>>> = shards
        .par_iter()
        .map(|s| {
            let mut m: FxHashMap<u32, Vec<(u16, u32, i64)>> = FxHashMap::default();
            for ca in &s.call_args {
                m.entry(ca.call_node)
                    .or_default()
                    .push((ca.arg_index, ca.arg_sym, ca.arg_int));
            }
            m
        })
        .collect();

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
                    defs.push((
                        name.to_string(),
                        gid,
                        is_def,
                        is_static,
                        arity,
                        param_types,
                        usr_info,
                    ));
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
    let mut static_fn_is_def: FxHashSet<(usize, u32)> = FxHashSet::default();
    let mut static_usr_fn_defs: FxHashMap<(usize, u32), u32> = FxHashMap::default();
    let mut static_usr_fn_is_def: FxHashSet<(usize, u32)> = FxHashSet::default();
    let mut overload_fn_defs: FxHashMap<(u32, usize), u32> = FxHashMap::default();
    let mut overload_typed_defs: FxHashMap<(u32, usize), Vec<(u32, Vec<String>, bool)>> =
        FxHashMap::default();
    let mut usr_fn_defs: FxHashMap<u32, u32> = FxHashMap::default();
    let mut usr_fn_is_def: FxHashSet<u32> = FxHashSet::default();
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
            let internal_linkage = is_static || usr_info.as_ref().is_some_and(|(_, _, us)| *us);
            if internal_linkage {
                if let Some((usr, scoped, _)) = usr_info {
                    if !usr.is_empty() {
                        let uid = sym_pool.intern(&usr);
                        if !static_usr_fn_defs.contains_key(&(t, uid))
                            || (is_def && !static_usr_fn_is_def.contains(&(t, uid)))
                        {
                            static_usr_fn_defs.insert((t, uid), gid);
                            if is_def {
                                static_usr_fn_is_def.insert((t, uid));
                            }
                        }
                    }
                    if !scoped.is_empty() {
                        let scid = sym_pool.intern(&scoped);
                        if !static_usr_fn_defs.contains_key(&(t, scid))
                            || (is_def && !static_usr_fn_is_def.contains(&(t, scid)))
                        {
                            static_usr_fn_defs.insert((t, scid), gid);
                            if is_def {
                                static_usr_fn_is_def.insert((t, scid));
                            }
                        }
                    }
                }
                if !static_fn_defs.contains_key(&(t, nid_sym))
                    || (is_def && !static_fn_is_def.contains(&(t, nid_sym)))
                {
                    static_fn_defs.insert((t, nid_sym), gid);
                    if is_def {
                        static_fn_is_def.insert((t, nid_sym));
                    }
                }
                continue;
            }
            if let Some((usr, scoped, _)) = usr_info {
                if !usr.is_empty() {
                    let uid = sym_pool.intern(&usr);
                    if !usr_fn_defs.contains_key(&uid)
                        || (is_def && !usr_fn_is_def.contains(&uid))
                    {
                        usr_fn_defs.insert(uid, gid);
                        if is_def {
                            usr_fn_is_def.insert(uid);
                        }
                    }
                }
                if !scoped.is_empty() {
                    let scid = sym_pool.intern(&scoped);
                    if !usr_fn_defs.contains_key(&scid)
                        || (is_def && !usr_fn_is_def.contains(&scid))
                    {
                        usr_fn_defs.insert(scid, gid);
                        if is_def {
                            usr_fn_is_def.insert(scid);
                        }
                    }
                }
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

    let resolve_fn_typed = |tu_idx: usize,
                            callee_name: &str,
                            arity: Option<usize>,
                            arg_types: Option<&[String]>|
     -> Option<u32> {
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
                            .filter(|(a, p)| {
                                !a.is_empty()
                                    && !p.is_empty()
                                    && (a == p
                                        || p.ends_with(a.as_str())
                                        || a.ends_with(p.as_str()))
                            })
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
    // Exact canonical USR maps for direct calls (`call_node -> callee_usr`) and virtual overrides (`base_usr -> {override_gid}`).
    let mut prototype_kinds = FxHashMap::default();
    // The same member-pointer parameter may receive several methods.
    // These records describe possible bindings, not one exact callee.
    let mut member_refs: FxHashMap<_, Vec<(&str, bool, bool)>> = FxHashMap::default();
    let mut call_node_usr: FxHashMap<(usize, u32), (String, bool)> = FxHashMap::default();
    // Calls whose USR is only a hint (the fuzzy front end's overload choice): when no definition
    // has it, the call is resolved by name as if it had none.
    let mut hint_usr_calls: FxHashSet<(usize, u32)> = FxHashSet::default();
    for (t, s) in shards.iter().enumerate() {
        for um in &s.symbol_usrs {
            let lid = um.node_id as usize;
            if s.node_kind.get(lid) == Some(&NodeKind::FunctionDecl.as_u8()) && um._pad != [0; 3] {
                prototype_kinds.insert(node_bases[t] + um.node_id, um._pad);
            }
            if lid < s.node_kind.len() && s.node_kind[lid] == NodeKind::CallExpr.as_u8() {
                let ustr = s.symbol_str(um.usr_sym);
                if !ustr.is_empty() {
                    if matches!(um._pad[0], 0xfd | 0xfe) {
                        member_refs.entry((t, um.node_id)).or_default()
                            .push((ustr, um.is_static != 0, um._pad[0] == 0xfe));
                        continue;
                    }
                    if um._pad[0] == 0xfa {
                        hint_usr_calls.insert((t, um.node_id));
                    }
                    call_node_usr.insert((t, um.node_id), (ustr.to_string(), um.is_static != 0));
                }
            }
        }
    }
    let mut usr_overrides: FxHashMap<String, FxHashSet<u32>> = FxHashMap::default();

    // High-precision qualified keys (`StructType::field`, `table.field`, `fn::var`, exact `table_name`, exact `lhs`)
    let mut ptr_key_to_fns: FxHashMap<String, FxHashSet<u32>> = FxHashMap::default();
    // Low-precision bare field fallback (`read`, `write`, `init`, `handler`) — only used when no qualified key matches
    let mut bare_field_to_fns: FxHashMap<String, FxHashSet<u32>> = FxHashMap::default();
    let mut all_table_bindings: BTreeMap<String, Vec<(usize, u32, InitBinding)>> = BTreeMap::new();
    let mut extern_fn_nodes: FxHashMap<String, u32> = FxHashMap::default();
    let mut get_or_alloc_extern_fn =
        |name: &str, alloc_node: &mut dyn FnMut(SyntheticNode) -> u32| -> u32 {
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
            if b.row_idx == -2 && b.is_func_ptr == 1 {
                let base_usr = s.symbol_str(b.table_sym);
                let ov_usr = s.symbol_str(b.val_sym);
                if !base_usr.is_empty() && !ov_usr.is_empty() {
                    let target_gid = sym_pool
                        .get(ov_usr)
                        .and_then(|uid| {
                            static_usr_fn_defs.get(&(t, uid)).copied()
                                .or_else(|| usr_fn_defs.get(&uid).copied())
                        })
                        .unwrap_or(base + b.node_id);
                    usr_overrides.entry(base_usr.to_string()).or_default().insert(target_gid);
                    points_to_edges.push((base + b.node_id, target_gid));
                    summary.fn_ptr_table_entries += 1;
                }
                continue;
            }
            let table_name = s.symbol_str(b.table_sym).to_string();
            let field_name = s.symbol_str(b.field_sym).to_string();
            let val_name = s.symbol_str(b.val_sym).to_string();

            if !table_name.is_empty() && !table_name.contains("::") {
                all_table_bindings
                    .entry(table_name.clone())
                    .or_default()
                    .push((t, base, b));
            }

            // Resolve function pointer bindings even if frontend marked `is_func_ptr == 0`
            // (e.g. forward-declared or cross-TU function referenced in an initializer list).
            let maybe_fn = !val_name.is_empty()
                && (b.is_func_ptr == 1 || (b.val_int == NO_INT_VAL && !field_name.starts_with("__")));
            if maybe_fn {
                let resolved = resolve_fn(t, &val_name, None).or_else(|| {
                    if b.is_func_ptr == 1 && table_name.contains("::") && (b.node_id as usize) < s.node_kind.len()
                        && s.node_kind[b.node_id as usize] == NodeKind::FunctionDecl as u8
                    {
                        Some(base + b.node_id)
                    } else if b.is_func_ptr == 1 && is_std_extern_fn(&val_name) {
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
                        ptr_key_to_fns
                            .entry(table_name.clone())
                            .or_default()
                            .insert(target_fn);
                        if table_name.contains("::") {
                            let parts: Vec<&str> = table_name.split("::").collect();
                            if parts.len() >= 2 {
                                let short_cm = format!("{}::{}", parts[parts.len() - 2], parts[parts.len() - 1]);
                                ptr_key_to_fns
                                    .entry(short_cm)
                                    .or_default()
                                    .insert(target_fn);
                            }
                        }
                    }
                    if !field_name.is_empty() && !field_name.starts_with("__") {
                        bare_field_to_fns
                            .entry(field_name.clone())
                            .or_default()
                            .insert(target_fn);
                        if !table_name.is_empty() && !table_name.contains("::") {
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
                    if is_std_extern_fn(rhs_fn) {
                        Some(get_or_alloc_extern_fn(rhs_fn, &mut alloc_node))
                    } else {
                        None
                    }
                });
                if let Some(target_fn) = resolved {
                    points_to_edges.push((base + g.access_node, target_fn));
                    if !lhs.is_empty() {
                        ptr_key_to_fns
                            .entry(lhs.clone())
                            .or_default()
                            .insert(target_fn);
                        for sep in ['.', ':'] {
                            if let Some(field_part) = lhs.rsplit(sep).next() {
                                if !field_part.is_empty() && field_part != lhs {
                                    bare_field_to_fns
                                        .entry(field_part.to_string())
                                        .or_default()
                                        .insert(target_fn);
                                }
                            }
                        }
                        if let Some(field_part) = lhs.rsplit("->").next() {
                            if !field_part.is_empty() && field_part != lhs {
                                bare_field_to_fns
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

    // Registration crosses a TU boundary only with a shared Clang identity.
    // Internal names stay TU-local even for two copies of the same header.
    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    enum Slot<'a> {
        External(&'a str),
        Internal(usize, &'a str),
        Legacy(usize, u32),
    }
    let mut setters: FxHashMap<(u32, usize), Vec<Slot>> = FxHashMap::default();
    let mut global_reads = FxHashMap::default();
    let mut registered: FxHashMap<Slot, FxHashSet<u32>> = FxHashMap::default();
    let mut first_slot = FxHashMap::default();
    let mut ambiguous_slots = FxHashSet::default();
    for (t, s) in shards.iter().enumerate() {
        if !s.global_accesses.iter().any(|g| g.is_global != 0) {
            continue;
        }
        let identities: FxHashMap<_, _> = s.symbol_usrs.iter().filter_map(|u| {
            if s.node_kind.get(u.node_id as usize) != Some(&NodeKind::Identifier.as_u8()) {
                return None;
            }
            let usr = s.symbol_str(u.usr_sym);
            if usr.is_empty() { return None }
            let slot = if u.is_static != 0 { Slot::Internal(t, usr) } else { Slot::External(usr) };
            Some((u.node_id, slot))
        }).collect();
        // Older extractors cannot join units. Avoid scanning an entire AST
        // for ordinary globals that have neither identity nor a local write.
        if identities.is_empty() && !s.global_accesses.iter().any(|g| g.is_global != 0 && g.is_write != 0) {
            continue;
        }
        let accesses: FxHashMap<_, _> = s.global_accesses.iter()
            .filter(|g| g.is_global != 0)
            .map(|g| (g.access_node, g))
            .collect();
        if accesses.is_empty() { continue }
        let mut writes = FxHashMap::default();
        let Ok(ast) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l)
        else { continue };
        for &(parent, child) in &s.edges[ast].1 {
            let Some(access) = accesses.get(&child) else { continue };
            let slot = identities.get(&child).copied().unwrap_or(Slot::Legacy(t, access.var_sym));
            if identities.contains_key(&child) {
                let name = s.symbol_str(access.var_sym);
                if *first_slot.entry(name).or_insert(slot) != slot {
                    ambiguous_slots.insert(name);
                }
            }
            if access.is_write != 0 {
                writes.insert((parent, access.var_sym), slot);
            } else if s.node_kind.get(parent as usize) == Some(&NodeKind::CallExpr.as_u8()) {
                global_reads.insert((t, parent, access.var_sym), slot);
            }
        }
        for g in &s.global_accesses {
            if g.rhs_fn_sym == u32::MAX { continue }
            if let Some(&slot) = writes.get(&(g.access_node, g.var_sym)) {
                if let Some(target) = resolve_fn(t, s.symbol_str(g.rhs_fn_sym), None) {
                    registered.entry(slot).or_default().insert(target);
                }
            }
        }
        for pc in &s.ptr_constraints {
            if pc.kind != 1 || pc.enclosing_fn == u32::MAX { continue }
            let Some(&slot) = writes.get(&(pc.node_id, pc.lhs_sym)) else { continue };
            let owner = node_bases[t] + pc.enclosing_fn;
            let Some(params) = fn_param_names.get(&owner) else { continue };
            let rhs = s.symbol_str(pc.rhs_sym);
            if let Some(idx) = params.iter().position(|p| !p.is_empty() && p == rhs) {
                setters.entry((owner, idx)).or_default().push(slot);
            }
        }
    }

    // Multi-round propagation: callback arguments (`foo(my_cb)` -> `callee::cb`),
    // struct-valued callback arguments (`foo(&h)` -> `callee::hooks.malloc_fn`),
    // and Copy / FieldStore (`D->writer = writer`, `global_hooks.allocate = hooks->malloc_fn`)
    let mut seen_pts_edges: FxHashSet<(u32, u32)> = points_to_edges.iter().copied().collect();
    let mut owner_to_fields: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    for _round in 0..6 {
        let mut changed = false;
        for (t, s) in shards.iter().enumerate() {
            let base = node_bases[t];
            let call_args_idx = &shard_call_args[t];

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
                let arity = call_args_idx.get(&cs.call_node).map(|v| v.len());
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
                if let Some(ca_list) = call_args_idx.get(&cs.call_node) {
                    for &(idx, asym_id, _) in ca_list {
                        let asym = s.symbol_str(asym_id);
                        if !asym.is_empty() {
                            args_iter.push((idx as usize, asym.to_string()));
                        }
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
                        if let Some(slots) = setters.get(&(callee_fn, idx)) {
                            for &slot in slots {
                                registered.entry(slot).or_default().extend(cands.iter().copied());
                            }
                        }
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

                    // Propagate struct-instance function-pointer fields across call arguments (`&h` -> `callee::hooks.field`)
                    let mut struct_owner_key: Option<String> = None;
                    if !caller_name.is_empty() {
                        let scoped_arg = format!("{}::{}", caller_name, arg_clean);
                        if owner_to_fields.contains_key(&scoped_arg) {
                            struct_owner_key = Some(scoped_arg);
                        }
                    }
                    if struct_owner_key.is_none() && owner_to_fields.contains_key(arg_clean) {
                        struct_owner_key = Some(arg_clean.to_string());
                    }
                    if let Some(src_owner) = struct_owner_key {
                        let flds: Vec<String> = owner_to_fields
                            .get(&src_owner)
                            .map(|s| s.iter().cloned().collect())
                            .unwrap_or_default();
                        let dst_owner = format!("{}::{}", callee_fn_name, pname);
                        for fld in flds {
                            let src_key = format!("{}.{}", src_owner, fld);
                            if let Some(fns) = ptr_key_to_fns.get(&src_key).cloned() {
                                let dst_key = format!("{}.{}", dst_owner, fld);
                                let entry = ptr_key_to_fns.entry(dst_key).or_default();
                                for tf in fns {
                                    if entry.insert(tf) {
                                        changed = true;
                                    }
                                    if seen_pts_edges.insert((base + cs.call_node, tf)) {
                                        points_to_edges.push((base + cs.call_node, tf));
                                    }
                                }
                                owner_to_fields.entry(dst_owner.clone()).or_default().insert(fld);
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
                let enc_name = if pc.enclosing_fn != u32::MAX {
                    base.checked_add(pc.enclosing_fn)
                        .and_then(|gid| fn_id_to_name.get(&gid))
                        .map(|n| n.as_str())
                        .unwrap_or("")
                } else {
                    ""
                };
                let mut rhs_fns: Vec<u32> = Vec::new();
                if let Some(tf) = resolve_fn(t, rhs, None) {
                    rhs_fns.push(tf);
                }
                let rhs_dot = rhs.replace("->", ".");
                if !enc_name.is_empty() {
                    let scoped_r = format!("{}::{}", enc_name, rhs);
                    if let Some(set) = ptr_key_to_fns.get(&scoped_r) {
                        rhs_fns.extend(set.iter().copied());
                    }
                    if rhs_dot != rhs {
                        let scoped_r_dot = format!("{}::{}", enc_name, rhs_dot);
                        if let Some(set) = ptr_key_to_fns.get(&scoped_r_dot) {
                            rhs_fns.extend(set.iter().copied());
                        }
                    }
                }
                if rhs_fns.is_empty() {
                    if let Some(set) = ptr_key_to_fns.get(rhs) {
                        rhs_fns.extend(set.iter().copied());
                    }
                    if rhs_dot != rhs {
                        if let Some(set) = ptr_key_to_fns.get(&rhs_dot) {
                            rhs_fns.extend(set.iter().copied());
                        }
                    }
                }
                if rhs_fns.is_empty() {
                    continue;
                }
                if pc.kind == 6 {
                    let fld = s.symbol_str(pc.field_sym);
                    if !fld.is_empty() {
                        let owner_key = if !enc_name.is_empty()
                            && !lhs.contains("::")
                            && !lhs.contains('.')
                            && !lhs.contains("->")
                        {
                            format!("{}::{}", enc_name, lhs)
                        } else {
                            lhs.to_string()
                        };
                        let scoped_qual_key = format!("{}.{}", owner_key, fld);
                        let entry = ptr_key_to_fns.entry(scoped_qual_key).or_default();
                        for &tf in &rhs_fns {
                            if entry.insert(tf) {
                                changed = true;
                            }
                        }
                        owner_to_fields.entry(owner_key).or_default().insert(fld.to_string());
                        if !enc_name.is_empty() && !lhs.contains("::") && !lhs.contains('.') && !lhs.contains("->") {
                            let qual_key = format!("{}.{}", lhs, fld);
                            let e_unscoped = ptr_key_to_fns.entry(qual_key).or_default();
                            for &tf in &rhs_fns {
                                if e_unscoped.insert(tf) {
                                    changed = true;
                                }
                            }
                        }
                        let b_entry = bare_field_to_fns.entry(fld.to_string()).or_default();
                        for &tf in &rhs_fns {
                            if b_entry.insert(tf) {
                                changed = true;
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
                        let e2 = bare_field_to_fns.entry(fld.to_string()).or_default();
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

    // Register callbacks from `register_cb_apis` (supports arbitrary arg indices via CallArgMeta)
    let mut msg_key_to_callbacks: FxHashMap<String, Vec<u32>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        let call_args_idx = &shard_call_args[t];
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            for rule in &cfg.register_cb_apis {
                if cname == rule.func_name {
                    let cb_sym_raw = get_call_arg_sym(s, call_args_idx, &cs, rule.cb_arg);
                    let cb_sym = strip_fn_ptr_expr(cb_sym_raw);
                    let key_sym =
                        normalize_msg_key(&get_call_arg_key(s, call_args_idx, &cs, rule.key_arg));
                    if let Some(target_fn) = resolve_fn(t, cb_sym, None) {
                        let call_gid = base + cs.call_node;
                        points_to_edges.push((call_gid, target_fn));
                        if !key_sym.is_empty() {
                            ptr_key_to_fns
                                .entry(key_sym.clone())
                                .or_default()
                                .insert(target_fn);
                            msg_key_to_callbacks
                                .entry(key_sym)
                                .or_default()
                                .push(target_fn);
                        }
                    }
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Pass 2.5: General Path-Sensitive Dispatch-Table Summaries
    // Collect 1D/2D function-pointer dispatch tables (`table[idx]` / `table[row][col]`)
    // and selector functions `S(p0, ..., pk, ...)` returning `table[...][pk + offset]`
    // so guarded indirect callsites can prune provably unreachable table entries.
    // Map table_name -> (target_dim: 0 for 1D, 1 for 2D; Vec<(col_or_row_idx, target_fn_gid)>)
    let mut dispatch_table_cols: FxHashMap<String, (u8, Vec<(i64, u32)>)> = FxHashMap::default();
    for (table_name, entries) in &all_table_bindings {
        let mut cols: Vec<(i64, u32)> = Vec::new();
        let mut is_2d = false;
        for &(t_idx, _base, b) in entries {
            if b.is_func_ptr == 0 && b.val_int != NO_INT_VAL {
                continue;
            }
            let idx = if b.col_idx >= 0 {
                is_2d = true;
                b.col_idx
            } else if b.row_idx >= 0 {
                b.row_idx
            } else {
                continue;
            };
            let vname = shards[t_idx].symbol_str(b.val_sym);
            if let Some(tf) = resolve_fn(t_idx, vname, None) {
                cols.push((idx, tf));
            }
        }
        if !cols.is_empty() {
            dispatch_table_cols.insert(table_name.clone(), (if is_2d { 1 } else { 0 }, cols));
        }
    }

    // Map selector function name -> Vec<(table_name, param_idx, index_offset)>
    let mut selector_summaries: FxHashMap<String, Vec<(String, usize, i64)>> = FxHashMap::default();
    if !dispatch_table_cols.is_empty() {
        use cpg_builder::{SsaOp, NO_INT_VAL};
        for (t, s) in shards.iter().enumerate() {
            let base = node_bases[t];
            let mut insts_by_fn: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
            for (idx, inst) in s.ssa_insts.iter().enumerate() {
                if inst.enclosing_fn != u32::MAX {
                    insts_by_fn.entry(inst.enclosing_fn).or_default().push(idx);
                }
            }
            for (fn_lid, idxs) in insts_by_fn {
                let Some(fn_name) = fn_id_to_name.get(&(base + fn_lid)) else { continue };
                let mut param_name_to_idx: FxHashMap<&str, usize> = FxHashMap::default();
                let mut val_const: FxHashMap<u32, i64> = FxHashMap::default();
                let mut val_param_off: FxHashMap<u32, (usize, i64)> = FxHashMap::default();
                let mut val_table: FxHashMap<u32, (String, u8)> = FxHashMap::default();
                let mut found: Vec<(String, usize, i64)> = Vec::new();
                for &ii in &idxs {
                    let inst = &s.ssa_insts[ii];
                    let op = inst.op;
                    if op == SsaOp::Param as u8 {
                        if inst.const_val >= 0 {
                            let pidx = inst.const_val as usize;
                            if inst.sym_id != u32::MAX {
                                param_name_to_idx.insert(s.symbol_str(inst.sym_id), pidx);
                            }
                            if inst.dst_val != u32::MAX {
                                val_param_off.insert(inst.dst_val, (pidx, 0));
                            }
                        }
                    } else if op == SsaOp::ConstInt as u8 {
                        if inst.dst_val != u32::MAX && inst.const_val != NO_INT_VAL {
                            val_const.insert(inst.dst_val, inst.const_val);
                        }
                    } else if op == SsaOp::Load as u8 {
                        if inst.dst_val != u32::MAX && inst.sym_id != u32::MAX {
                            let sym = s.symbol_str(inst.sym_id);
                            if let Some(&pidx) = param_name_to_idx.get(sym) {
                                val_param_off.insert(inst.dst_val, (pidx, 0));
                            } else if inst.const_val != NO_INT_VAL {
                                val_const.insert(inst.dst_val, inst.const_val);
                            }
                        }
                    } else if op == SsaOp::Copy as u8 {
                        if inst.dst_val != u32::MAX && inst.src1_val != u32::MAX {
                            if let Some(&po) = val_param_off.get(&inst.src1_val) {
                                val_param_off.insert(inst.dst_val, po);
                            }
                            if let Some(&c) = val_const.get(&inst.src1_val) {
                                val_const.insert(inst.dst_val, c);
                            }
                            if let Some(tn) = val_table.get(&inst.src1_val).cloned() {
                                val_table.insert(inst.dst_val, tn);
                            }
                        }
                    } else if op == SsaOp::Add as u8 {
                        if inst.dst_val != u32::MAX {
                            if let (Some(&(pidx, off)), Some(&c)) = (val_param_off.get(&inst.src1_val), val_const.get(&inst.src2_val)) {
                                val_param_off.insert(inst.dst_val, (pidx, off.saturating_add(c)));
                            } else if let (Some(&c), Some(&(pidx, off))) = (val_const.get(&inst.src1_val), val_param_off.get(&inst.src2_val)) {
                                val_param_off.insert(inst.dst_val, (pidx, off.saturating_add(c)));
                            }
                        }
                    } else if op == SsaOp::Sub as u8 {
                        if inst.dst_val != u32::MAX {
                            if let (Some(&(pidx, off)), Some(&c)) = (val_param_off.get(&inst.src1_val), val_const.get(&inst.src2_val)) {
                                val_param_off.insert(inst.dst_val, (pidx, off.saturating_sub(c)));
                            }
                        }
                    } else if op == SsaOp::AddrOf as u8 {
                        if inst.dst_val != u32::MAX {
                            if inst.sym_id != u32::MAX {
                                let sym = s.symbol_str(inst.sym_id);
                                if dispatch_table_cols.contains_key(sym) {
                                    val_table.insert(inst.dst_val, (sym.to_string(), 0));
                                }
                            } else if let Some(td) = val_table.get(&inst.src1_val).cloned() {
                                val_table.insert(inst.dst_val, td);
                            }
                        }
                    } else if op == SsaOp::Deref as u8 {
                        if let Some((tn, dim)) = val_table.get(&inst.src1_val).cloned() {
                            if inst.dst_val != u32::MAX {
                                val_table.insert(inst.dst_val, (tn.clone(), dim.saturating_add(1)));
                            }
                            let target_dim = dispatch_table_cols.get(&tn).map(|(td, _)| *td).unwrap_or(0);
                            if dim == target_dim {
                                if let Some(&(pidx, off)) = val_param_off.get(&inst.src2_val) {
                                    let entry = (tn, pidx, off);
                                    if !found.contains(&entry) {
                                        found.push(entry);
                                    }
                                }
                            }
                        }
                    }
                }
                if !found.is_empty() {
                    selector_summaries.insert(fn_name.clone(), found);
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Pass 2.6: Sentinel / Trap-Only Function-Pointer Tag Detection
    // Functions whose body is purely a noreturn trap/abort stub (0 returns, only noreturn/abort calls,
    // no normal calls or stores) AND whose address is compared via `==` / `!=` as a sentinel tag
    // (e.g., `w->work == uv__cancelled`) are sentinel markers rather than callable callbacks.
    // Exclude them from indirect call targets when non-sentinel valid targets exist.
    let mut sentinel_fns: FxHashSet<u32> = FxHashSet::default();
    {
        use cpg_builder::{SsaFlags, SsaOp};
        let is_trap_callee = |name: &str| -> bool {
            let short = name.rsplit("::").next().unwrap_or(name);
            matches!(
                short,
                "abort"
                    | "__builtin_trap"
                    | "exit"
                    | "_exit"
                    | "_Exit"
                    | "quick_exit"
                    | "thrd_exit"
                    | "uv_fatal_error"
                    | "__assert_fail"
                    | "__assert_rtn"
                    | "_wassert"
            ) || short.ends_with("_abort")
                || short.ends_with("_fatal")
                || short.ends_with("_panic")
                || short.ends_with("_die")
        };

        let mut trap_only_fns: FxHashSet<u32> = FxHashSet::default();
        let mut sentinel_compared_fns: FxHashSet<u32> = FxHashSet::default();

        for (t, s) in shards.iter().enumerate() {
            let base = node_bases[t];
            // (has_return, has_trap_call, has_normal_work)
            let mut fn_flags: FxHashMap<u32, (bool, bool, bool)> = FxHashMap::default();
            for &nid in fn_returns.keys() {
                if nid >= base && nid < base + (s.node_kind.len() as u32) {
                    if let Some(rets) = fn_returns.get(&nid) {
                        if !rets.is_empty() {
                            fn_flags.entry(nid).or_default().0 = true;
                        }
                    }
                }
            }
            for &cs in &s.call_sites {
                if cs.enclosing_fn == u32::MAX {
                    continue;
                }
                let fgid = base + cs.enclosing_fn;
                let entry = fn_flags.entry(fgid).or_default();
                if cs.is_indirect != 0 {
                    entry.2 = true;
                } else {
                    let cname = s.symbol_str(cs.callee_sym);
                    if is_trap_callee(cname) {
                        entry.1 = true;
                    } else {
                        entry.2 = true;
                    }
                }
            }

            let mut val_to_fn_addr: FxHashMap<(u32, u32), u32> = FxHashMap::default();
            for inst in &s.ssa_insts {
                let op = inst.op;
                if inst.enclosing_fn != u32::MAX {
                    let fgid = base + inst.enclosing_fn;
                    let entry = fn_flags.entry(fgid).or_default();
                    if op == SsaOp::Return as u8 {
                        entry.0 = true;
                    } else if op == SsaOp::FieldStore as u8 {
                        entry.2 = true;
                    } else if op == SsaOp::Call as u8 {
                        let cname = if inst.sym_id != u32::MAX {
                            s.symbol_str(inst.sym_id)
                        } else {
                            ""
                        };
                        if (inst.flags & SsaFlags::IS_NORETURN) != 0 || is_trap_callee(cname) {
                            entry.1 = true;
                        } else {
                            entry.2 = true;
                        }
                    }
                }

                if op == SsaOp::AddrOf as u8 && inst.dst_val != u32::MAX && inst.sym_id != u32::MAX {
                    let sym = strip_fn_ptr_expr(s.symbol_str(inst.sym_id));
                    if let Some(tf) = resolve_fn(t, sym, None) {
                        val_to_fn_addr.insert((inst.enclosing_fn, inst.dst_val), tf);
                    }
                } else if op == SsaOp::Copy as u8 && inst.dst_val != u32::MAX {
                    if let Some(&tf) = val_to_fn_addr.get(&(inst.enclosing_fn, inst.src1_val)) {
                        val_to_fn_addr.insert((inst.enclosing_fn, inst.dst_val), tf);
                    }
                } else if op == SsaOp::CmpEq as u8 || op == SsaOp::CmpNe as u8 {
                    if let Some(&tf) = val_to_fn_addr.get(&(inst.enclosing_fn, inst.src1_val)) {
                        sentinel_compared_fns.insert(tf);
                    }
                    if let Some(&tf) = val_to_fn_addr.get(&(inst.enclosing_fn, inst.src2_val)) {
                        sentinel_compared_fns.insert(tf);
                    }
                }
            }

            for (fgid, (has_ret, has_trap, has_normal)) in fn_flags {
                if !has_ret && has_trap && !has_normal {
                    trap_only_fns.insert(fgid);
                }
            }

            for pc in &s.path_conds {
                if pc.op == 4 || pc.op == 5 {
                    for sym_id in [pc.lhs_sym, pc.rhs_sym] {
                        if sym_id != u32::MAX {
                            let sym = strip_fn_ptr_expr(s.symbol_str(sym_id));
                            if !sym.is_empty() {
                                if let Some(tf) = resolve_fn(t, sym, None) {
                                    sentinel_compared_fns.insert(tf);
                                }
                            }
                        }
                    }
                }
            }
        }

        for fgid in trap_only_fns {
            if sentinel_compared_fns.contains(&fgid) {
                sentinel_fns.insert(fgid);
            }
        }
    }

    let flow_fp_targets = crate::fp_flow::compute_flow_sensitive_fp_targets(
        shards,
        &node_bases,
        &fn_param_names,
        &fn_id_to_name,
        andersen,
        &resolve_fn,
    );

    // Pass 3: Parallel Cross-TU Direct Call Linking + Precision Indirect Call Resolution + Interproc DF
    // -------------------------------------------------------------------------
    struct Pass3Part {
        calls: Vec<(u32, u32)>,
        indirects: Vec<(u32, u32)>,
        dfs: Vec<(u32, u32)>,
        fn_to_callee_fns: Vec<(u32, u32)>,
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
                fn_to_callee_fns: Vec::new(),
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
            let mut ast_children: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
            if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l) {
                for &(u, v) in &s.edges[pos].1 {
                    ast_children.entry(u).or_default().push(v);
                }
            }

            for &cs in &s.call_sites {
                let call_gid = base + cs.call_node;
                let callee_name = s.symbol_str(cs.callee_sym);
                if callee_name.is_empty() && !member_refs.contains_key(&(t, cs.call_node)) {
                    continue;
                }
                let arity = call_args_map.get(&cs.call_node).map(|v| v.len());

                if cs.is_indirect == 0 {
                    let arg_types_opt: Option<Vec<String>> =
                        call_args_map.get(&cs.call_node).map(|args| {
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
                    let intra_target_opt = intra_call_target.get(&cs.call_node).copied();
                    let intra_target_is_def = intra_target_opt.is_some_and(|igid| {
                        let ilid = (igid - base) as usize;
                        ilid < s.node_flags.len()
                            && (s.node_flags[ilid] & NodeFlags::IS_DEFINITION) != 0
                    });
                    let call_usr_opt = call_node_usr.get(&(t, cs.call_node));
                    let usr_target = call_usr_opt.and_then(|(custr, is_internal_call)| {
                        sym_pool.get(custr.as_str()).and_then(|cuid| {
                            if *is_internal_call {
                                static_usr_fn_defs.get(&(t, cuid)).copied()
                            } else {
                                static_usr_fn_defs
                                    .get(&(t, cuid))
                                    .copied()
                                    .or_else(|| usr_fn_defs.get(&cuid).copied())
                            }
                        })
                    });
                    let usr_is_hint = hint_usr_calls.contains(&(t, cs.call_node));
                    let resolved_target = if intra_target_is_def {
                        // Locally resolved to an in-TU definition: never add candidates from other TUs.
                        intra_target_opt
                    } else if let Some(tf) = usr_target {
                        if intra_target_opt != Some(tf) {
                            part.calls.push((call_gid, tf));
                        }
                        Some(tf)
                    } else if call_usr_opt.is_some() && !usr_is_hint {
                        intra_target_opt
                    } else if let Some(intra_t) = intra_target_opt.filter(|_| callee_name.contains("::")) {
                        Some(intra_t)
                    } else {
                        let cand =
                            resolve_fn_typed(t, callee_name, arity, arg_types_opt.as_deref());
                        if let Some(tf) = cand {
                            let is_overloaded = callee_name.contains("::")
                                && sym_pool
                                    .get(callee_name)
                                    .and_then(|cid| fn_def_counts.get(&cid))
                                    .is_some_and(|&c| c > 1);
                            if is_overloaded && tf == base + cs.enclosing_fn {
                                None
                            } else {
                                if intra_target_opt != Some(tf) {
                                    part.calls.push((call_gid, tf));
                                }
                                Some(tf)
                            }
                        } else {
                            intra_target_opt
                        }
                    };
                    // Base/member destruction is statically bound. Only virtual delete
                    // goes through indirect dispatch below.
                    if let Some(ov_set) = ptr_key_to_fns.get(callee_name).filter(|_| {
                        !callee_name.contains("::~") && cs.dispatch_kind() != "qualified_direct"
                    }) {
                        for &ov_fn in ov_set {
                            part.indirects.push((call_gid, ov_fn));
                            if cs.enclosing_fn != u32::MAX {
                                part.fn_to_callee_fns.push((base + cs.enclosing_fn, ov_fn));
                            }
                        }
                    }
                    if let Some(target_fn) = resolved_target {
                        if cs.enclosing_fn != u32::MAX {
                            part.fn_to_callee_fns.push((base + cs.enclosing_fn, target_fn));
                        }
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
                    // Precision-first indirect call resolution:
                    // Stage 0: Exact Clang virtual method USR dispatch (eliminates C++ overload collisions).
                    let mut targets: FxHashSet<u32> = FxHashSet::default();
                    if cs.callee_origin() == "pseudo_destructor" {
                        continue;
                    }
                    let key = (t, cs.call_node);
                    let exact = call_node_usr.get(&key);
                    let bound = member_refs.get(&key);
                    if exact.is_some() || bound.is_some() {
                        let methods = exact.into_iter()
                            .map(|(usr, local)| (usr.as_str(), *local, cs.is_indirect == 2))
                            .chain(bound.into_iter().flatten().copied());
                        for (usr, local, pure) in methods {
                            if cs.is_indirect != 3 {
                                if let Some(overrides) = usr_overrides.get(usr) {
                                    targets.extend(overrides.iter().copied());
                                }
                            }
                            if pure { continue; }
                            if let Some(id) = sym_pool.get(usr) {
                                let def = static_usr_fn_defs.get(&(t, id))
                                    .or_else(|| if local { None } else { usr_fn_defs.get(&id) });
                                if let Some(&target) = def {
                                    targets.insert(target);
                                }
                            }
                        }
                        for &target_fn in &targets {
                            part.indirects.push((call_gid, target_fn));
                            if cs.enclosing_fn != u32::MAX {
                                part.fn_to_callee_fns.push((base + cs.enclosing_fn, target_fn));
                            }
                            if let Some(params) = fn_params.get(&target_fn) {
                                if let Some(actual_args) = call_args_map.get(&cs.call_node) {
                                    for &(idx, arg_gid) in actual_args {
                                        if let Some(&param_gid) = params.get(idx as usize) {
                                            part.dfs.push((arg_gid, param_gid));
                                        }
                                    }
                                }
                            }
                            if let Some(rets) = fn_returns.get(&target_fn) {
                                for &r in rets {
                                    part.dfs.push((r, call_gid));
                                }
                            }
                        }
                        continue;
                    }
                    // Stage 0.5: Flow-sensitive callback / function-pointer state tracking
                    if let Some(fset) = flow_fp_targets.get(&(t, cs.call_node)) {
                        for &target_fn in fset {
                            part.indirects.push((call_gid, target_fn));
                            if cs.enclosing_fn != u32::MAX {
                                part.fn_to_callee_fns.push((base + cs.enclosing_fn, target_fn));
                            }
                            if let Some(params) = fn_params.get(&target_fn) {
                                if let Some(actual_args) = call_args_map.get(&cs.call_node) {
                                    for &(idx, arg_gid) in actual_args {
                                        if let Some(&param_gid) = params.get(idx as usize) {
                                            part.dfs.push((arg_gid, param_gid));
                                        }
                                    }
                                }
                            }
                            if let Some(rets) = fn_returns.get(&target_fn) {
                                for &r in rets {
                                    part.dfs.push((r, call_gid));
                                }
                            }
                        }
                        continue;
                    }
                    // Stage 1: Qualified keys (fn::var, StructType::field, table.field, exact callee, Andersen qualified pts)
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
                    let storage = global_reads.get(&(t, cs.call_node, cs.callee_sym));
                    // A bare points-to set can pool two different file-local
                    // objects. In that case use only identity-bound registrations.
                    let collision = storage.is_some() && ambiguous_slots.contains(callee_name);
                    if targets.is_empty() && !collision {
                        for cand in [callee_name, clean_callee] {
                            if let Some(set) = ptr_key_to_fns.get(cand) {
                                targets.extend(set.iter().copied());
                            }
                            // Normalize `a->b` to `a.b` for FieldStore table lookup
                            if let Some((lhs, fld)) = cand.rsplit_once("->") {
                                let dot_key = format!("{}.{}", strip_fn_ptr_expr(lhs), fld.trim());
                                if let Some(set) = ptr_key_to_fns.get(&dot_key) {
                                    targets.extend(set.iter().copied());
                                }
                            }
                        }
                    }
                    // Qualified Andersen points-to (do not mix bare field names if qualified keys already matched)
                    for key in [callee_name, clean_callee] {
                        if collision { break }
                        if let Some(pts_set) = andersen.pts.get(key) {
                            for target_name in pts_set {
                                if let Some(target_fn) = resolve_fn(t, target_name, arity) {
                                    targets.insert(target_fn);
                                }
                            }
                        }
                    }

                    if let Some(bindings) = storage.and_then(|key| registered.get(key)) {
                        targets.extend(bindings.iter().copied());
                    }

                    // Stage 2: Bare field-name fallback ONLY if no qualified target was resolved
                    if targets.is_empty() {
                        for cand in [callee_name, clean_callee] {
                            for field_only in [
                                cand.rsplit('.').next().filter(|f| *f != cand),
                                cand.rsplit("->").next().filter(|f| *f != cand),
                                cand.rsplit("::").next().filter(|f| *f != cand),
                            ]
                            .into_iter()
                            .flatten()
                            {
                                if let Some(set) = bare_field_to_fns.get(field_only) {
                                    targets.extend(set.iter().copied());
                                }
                                if let Some(pts_set) = andersen.pts.get(field_only) {
                                    for target_name in pts_set {
                                        if let Some(target_fn) = resolve_fn(t, target_name, arity) {
                                            targets.insert(target_fn);
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // Field-name inference may cross unrelated records. Do not
                    // keep incompatible C prototypes just because arity matches.
                    if cs.dispatch_kind() == "member" {
                        targets.retain(|id| !prototype_kinds.get(id).is_some_and(|p| cs.conflicts_with(p)));
                    }

                    // Stage 3: Arity filter to prune signature-incompatible false positives
                    if let Some(ar) = arity {
                        if targets.len() > 1 {
                            let arity_matched: FxHashSet<u32> = targets
                                .iter()
                                .copied()
                                .filter(|gid| {
                                    fn_params
                                        .get(gid)
                                        .map(|ps| ps.len() == ar)
                                        .unwrap_or(true)
                                })
                                .collect();
                            if !arity_matched.is_empty() {
                                targets = arity_matched;
                            }
                        }
                    }

                    // Stage 4: Path-Sensitive Dispatch-Table Range Pruning
                    if targets.len() > 1 && cs.enclosing_fn != u32::MAX && !selector_summaries.is_empty() {
                        let mut sel_callee_name: Option<String> = None;
                        for pc in &s.ptr_constraints {
                            if pc.enclosing_fn == cs.enclosing_fn {
                                let lhs = strip_fn_ptr_expr(s.symbol_str(pc.lhs_sym));
                                if lhs == clean_callee || lhs.ends_with(&format!("::{}", clean_callee)) {
                                    let rhs = s.symbol_str(pc.rhs_sym);
                                    let rhs_fn = rhs.strip_suffix("::__ret").unwrap_or(rhs);
                                    if selector_summaries.contains_key(rhs_fn) {
                                        sel_callee_name = Some(rhs_fn.to_string());
                                        break;
                                    }
                                }
                            }
                        }
                        if sel_callee_name.is_none() {
                            use cpg_builder::SsaOp;
                            let mut call_val_to_fn: FxHashMap<u32, String> = FxHashMap::default();
                            for inst in &s.ssa_insts {
                                if inst.enclosing_fn != cs.enclosing_fn {
                                    continue;
                                }
                                if inst.op == SsaOp::Call as u8 && inst.dst_val != u32::MAX && inst.sym_id != u32::MAX {
                                    let cn = s.symbol_str(inst.sym_id);
                                    if selector_summaries.contains_key(cn) {
                                        call_val_to_fn.insert(inst.dst_val, cn.to_string());
                                    }
                                } else if inst.op == SsaOp::Copy as u8 && inst.dst_val != u32::MAX {
                                    if let Some(cn) = call_val_to_fn.get(&inst.src1_val).cloned() {
                                        call_val_to_fn.insert(inst.dst_val, cn);
                                    }
                                } else if inst.op == SsaOp::Store as u8 && inst.sym_id != u32::MAX {
                                    let vn = s.symbol_str(inst.sym_id);
                                    if vn == clean_callee {
                                        if let Some(cn) = call_val_to_fn.get(&inst.src2_val) {
                                            sel_callee_name = Some(cn.clone());
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(sel_fn) = sel_callee_name {
                            if let Some(sel_tables) = selector_summaries.get(&sel_fn) {
                                let call_start = s.node_span[cs.call_node as usize].start_byte;
                                let mut best_sel_call: Option<u32> = None;
                                let mut best_sel_pos: u32 = 0;
                                for &sc in &s.call_sites {
                                    if sc.enclosing_fn == cs.enclosing_fn
                                        && sc.is_indirect == 0
                                        && s.symbol_str(sc.callee_sym) == sel_fn
                                    {
                                        let sp = s.node_span[sc.call_node as usize].start_byte;
                                        if sp <= call_start && sp >= best_sel_pos {
                                            best_sel_pos = sp;
                                            best_sel_call = Some(sc.call_node);
                                        }
                                    }
                                }
                                if let Some(sel_call_nid) = best_sel_call {
                                    let mut arg_exprs: FxHashMap<usize, String> = FxHashMap::default();
                                    for ca in &s.call_args {
                                        if ca.call_node == sel_call_nid {
                                            let asym = s.symbol_str(ca.arg_sym).trim();
                                            if !asym.is_empty() {
                                                arg_exprs.insert(ca.arg_index as usize, asym.to_string());
                                            }
                                        }
                                    }
                                    let mut param_bounds: FxHashMap<usize, (i64, i64)> = FxHashMap::default();
                                    for &(_, pidx, _) in sel_tables {
                                        let Some(arg_sym) = arg_exprs.get(&pidx) else { continue };
                                        let mut lo = i64::MIN / 2;
                                        let mut hi = i64::MAX / 2;
                                        for pcond in &s.path_conds {
                                            if pcond.enclosing_fn != cs.enclosing_fn
                                                || pcond.const_val == cpg_builder::NO_INT_VAL
                                            {
                                                continue;
                                            }
                                            if s.symbol_str(pcond.lhs_sym).trim() != arg_sym.as_str() {
                                                continue;
                                            }
                                            if pcond.target_node != u32::MAX && (pcond.target_node as usize) < s.node_span.len() {
                                                let tsp = s.node_span[pcond.target_node as usize];
                                                let in_branch = pcond.target_node != pcond.branch_node
                                                    && call_start >= tsp.start_byte
                                                    && call_start < tsp.start_byte.saturating_add(tsp.len);
                                                let post_early_exit = pcond.target_node == pcond.branch_node
                                                    && call_start >= tsp.start_byte.saturating_add(tsp.len);
                                                if in_branch || post_early_exit {
                                                    match pcond.op {
                                                        0 => hi = hi.min(pcond.const_val.saturating_sub(1)),
                                                        1 => hi = hi.min(pcond.const_val),
                                                        2 => lo = lo.max(pcond.const_val.saturating_add(1)),
                                                        3 => lo = lo.max(pcond.const_val),
                                                        4 => {
                                                            lo = lo.max(pcond.const_val);
                                                            hi = hi.min(pcond.const_val);
                                                        }
                                                        _ => {}
                                                    }
                                                }
                                            }
                                        }
                                        if lo > i64::MIN / 2 || hi < i64::MAX / 2 {
                                            param_bounds.insert(pidx, (lo, hi));
                                        }
                                    }
                                    if !param_bounds.is_empty() {
                                        let mut feasible_fns: FxHashSet<u32> = FxHashSet::default();
                                        for (tname, pidx, off) in sel_tables {
                                            let Some((_, cols)) = dispatch_table_cols.get(tname) else { continue };
                                            let (lo, hi) = param_bounds.get(pidx).copied().unwrap_or((i64::MIN / 2, i64::MAX / 2));
                                            let col_lo = lo.saturating_add(*off);
                                            let col_hi = hi.saturating_add(*off);
                                            for &(cidx, tf) in cols {
                                                if cidx >= col_lo && cidx <= col_hi {
                                                    feasible_fns.insert(tf);
                                                }
                                            }
                                        }
                                        if !feasible_fns.is_empty() {
                                            let pruned: FxHashSet<u32> = targets
                                                .iter()
                                                .copied()
                                                .filter(|gid| feasible_fns.contains(gid))
                                                .collect();
                                            if !pruned.is_empty() {
                                                targets = pruned;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // Stage 4B: Direct table-indexed dispatch pruning (`table[idx].field(...)` or `table[idx](...)`)
                    if targets.len() > 1 && cs.enclosing_fn != u32::MAX && !all_table_bindings.is_empty() {
                        let mut table_expr: Option<String> = None;
                        let mut queue = std::collections::VecDeque::new();
                        queue.push_back((cs.call_node, 0u8));
                        while let Some((cur, depth)) = queue.pop_front() {
                            if depth > 0 && (cur as usize) < s.node_sym.len() {
                                let sym_s = s.symbol_str(s.node_sym[cur as usize].0);
                                if sym_s.contains('[') && sym_s.contains(']') {
                                    table_expr = Some(sym_s.to_string());
                                    break;
                                }
                            }
                            if depth < 4 {
                                if let Some(ch) = ast_children.get(&cur) {
                                    for &nxt in ch {
                                        queue.push_back((nxt, depth + 1));
                                    }
                                }
                            }
                        }
                        if let Some(texpr) = table_expr {
                            if let (Some(lb), Some(rb)) = (texpr.find('['), texpr.rfind(']')) {
                                if lb < rb {
                                    let tname = texpr[..lb].trim();
                                    let idx_expr = texpr[lb + 1..rb].trim().replace("->", ".");
                                    let rest = texpr[rb + 1..].trim();
                                    let field_opt = rest
                                        .strip_prefix('.')
                                        .or_else(|| rest.strip_prefix("->"))
                                        .map(|f| f.trim());
                                    if let Some(bindings) = all_table_bindings.get(tname) {
                                        let call_start = s.node_span[cs.call_node as usize].start_byte;
                                        let mut lo = i64::MIN / 2;
                                        let mut hi = i64::MAX / 2;
                                        let mut excluded: FxHashSet<i64> = FxHashSet::default();
                                        for pcond in &s.path_conds {
                                            if pcond.enclosing_fn != cs.enclosing_fn
                                                || pcond.const_val == cpg_builder::NO_INT_VAL
                                            {
                                                continue;
                                            }
                                            let lhs_norm = s.symbol_str(pcond.lhs_sym).trim().replace("->", ".");
                                            if lhs_norm != idx_expr {
                                                continue;
                                            }
                                            if pcond.target_node != u32::MAX
                                                && (pcond.target_node as usize) < s.node_span.len()
                                            {
                                                let tsp = s.node_span[pcond.target_node as usize];
                                                let in_branch = pcond.target_node != pcond.branch_node
                                                    && call_start >= tsp.start_byte
                                                    && call_start < tsp.start_byte.saturating_add(tsp.len);
                                                let post_early_exit = pcond.target_node == pcond.branch_node
                                                    && call_start >= tsp.start_byte.saturating_add(tsp.len);
                                                if in_branch || post_early_exit {
                                                    match pcond.op {
                                                        0 => hi = hi.min(pcond.const_val.saturating_sub(1)),
                                                        1 => hi = hi.min(pcond.const_val),
                                                        2 => lo = lo.max(pcond.const_val.saturating_add(1)),
                                                        3 => lo = lo.max(pcond.const_val),
                                                        4 => {
                                                            lo = lo.max(pcond.const_val);
                                                            hi = hi.min(pcond.const_val);
                                                        }
                                                        5 => {
                                                            excluded.insert(pcond.const_val);
                                                        }
                                                        _ => {}
                                                    }
                                                }
                                            }
                                        }
                                        if lo > i64::MIN / 2 || hi < i64::MAX / 2 || !excluded.is_empty() {
                                            let mut feasible_fns: FxHashSet<u32> = FxHashSet::default();
                                            for &(bt, _, b) in bindings {
                                                if b.row_idx < 0 {
                                                    continue;
                                                }
                                                let r = b.row_idx as i64;
                                                if r < lo || r > hi || excluded.contains(&r) {
                                                    continue;
                                                }
                                                let bs = &shards[bt];
                                                if let Some(want_f) = field_opt {
                                                    let bf = bs.symbol_str(b.field_sym).trim();
                                                    if !bf.is_empty() && bf != want_f {
                                                        continue;
                                                    }
                                                }
                                                let val_name = bs.symbol_str(b.val_sym);
                                                if !val_name.is_empty() {
                                                    if let Some(fgid) = resolve_fn(bt, val_name, None) {
                                                        feasible_fns.insert(fgid);
                                                    }
                                                }
                                            }
                                            if !feasible_fns.is_empty() {
                                                let pruned: FxHashSet<u32> = targets
                                                    .iter()
                                                    .copied()
                                                    .filter(|gid| feasible_fns.contains(gid))
                                                    .collect();
                                                if !pruned.is_empty() {
                                                    targets = pruned;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // Stage 5: Exclude trap-only sentinel functions compared by pointer equality
                    if targets.len() > 1 && !sentinel_fns.is_empty() {
                        let non_sentinel: FxHashSet<u32> = targets
                            .iter()
                            .copied()
                            .filter(|gid| !sentinel_fns.contains(gid))
                            .collect();
                        if !non_sentinel.is_empty() {
                            targets = non_sentinel;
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

    let mut fn_callees: FxHashMap<u32, FxHashSet<u32>> = FxHashMap::default();
    for p in p3_parts {
        summary.cross_tu_direct_calls += p.calls.len();
        summary.indirect_calls_resolved += p.indirects.len();
        summary.interproc_df_edges += p.dfs.len();
        call_edges.extend(p.calls);
        indirect_edges.extend(p.indirects);
        df_edges.extend(p.dfs);
        for (caller_fn, callee_fn) in p.fn_to_callee_fns {
            fn_callees.entry(caller_fn).or_default().insert(callee_fn);
        }
    }

    // Pre-index symbols written/passed inside each function (for STM action-internal state transitions)
    let mut fn_rhs_syms: FxHashMap<u32, FxHashSet<String>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &pc in &s.ptr_constraints {
            if (pc.kind == 1 || pc.kind == 6) && pc.enclosing_fn != u32::MAX {
                let rhs = strip_fn_ptr_expr(s.symbol_str(pc.rhs_sym));
                if !rhs.is_empty() {
                    fn_rhs_syms
                        .entry(base + pc.enclosing_fn)
                        .or_default()
                        .insert(rhs.to_string());
                }
            }
        }
        let call_args_idx = &shard_call_args[t];
        for &cs in &s.call_sites {
            if cs.enclosing_fn == u32::MAX {
                continue;
            }
            let cname = s.symbol_str(cs.callee_sym).to_ascii_lowercase();
            if cname.contains("state") || cname.contains("fsm") || cname.contains("stm") {
                for idx in 0..3usize {
                    let asym = strip_fn_ptr_expr(get_call_arg_sym(s, call_args_idx, &cs, idx));
                    if !asym.is_empty() {
                        fn_rhs_syms
                            .entry(base + cs.enclosing_fn)
                            .or_default()
                            .insert(asym.to_string());
                    }
                }
            }
        }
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

        // Structure-based 1D STM auto-detection: >=2 distinct rows with state-like + (next-state or event) fields
        let mut distinct_rows: FxHashSet<i64> = FxHashSet::default();
        let mut has_state_fld = false;
        let mut has_next_or_ev_fld = false;
        let mut has_fn_ptr_fld = false;
        for &(t, _, b) in bindings {
            if b.row_idx >= 0 {
                distinct_rows.insert(b.row_idx);
            }
            let f = shards[t].symbol_str(b.field_sym).to_ascii_lowercase();
            if matches!(
                f.as_str(),
                "cur_state" | "state" | "from" | "from_state" | "src_state" | "current_state"
            ) {
                has_state_fld = true;
            }
            if matches!(
                f.as_str(),
                "next" | "next_state" | "to" | "to_state" | "dst_state" | "event" | "ev" | "evt" | "signal" | "trigger"
            ) {
                has_next_or_ev_fld = true;
            }
            if b.is_func_ptr == 1 {
                has_fn_ptr_fld = true;
            }
        }
        let has_1d_stm_shape =
            distinct_rows.len() >= 2 && has_state_fld && has_next_or_ev_fld && has_fn_ptr_fld;

        if matched_rule.is_none() && !has_2d_fn_ptrs && !has_1d_stm_shape {
            continue;
        }

        // Extract designated row/col symbol hints (`__row_sym`, `__col_sym`) emitted for 2D designated initializers
        let mut row_syms: FxHashMap<i64, String> = FxHashMap::default();
        let mut col_syms: FxHashMap<i64, String> = FxHashMap::default();
        let mut cells: BTreeMap<(i64, i64), Vec<(usize, u32, InitBinding)>> = BTreeMap::new();
        for &(t, base, b) in bindings {
            let fname = shards[t].symbol_str(b.field_sym);
            let vname = shards[t].symbol_str(b.val_sym);
            if fname == "__row_sym" && b.row_idx >= 0 && !vname.is_empty() {
                row_syms.insert(b.row_idx, vname.to_string());
                continue;
            }
            if fname == "__col_sym" && b.col_idx >= 0 && !vname.is_empty() {
                col_syms.insert(b.col_idx, vname.to_string());
                continue;
            }
            if b.row_idx >= 0 {
                cells
                    .entry((b.row_idx, b.col_idx))
                    .or_default()
                    .push((t, base, b));
            }
        }

        // First pass over cells to parse fields and collect known states
        struct ParsedCell {
            cur_state: String,
            event_name: String,
            next_state: String,
            action_fn: Option<String>,
            guard_fn: Option<String>,
        }

        let mut parsed_cells: Vec<ParsedCell> = Vec::new();
        let mut known_states: FxHashSet<String> = FxHashSet::default();

        for ((row, col), cell_bindings) in cells {
            let mut cur_state = if col >= 0 {
                row_syms
                    .get(&row)
                    .cloned()
                    .unwrap_or_else(|| format!("{}::S{}", table_name, row))
            } else {
                row_syms.get(&row).cloned().unwrap_or_default()
            };
            let mut event_name = if col >= 0 {
                col_syms
                    .get(&col)
                    .cloned()
                    .unwrap_or_else(|| format!("{}::E{}", table_name, col))
            } else {
                String::new()
            };
            let mut next_state = String::new();
            let mut action_fn: Option<String> = None;
            let mut guard_fn: Option<String> = None;

            for &(t, _, b) in &cell_bindings {
                let s = &shards[t];
                let fname = s.symbol_str(b.field_sym);
                let fl = fname.to_ascii_lowercase();
                let vname = s.symbol_str(b.val_sym);
                let vstr = if !vname.is_empty() {
                    vname.to_string()
                } else if b.val_int != NO_INT_VAL {
                    b.val_int.to_string()
                } else {
                    String::new()
                };
                let is_fn_val = b.is_func_ptr == 1
                    || (!vname.is_empty()
                        && b.val_int == NO_INT_VAL
                        && resolve_fn(t, vname, None).is_some());

                if let Some(rule) = matched_rule {
                    if rule.cur_state_field.as_deref() == Some(fname) && !vstr.is_empty() {
                        cur_state = vstr.clone();
                    } else if rule.event_field.as_deref() == Some(fname) && !vstr.is_empty() {
                        event_name = vstr.clone();
                    } else if rule.next_state_field.as_deref() == Some(fname) && !vstr.is_empty() {
                        next_state = vstr.clone();
                    } else if rule.action_field.as_deref() == Some(fname) && is_fn_val {
                        action_fn = Some(vname.to_string());
                    } else if rule.guard_field.as_deref() == Some(fname) && is_fn_val {
                        guard_fn = Some(vname.to_string());
                    } else if is_fn_val && action_fn.is_none() {
                        action_fn = Some(vname.to_string());
                    }
                } else if is_fn_val && action_fn.is_none() {
                    action_fn = Some(vname.to_string());
                } else if (fl.contains("next") || fl == "to" || fl == "to_state" || fl == "dst_state")
                    && !vstr.is_empty()
                {
                    next_state = vstr.clone();
                } else if (fl.contains("event") || fl == "ev" || fl == "evt" || fl == "signal" || fl == "trigger")
                    && !vstr.is_empty()
                {
                    event_name = vstr.clone();
                } else if (fl.contains("state") || fl == "from" || fl == "src_state")
                    && cur_state.is_empty()
                    && !vstr.is_empty()
                {
                    cur_state = vstr.clone();
                }
            }

            if cur_state.is_empty() || (next_state.is_empty() && action_fn.is_none()) {
                continue;
            }
            if event_name.is_empty() {
                event_name = format!("EV_{}", row);
            }
            known_states.insert(cur_state.clone());
            if !next_state.is_empty() {
                known_states.insert(next_state.clone());
            }
            parsed_cells.push(ParsedCell {
                cur_state,
                event_name,
                next_state,
                action_fn,
                guard_fn,
            });
        }

        // Guard against false-positive non-STM tables (e.g. 1-row structs or 2D lookup tables with no transitions)
        let has_explicit_non_self = parsed_cells
            .iter()
            .any(|c| !c.next_state.is_empty() && c.next_state != c.cur_state);
        if parsed_cells.len() < 2
            || (known_states.len() < 2 && !has_explicit_non_self)
            || (matched_rule.is_none() && !has_1d_stm_shape && !has_explicit_non_self && row_syms.is_empty() && col_syms.is_empty())
        {
            continue;
        }

        summary.stm_tables_detected += 1;

        let mut state_nodes: FxHashMap<String, u32> = FxHashMap::default();
        let mut outgoing_states: FxHashMap<String, Vec<String>> = FxHashMap::default();
        let mut first_state: Option<String> = None;

        for cell in parsed_cells {
            if first_state.is_none() {
                first_state = Some(cell.cur_state.clone());
            }

            let resolve_stm_fn = |fname: &str| -> Option<u32> {
                resolve_fn(0, fname, None).or_else(|| {
                    sym_pool.get(fname).and_then(|cid| {
                        (0..shards.len()).find_map(|ti| static_fn_defs.get(&(ti, cid)).copied())
                    })
                })
            };

            let action_gid = cell.action_fn.as_deref().and_then(resolve_stm_fn);
            let guard_gid = cell.guard_fn.as_deref().and_then(resolve_stm_fn);

            // If next_state is omitted in the table, inspect action_fn for internal state assignments
            let next_states: Vec<String> = if !cell.next_state.is_empty() {
                vec![cell.next_state.clone()]
            } else if let Some(agid) = action_gid {
                let inferred: Vec<String> = fn_rhs_syms
                    .get(&agid)
                    .map(|syms| {
                        syms.iter()
                            .filter(|sym| known_states.contains(*sym) && *sym != &cell.cur_state)
                            .cloned()
                            .collect()
                    })
                    .unwrap_or_default();
                if inferred.is_empty() {
                    vec![cell.cur_state.clone()]
                } else {
                    inferred
                }
            } else {
                vec![cell.cur_state.clone()]
            };

            let cur_nid = *state_nodes.entry(cell.cur_state.clone()).or_insert_with(|| {
                summary.stm_states += 1;
                alloc_node(SyntheticNode {
                    kind: NodeKind::State,
                    flags: NodeFlags::NONE,
                    sym: cell.cur_state.clone(),
                    ty: table_name.clone(),
                    span: Span::default(),
                })
            });

            let ev_nid = *stm_event_nodes.entry(cell.event_name.clone()).or_insert_with(|| {
                summary.stm_events += 1;
                alloc_node(SyntheticNode {
                    kind: NodeKind::Event,
                    flags: NodeFlags::NONE,
                    sym: cell.event_name.clone(),
                    ty: table_name.clone(),
                    span: Span::default(),
                })
            });
            if let Some(short_ev) = cell.event_name.rsplit("::").next() {
                if short_ev != cell.event_name {
                    stm_event_nodes.entry(short_ev.to_string()).or_insert(ev_nid);
                }
            }

            for next_st in next_states {
                let next_nid = *state_nodes.entry(next_st.clone()).or_insert_with(|| {
                    summary.stm_states += 1;
                    alloc_node(SyntheticNode {
                        kind: NodeKind::State,
                        flags: NodeFlags::NONE,
                        sym: next_st.clone(),
                        ty: table_name.clone(),
                        span: Span::default(),
                    })
                });

                let trans_label = format!("{} --[{}]--> {}", cell.cur_state, cell.event_name, next_st);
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
                    .entry(cell.cur_state.clone())
                    .or_default()
                    .push(next_st);

                if let Some(fn_gid) = action_gid {
                    indirect_edges.push((trans_nid, fn_gid));
                    summary.indirect_calls_resolved += 1;
                }
                if let Some(fn_gid) = guard_gid {
                    indirect_edges.push((trans_nid, fn_gid));
                    summary.indirect_calls_resolved += 1;
                }
            }
        }

        // Smarter initial state selection:
        // 1) Explicit `rule.initial_state` from config
        // 2) State name matching INIT/IDLE/START/CLOSED/BOOT/RESET
        // 3) Fallback to first valid cell's cur_state
        let initial_state = matched_rule
            .and_then(|r| r.initial_state.as_ref())
            .filter(|s| state_nodes.contains_key(*s))
            .cloned()
            .or_else(|| {
                state_nodes
                    .keys()
                    .find(|s| is_initial_state_hint(s))
                    .cloned()
            })
            .or(first_state);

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
    // 5a. Collect recv_apis channel bindings and receiver dispatch scope (recv_fns + 1-hop callees)
    let mut recv_fns: FxHashSet<u32> = FxHashSet::default();
    let mut recv_chan_to_nodes: FxHashMap<String, Vec<u32>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        let call_args_idx = &shard_call_args[t];
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            for rule in &cfg.recv_apis {
                if cname != rule.func_name {
                    continue;
                }
                if cs.enclosing_fn != u32::MAX {
                    recv_fns.insert(base + cs.enclosing_fn);
                }
                let chan_key =
                    normalize_msg_key(&get_call_arg_key(s, call_args_idx, &cs, rule.channel_arg));
                if !chan_key.is_empty() {
                    recv_chan_to_nodes
                        .entry(chan_key)
                        .or_default()
                        .push(base + cs.call_node);
                }
            }
        }
    }

    let mut recv_dispatch_fns: FxHashSet<u32> = recv_fns.clone();
    for &rfn in &recv_fns {
        if let Some(callees) = fn_callees.get(&rfn) {
            recv_dispatch_fns.extend(callees.iter().copied());
        }
    }

    // 5b. Index switch cases: receiver-scoped (sym + INT) vs global fallback (symbolic only)
    let mut recv_scoped_case_by_key: FxHashMap<String, Vec<u32>> = FxHashMap::default();
    let mut global_case_by_key: FxHashMap<String, Vec<u32>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &sc in &s.switch_cases {
            let enc_gid = if sc.enclosing_fn != u32::MAX {
                Some(base + sc.enclosing_fn)
            } else {
                None
            };
            let in_recv_scope = enc_gid.is_some_and(|g| recv_dispatch_fns.contains(&g));
            let csym = s.symbol_str(sc.case_sym);
            if !csym.is_empty() {
                if in_recv_scope {
                    recv_scoped_case_by_key
                        .entry(csym.to_string())
                        .or_default()
                        .push(base + sc.case_node);
                }
                global_case_by_key
                    .entry(csym.to_string())
                    .or_default()
                    .push(base + sc.case_node);
            }
            if sc.case_int != NO_INT_VAL && in_recv_scope {
                recv_scoped_case_by_key
                    .entry(format!("INT:{}", sc.case_int))
                    .or_default()
                    .push(base + sc.case_node);
            }
        }
    }

    // 5c. Index struct-member message ID assignments per function (`msg->type = MSG_X`, `msg.id = CMD_Y`)
    let mut fn_struct_msg_ids: FxHashMap<(u32, String), Vec<String>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        for &pc in &s.ptr_constraints {
            if pc.kind == 6 && pc.enclosing_fn != u32::MAX {
                let fld = s.symbol_str(pc.field_sym);
                if is_msg_id_field(fld) {
                    let base_var = normalize_msg_key(s.symbol_str(pc.lhs_sym));
                    let rhs = strip_fn_ptr_expr(s.symbol_str(pc.rhs_sym));
                    if !base_var.is_empty() && !rhs.is_empty() {
                        fn_struct_msg_ids
                            .entry((base + pc.enclosing_fn, base_var))
                            .or_default()
                            .push(rhs.to_string());
                    }
                }
            }
        }
    }

    // 5d. Detect 1-hop thin send wrappers (functions calling a send_api with a channel/msg_id)
    let mut send_wrapper_chan: FxHashMap<u32, Vec<(String, String)>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        let call_args_idx = &shard_call_args[t];
        for &cs in &s.call_sites {
            if cs.enclosing_fn == u32::MAX {
                continue;
            }
            let cname = s.symbol_str(cs.callee_sym);
            for rule in &cfg.send_apis {
                if cname != rule.func_name {
                    continue;
                }
                let chan_key =
                    normalize_msg_key(&get_call_arg_key(s, call_args_idx, &cs, rule.channel_arg));
                let raw_primary = if let Some(mid_arg) = rule.msg_id_arg {
                    normalize_msg_key(&get_call_arg_key(s, call_args_idx, &cs, mid_arg))
                } else {
                    chan_key.clone()
                };
                if !chan_key.is_empty() || !raw_primary.is_empty() {
                    send_wrapper_chan
                        .entry(base + cs.enclosing_fn)
                        .or_default()
                        .push((chan_key, raw_primary));
                }
            }
        }
    }

    let mut msg_channel_nodes: FxHashMap<String, u32> = FxHashMap::default();
    let mut seen_msg_edges: FxHashSet<(u32, u32)> = FxHashSet::default();

    let mut emit_msg_flow = |sender_gid: u32,
                             hub_key: &str,
                             api_name: &str,
                             receivers: &[u32],
                             alloc_node: &mut dyn FnMut(SyntheticNode) -> u32| {
        if receivers.is_empty() || hub_key.is_empty() {
            return;
        }
        let hub_nid = *msg_channel_nodes
            .entry(hub_key.to_string())
            .or_insert_with(|| {
                summary.msg_channels += 1;
                alloc_node(SyntheticNode {
                    kind: NodeKind::MsgChannel,
                    flags: NodeFlags::NONE,
                    sym: hub_key.to_string(),
                    ty: api_name.to_string(),
                    span: Span::default(),
                })
            });
        if seen_msg_edges.insert((sender_gid, hub_nid)) {
            msg_edges.push((sender_gid, hub_nid));
            summary.msg_flow_edges += 1;
        }
        for &r_gid in receivers {
            if seen_msg_edges.insert((hub_nid, r_gid)) {
                msg_edges.push((hub_nid, r_gid));
                summary.msg_flow_edges += 1;
            }
        }
    };

    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        let call_args_idx = &shard_call_args[t];
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            let enc_gid = if cs.enclosing_fn != u32::MAX {
                Some(base + cs.enclosing_fn)
            } else {
                None
            };

            let mut matched_direct_send = false;
            for rule in &cfg.send_apis {
                if cname != rule.func_name {
                    continue;
                }
                matched_direct_send = true;
                let chan_key =
                    normalize_msg_key(&get_call_arg_key(s, call_args_idx, &cs, rule.channel_arg));
                let primary_key = if let Some(mid_arg) = rule.msg_id_arg {
                    normalize_msg_key(&get_call_arg_key(s, call_args_idx, &cs, mid_arg))
                } else {
                    chan_key.clone()
                };
                let int_key = rule
                    .msg_id_arg
                    .or(Some(rule.channel_arg))
                    .and_then(|idx| get_call_arg_int(call_args_idx, &cs, idx))
                    .map(|v| format!("INT:{}", v));

                // Collect candidate message IDs: direct primary_key + struct-member backtracked IDs (`msg->type = ...`)
                let mut msg_id_keys: Vec<String> = Vec::new();
                if !primary_key.is_empty() {
                    msg_id_keys.push(primary_key.clone());
                }
                if let Some(eg) = enc_gid {
                    if !primary_key.is_empty() {
                        if let Some(fids) = fn_struct_msg_ids.get(&(eg, primary_key.clone())) {
                            for fid in fids {
                                if !msg_id_keys.contains(fid) {
                                    msg_id_keys.push(fid.clone());
                                }
                            }
                        }
                    }
                }

                let mut receivers: Vec<u32> = Vec::new();
                let mut resolved_hub_key = String::new();

                for mk in &msg_id_keys {
                    let prev_len = receivers.len();
                    if let Some(cases) = recv_scoped_case_by_key.get(mk) {
                        receivers.extend(cases.iter().copied());
                    } else if let Some(cases) = global_case_by_key.get(mk) {
                        receivers.extend(cases.iter().copied());
                    }
                    if let Some(cbs) = msg_key_to_callbacks.get(mk) {
                        receivers.extend(cbs.iter().copied());
                    }
                    if let Some(&ev_nid) = stm_event_nodes.get(mk) {
                        receivers.push(ev_nid);
                    }
                    if receivers.len() > prev_len && resolved_hub_key.is_empty() {
                        resolved_hub_key = mk.clone();
                    }
                }

                if receivers.is_empty() {
                    if let Some(ref ik) = int_key {
                        if let Some(cases) = recv_scoped_case_by_key.get(ik) {
                            receivers.extend(cases.iter().copied());
                            if !receivers.is_empty() {
                                resolved_hub_key = ik.clone();
                            }
                        }
                    }
                }

                // Direct channel match against `recv_apis` and `register_cb_apis`
                if !chan_key.is_empty() {
                    if let Some(r_nodes) = recv_chan_to_nodes.get(&chan_key) {
                        receivers.extend(r_nodes.iter().copied());
                        if resolved_hub_key.is_empty() {
                            resolved_hub_key = chan_key.clone();
                        }
                    }
                    if chan_key != primary_key {
                        if let Some(cbs) = msg_key_to_callbacks.get(&chan_key) {
                            receivers.extend(cbs.iter().copied());
                            if resolved_hub_key.is_empty() {
                                resolved_hub_key = chan_key.clone();
                            }
                        }
                    }
                }

                if !receivers.is_empty() {
                    let hub_key = if !resolved_hub_key.is_empty() {
                        resolved_hub_key
                    } else if !primary_key.is_empty() {
                        primary_key
                    } else if let Some(ik) = int_key {
                        ik
                    } else {
                        chan_key
                    };
                    emit_msg_flow(base + cs.call_node, &hub_key, cname, &receivers, &mut alloc_node);
                }
            }

            // 1-hop thin send wrapper lifting: if calling a function that wraps a `send_api`
            if !matched_direct_send && cs.is_indirect == 0 {
                if let Some(callee_gid) = resolve_fn(t, cname, None) {
                    if let Some(wrapped) = send_wrapper_chan.get(&callee_gid) {
                        for (w_chan, _) in wrapped {
                            if w_chan.is_empty() {
                                continue;
                            }
                            let mut receivers: Vec<u32> = Vec::new();
                            if let Some(r_nodes) = recv_chan_to_nodes.get(w_chan) {
                                receivers.extend(r_nodes.iter().copied());
                            }
                            if let Some(cbs) = msg_key_to_callbacks.get(w_chan) {
                                receivers.extend(cbs.iter().copied());
                            }
                            if !receivers.is_empty() {
                                emit_msg_flow(
                                    base + cs.call_node,
                                    w_chan,
                                    cname,
                                    &receivers,
                                    &mut alloc_node,
                                );
                            }
                        }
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
        GlobalEdgeList { layer_id: EdgeLayer::Call.as_u32(), edges: { call_edges.sort_unstable(); call_edges.dedup(); call_edges } },
        GlobalEdgeList { layer_id: EdgeLayer::IndirectCall.as_u32(), edges: { indirect_edges.sort_unstable(); indirect_edges.dedup(); indirect_edges } },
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

/// Arbitrary-index argument symbol lookup (prefers `CallArgMeta`, falls back to `CallSiteMeta.arg0..2`).
fn get_call_arg_sym<'a>(
    s: &'a TuShard,
    call_args_idx: &FxHashMap<u32, Vec<(u16, u32, i64)>>,
    cs: &CallSiteMeta,
    idx: usize,
) -> &'a str {
    if let Some(list) = call_args_idx.get(&cs.call_node) {
        if let Some(&(_, sym_id, _)) = list.iter().find(|&&(i, _, _)| i as usize == idx) {
            let sym = s.symbol_str(sym_id);
            if !sym.is_empty() {
                return sym;
            }
        }
    }
    get_arg_sym(s, cs, idx)
}

/// Arbitrary-index argument integer constant lookup (prefers `CallArgMeta`, falls back to `CallSiteMeta.arg0..2`).
fn get_call_arg_int(
    call_args_idx: &FxHashMap<u32, Vec<(u16, u32, i64)>>,
    cs: &CallSiteMeta,
    idx: usize,
) -> Option<i64> {
    if let Some(list) = call_args_idx.get(&cs.call_node) {
        if let Some(&(_, _, iv)) = list.iter().find(|&&(i, _, _)| i as usize == idx) {
            if iv != NO_INT_VAL {
                return Some(iv);
            }
        }
    }
    get_arg_int(cs, idx)
}

fn get_call_arg_key(
    s: &TuShard,
    call_args_idx: &FxHashMap<u32, Vec<(u16, u32, i64)>>,
    cs: &CallSiteMeta,
    idx: usize,
) -> String {
    let sym = get_call_arg_sym(s, call_args_idx, cs, idx);
    if !sym.is_empty() {
        return sym.to_string();
    }
    if let Some(v) = get_call_arg_int(call_args_idx, cs, idx) {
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
    use cpg_builder::{CallArgMeta, CallSiteMeta, InitBinding, PtrConstraint, SwitchCaseMeta, TuShardBuilder};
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
        assert!(ind_edges.contains(&(cb_call.0, my_cb.0)));
        assert!(ind_edges.contains(&(w_call.0, my_cb.0)));
    }

    #[test]
    fn type_qualified_indirect_call_avoids_bare_field_collision() {
        let mut b = TuShardBuilder::with_capacity("ops.c", 32, 32);
        let sp = Span { file_id: 0, start_byte: 0, len: 10 };
        let tu = b.add_node(NodeKind::TranslationUnit, NodeFlags::IS_DEFINITION, SymbolId::NONE, SymbolId::NONE, sp);

        let fn_a_sym = b.intern("drv_a_read");
        let fn_a = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, fn_a_sym, SymbolId::NONE, sp);
        let fn_b_sym = b.intern("drv_b_read");
        let fn_b = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, fn_b_sym, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, fn_a);
        b.add_edge(EdgeLayer::Ast, tu, fn_b);

        let read_sym = b.intern("read");
        let drv_a_read = b.intern("DrvA::read");
        let drv_b_read = b.intern("DrvB::read");
        b.add_init_binding(InitBinding {
            row_idx: 0, col_idx: -1, val_int: NO_INT_VAL,
            table_sym: drv_a_read.0, field_sym: read_sym.0, val_sym: fn_a_sym.0,
            node_id: tu.0, is_func_ptr: 1, _pad: [0; 7],
        });
        b.add_init_binding(InitBinding {
            row_idx: 0, col_idx: -1, val_int: NO_INT_VAL,
            table_sym: drv_b_read.0, field_sym: read_sym.0, val_sym: fn_b_sym.0,
            node_id: tu.0, is_func_ptr: 1, _pad: [0; 7],
        });

        let caller_sym = b.intern("caller");
        let caller = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, caller_sym, SymbolId::NONE, sp);
        let call_a = b.add_node(NodeKind::CallExpr, NodeFlags::IS_INDIRECT, drv_a_read, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, caller);
        b.add_edge(EdgeLayer::Ast, caller, call_a);
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            call_node: call_a.0, enclosing_fn: caller.0, callee_sym: drv_a_read.0,
            arg0_sym: u32::MAX, arg1_sym: u32::MAX, arg2_sym: u32::MAX,
            is_indirect: 1, _pad: [0; 7],
        });

        let shards = vec![b.finish()];
        let andersen = solve_andersen_points_to(&shards);
        let linked = link_whole_program(&shards, &AnalysisConfig::default(), &andersen);
        let ind_edges = &linked.extra_edges.iter().find(|e| e.layer_id == EdgeLayer::IndirectCall.as_u32()).unwrap().edges;
        assert!(ind_edges.contains(&(call_a.0, fn_a.0)));
        assert!(!ind_edges.contains(&(call_a.0, fn_b.0)), "must not collide across structs: {:?}", ind_edges);
    }

    #[test]
    fn msg_flow_links_struct_msg_type_and_recv_channel_and_arg3() {
        let mut b = TuShardBuilder::with_capacity("ipc.c", 64, 64);
        let sp = Span { file_id: 0, start_byte: 0, len: 10 };
        let tu = b.add_node(NodeKind::TranslationUnit, NodeFlags::IS_DEFINITION, SymbolId::NONE, SymbolId::NONE, sp);

        // Sender sets `msg->type = TCPIP_MSG_INPKT` then calls `sys_mbox_post(&tcpip_mbox, msg)`
        let sender_sym = b.intern("tcpip_inpkt");
        let sender = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, sender_sym, SymbolId::NONE, sp);
        let post_sym = b.intern("sys_mbox_post");
        let post_call = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, post_sym, SymbolId::NONE, sp);
        let mbox_arg_sym = b.intern("&tcpip_mbox");
        let msg_sym = b.intern("msg");
        let type_sym = b.intern("type");
        let inpkt_sym = b.intern("TCPIP_MSG_INPKT");
        b.add_edge(EdgeLayer::Ast, tu, sender);
        b.add_edge(EdgeLayer::Ast, sender, post_call);
        b.add_ptr_constraint(PtrConstraint {
            node_id: post_call.0, enclosing_fn: sender.0,
            lhs_sym: msg_sym.0, rhs_sym: inpkt_sym.0, field_sym: type_sym.0,
            kind: 6, _pad: [0; 3],
        });
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            call_node: post_call.0, enclosing_fn: sender.0, callee_sym: post_sym.0,
            arg0_sym: mbox_arg_sym.0, arg1_sym: msg_sym.0, arg2_sym: u32::MAX,
            is_indirect: 0, _pad: [0; 7],
        });

        // Receiver calls `sys_mbox_fetch(&tcpip_mbox, &msg)` and switches on `TCPIP_MSG_INPKT`
        let recv_fn_sym = b.intern("tcpip_thread");
        let recv_fn = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, recv_fn_sym, SymbolId::NONE, sp);
        let fetch_sym = b.intern("sys_mbox_fetch");
        let fetch_call = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, fetch_sym, SymbolId::NONE, sp);
        let case_node = b.add_node(NodeKind::CaseStmt, NodeFlags::NONE, inpkt_sym, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, recv_fn);
        b.add_edge(EdgeLayer::Ast, recv_fn, fetch_call);
        b.add_edge(EdgeLayer::Ast, recv_fn, case_node);
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            call_node: fetch_call.0, enclosing_fn: recv_fn.0, callee_sym: fetch_sym.0,
            arg0_sym: mbox_arg_sym.0, arg1_sym: msg_sym.0, arg2_sym: u32::MAX,
            is_indirect: 0, _pad: [0; 7],
        });
        b.add_switch_case(SwitchCaseMeta {
            case_int: 1, case_node: case_node.0, enclosing_fn: recv_fn.0,
            cond_sym: type_sym.0, case_sym: inpkt_sym.0,
        });

        // Also test arg index 3 callback registration (`aeCreateFileEvent(el, fd, mask, my_proc, data)`)
        let proc_sym = b.intern("my_proc");
        let proc_fn = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, proc_sym, SymbolId::NONE, sp);
        let ae_sym = b.intern("aeCreateFileEvent");
        let ae_call = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, ae_sym, SymbolId::NONE, sp);
        let fd_sym = b.intern("client_fd");
        b.add_edge(EdgeLayer::Ast, tu, proc_fn);
        b.add_edge(EdgeLayer::Ast, sender, ae_call);
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            call_node: ae_call.0, enclosing_fn: sender.0, callee_sym: ae_sym.0,
            arg0_sym: u32::MAX, arg1_sym: fd_sym.0, arg2_sym: u32::MAX,
            is_indirect: 0, _pad: [0; 7],
        });
        b.add_call_arg(CallArgMeta {
            arg_int: NO_INT_VAL, call_node: ae_call.0, arg_node: proc_fn.0,
            arg_sym: proc_sym.0, arg_index: 3, _pad: [0; 2],
        });

        let shards = vec![b.finish()];
        let andersen = solve_andersen_points_to(&shards);
        let linked = link_whole_program(&shards, &AnalysisConfig::default(), &andersen);
        assert!(linked.summary.msg_channels >= 1, "expected msg_channel >= 1");
        assert!(linked.summary.msg_flow_edges >= 2, "expected msg_flow_edges >= 2");
        let pts_edges = &linked.extra_edges.iter().find(|e| e.layer_id == EdgeLayer::PointsTo.as_u32()).unwrap().edges;
        assert!(pts_edges.contains(&(ae_call.0, proc_fn.0)), "expected arg3 callback registration PointsTo edge");
    }
}
