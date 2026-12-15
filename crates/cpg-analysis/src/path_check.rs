//! Parallel CFG-Flow-Sensitive, Alias-Aware & Relational Path-Sensitive Bug Detector.
//! Combines:
//! - Rayon per-TU parallelism
//! - Stage-1 Zone Abstract Interpretation (`ZoneDomain` over `PathCondMeta`)
//! - Stage-2 Multi-variable SMT/DBM feasibility verification (`check_path_feasible`)
//! - Andersen alias-propagated UAF (`CWE-416`) & Double-Free (`CWE-415`)
//! - RAII scope-exit tracking (`RaiiDtorMeta`) & `LibraryModelDb`
//! - SARIF 2.1.0 `Confidence` (`Must` / `May`) + `codeFlows` witness traces

use crate::abstract_interp::run_zone_abstract_interp;
use crate::lib_models::LibraryModelDb;
use crate::points_to::AndersenResult;
use crate::smt_z3::{
    check_bv_path_feasible, check_bvmul_can_overflow, check_path_feasible,
    infer_bitmask_or_shift_bounds, BvConstraint, FeasibilityResult, RelConstraint,
};
use crate::summary::{strip_template_args, FunctionSummaries};
use cpg_builder::{PathCondMeta, TuShard, NO_INT_VAL};
use cpg_core::{EdgeLayer, NodeFlags, NodeId, NodeKind};
use cpg_io::{Confidence, Finding, TraceStep};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

#[derive(Debug, Clone, Default)]
pub struct PathCheckReport {
    pub findings: Vec<Finding>,
    pub oob_findings: usize,
    pub uaf_double_free_findings: usize,
    pub div_zero_findings: usize,
    pub null_deref_findings: usize,
    pub guarded_false_positives_suppressed: usize,
    pub z3_smt_verified: usize,
    pub abstract_interp_suppressed: usize,
}

pub fn run_path_sensitive_checks(
    shards: &[TuShard],
    andersen: &AndersenResult,
    summaries: &FunctionSummaries,
    tu_files: &[String],
) -> PathCheckReport {
    run_path_sensitive_checks_with_db(shards, andersen, summaries, &LibraryModelDb::builtin(), tu_files)
}

pub fn run_path_sensitive_checks_with_db(
    shards: &[TuShard],
    andersen: &AndersenResult,
    summaries: &FunctionSummaries,
    lib_db: &LibraryModelDb,
    tu_files: &[String],
) -> PathCheckReport {
    let mut node_bases = Vec::with_capacity(shards.len());
    let mut acc = 0u32;
    for s in shards {
        node_bases.push(acc);
        acc += s.num_nodes() as u32;
    }

    let v2_rel_summaries = crate::v2_ai::compute_v2_relational_summaries(shards, Some(summaries));

    let per_tu: Vec<PathCheckReport> = shards
        .par_iter()
        .enumerate()
        .map(|(tu_idx, s)| {
            analyze_tu_path_sensitive(s, node_bases[tu_idx], tu_idx, andersen, summaries, &v2_rel_summaries, lib_db, tu_files)
        })
        .collect();

    let mut total = PathCheckReport::default();
    for r in per_tu {
        total.findings.extend(r.findings);
        total.oob_findings += r.oob_findings;
        total.uaf_double_free_findings += r.uaf_double_free_findings;
        total.div_zero_findings += r.div_zero_findings;
        total.null_deref_findings += r.null_deref_findings;
        total.guarded_false_positives_suppressed += r.guarded_false_positives_suppressed;
        total.z3_smt_verified += r.z3_smt_verified;
        total.abstract_interp_suppressed += r.abstract_interp_suppressed;
    }
    total
}

fn analyze_tu_path_sensitive(
    s: &TuShard,
    node_base: u32,
    tu_idx: usize,
    andersen: &AndersenResult,
    summaries: &FunctionSummaries,
    v2_rel_summaries: &crate::v2_ai::V2RelationalSummaries,
    lib_db: &LibraryModelDb,
    tu_files: &[String],
) -> PathCheckReport {
    let v2_by_fn = crate::v2_ai::analyze_shard_v2(s, Some(summaries), v2_rel_summaries);
    let mut report = PathCheckReport::default();
    let file_uri = tu_files
        .get(tu_idx)
        .cloned()
        .unwrap_or_else(|| s.tu_name.clone());
    let n = s.num_nodes();

    let mut ast_parent = vec![u32::MAX; n];
    let mut ast_children: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l) {
        for &(src, dst) in &s.edges[pos].1 {
            if (dst as usize) < n {
                ast_parent[dst as usize] = src;
                ast_children.entry(src).or_default().push(dst);
            }
        }
    }
    // Where a value goes, past the casts around it: `int *p = (int *)malloc(n)`.
    let value_parent = |node: u32| -> u32 {
        let mut p = ast_parent[node as usize];
        while p != u32::MAX && s.node_kind[p as usize] == NodeKind::CastExpr.as_u8() {
            p = ast_parent[p as usize];
        }
        p
    };
    // An assignment's target when it is a variable: not `*p = ...` (the pointee) nor `a[i] = ...`
    // (an element).
    let assigned_variable = |lhs: u32| -> Option<&str> {
        let k = s.node_kind[lhs as usize];
        let sym = s.symbol_str(s.node_sym[lhs as usize].0);
        if k == NodeKind::ArraySubscript.as_u8() || (k == NodeKind::UnaryOp.as_u8() && sym == "*") {
            return None;
        }
        Some(sym).filter(|v| !v.is_empty())
    };

    let mut cfg_adj: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut is_cfg_node: FxHashSet<u32> = FxHashSet::default();
    if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Cfg.as_u32(), |(l, _)| *l) {
        for &(src, dst) in &s.edges[pos].1 {
            cfg_adj.entry(src).or_default().push(dst);
            is_cfg_node.insert(src);
            is_cfg_node.insert(dst);
        }
    }

    // Prune outgoing CFG edges from call sites invoking interprocedurally proven `noreturn_fns`
    {
        let mut noreturn_cfg_nodes: FxHashSet<u32> = FxHashSet::default();
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            let short = cname.rsplit("::").next().unwrap_or(cname);
            if summaries.noreturn_fns.contains(cname)
                || short.ends_with("_abort")
                || short.ends_with("Abort")
                || matches!(short, "__assert_fail" | "__assert_rtn" | "_wassert" | "abort" | "exit" | "_exit" | "_Exit" | "quick_exit")
            {
                let mut cur = cs.call_node;
                let mut steps = 0;
                while !is_cfg_node.contains(&cur) && (cur as usize) < n && steps < 16 {
                    let p = ast_parent[cur as usize];
                    if p == u32::MAX { break; }
                    cur = p;
                    steps += 1;
                }
                if is_cfg_node.contains(&cur) {
                    noreturn_cfg_nodes.insert(cur);
                }
            }
        }
        for nr in noreturn_cfg_nodes {
            cfg_adj.remove(&nr);
        }
    }

    let reverse_cfg = std::cell::OnceCell::new();
    let lift_to_cfg = |mut nid: u32| -> u32 {
        let mut steps = 0;
        while !is_cfg_node.contains(&nid) && (nid as usize) < n && steps < 16 {
            let p = ast_parent[nid as usize];
            if p == u32::MAX {
                break;
            }
            nid = p;
            steps += 1;
        }
        nid
    };

    let mut by_fn: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
    for (i, gm) in s.guard_metas.iter().enumerate() {
        if gm.enclosing_fn != u32::MAX {
            by_fn.entry(gm.enclosing_fn).or_default().push(i);
        }
    }
    for &cs in &s.call_sites {
        if cs.enclosing_fn != u32::MAX {
            let cname = s.symbol_str(cs.callee_sym);
            let cname_norm = strip_template_args(cname);
            let k = if summaries.frees_param.contains_key(cname)
                || summaries.returns_heap.contains(cname)
                || summaries.returns_alloc_kind.contains_key(cname)
                || summaries.out_param_heap.contains_key(cname)
                || summaries.nullable_returns.contains(cname)
                || summaries.div_params.contains_key(cname)
                || summaries.deref_params.contains_key(cname)
            {
                cname
            } else {
                cname_norm.as_str()
            };
            if cs.is_indirect != 0
                || matches!(cname, "malloc" | "realloc" | "memcpy" | "memmove" | "printf" | "fprintf" | "sprintf" | "snprintf" | "syslog")
                || summaries.frees_param.contains_key(k)
                || summaries.returns_heap.contains(k)
                || summaries.returns_alloc_kind.contains_key(k)
                || summaries.out_param_heap.contains_key(k)
                || summaries.nullable_returns.contains(k)
                || summaries.div_params.contains_key(k)
                || summaries.deref_params.contains_key(k)
                || lib_db.buffer_writes.contains_key(cname)
                || lib_db.deref_args.contains_key(cname)
            {
                by_fn.entry(cs.enclosing_fn).or_default();
            }
        }
    }

    let mut calls_by_fn: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
    for (ci, cs) in s.call_sites.iter().enumerate() {
        if cs.enclosing_fn != u32::MAX {
            calls_by_fn.entry(cs.enclosing_fn).or_default().push(ci);
        }
    }

    let mut conds_by_fn: FxHashMap<u32, Vec<&PathCondMeta>> = FxHashMap::default();
    for pc in &s.path_conds {
        if pc.enclosing_fn != u32::MAX {
            conds_by_fn.entry(pc.enclosing_fn).or_default().push(pc);
        }
    }

    let mut raii_by_fn: FxHashMap<u32, Vec<(u32, &str, u8)>> = FxHashMap::default();
    for rm in &s.raii_dtors {
        if rm.enclosing_fn != u32::MAX {
            let v = s.symbol_str(rm.var_sym);
            if !v.is_empty() {
                raii_by_fn
                    .entry(rm.enclosing_fn)
                    .or_default()
                    .push((rm.node_id, v, rm.dtor_kind));
            }
        }
    }

    let mut call_args_by_call: FxHashMap<u32, Vec<(u16, &str, i64)>> = FxHashMap::default();
    for ca in &s.call_args {
        call_args_by_call.entry(ca.call_node).or_default().push((
            ca.arg_index,
            s.symbol_str(ca.arg_sym),
            ca.arg_int,
        ));
    }

    let mut scoped_fn_by_id: FxHashMap<u32, &str> = FxHashMap::default();
    let mut scoped_var_by_fn: FxHashMap<(u32, &str), &str> = FxHashMap::default();
    for um in &s.symbol_usrs {
        let nid = um.node_id as usize;
        if nid >= n {
            continue;
        }
        let k = s.node_kind[nid];
        let sc = s.symbol_str(um.scoped_sym);
        if sc.is_empty() {
            continue;
        }
        if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
            scoped_fn_by_id.insert(um.node_id, sc);
        } else if k == NodeKind::VarDecl.as_u8() || k == NodeKind::ParamDecl.as_u8() {
            let raw = s.symbol_str(s.node_sym[nid].0);
            if !raw.is_empty() {
                // Walk AST parent to find enclosing fn
                let mut cur = um.node_id;
                for _ in 0..32 {
                    let p = ast_parent[cur as usize];
                    if p == u32::MAX {
                        break;
                    }
                    let pk = s.node_kind[p as usize];
                    if pk == NodeKind::FunctionDecl.as_u8() || pk == NodeKind::MethodDecl.as_u8() {
                        scoped_var_by_fn.insert((p, raw), sc);
                        break;
                    }
                    cur = p;
                }
            }
        }
    }

    // Index pointer writes and scoped declarations once per TU, preserving
    // their original order and the nearest owning function.
    let mut reassigns_by_fn: FxHashMap<u32, Vec<(u32, &str)>> = FxHashMap::default();
    let mut heap_alloc_vars_by_fn: FxHashMap<u32, FxHashSet<&str>> = FxHashMap::default();
    // Alloc kind per (fn_id, var): 0 = malloc/calloc, 1 = C++ scalar new, 2 = C++ array new[]
    let mut alloc_kind_by_fn: FxHashMap<u32, FxHashMap<&str, u8>> = FxHashMap::default();
    let mut alloc_reassigns_by_fn: FxHashMap<u32, Vec<(u32, &str)>> = FxHashMap::default();
    let mut copy_aliases_by_fn: FxHashMap<u32, Vec<(u32, &str, &str)>> = FxHashMap::default();
    for &pc in &s.ptr_constraints {
        if pc.enclosing_fn == u32::MAX {
            continue;
        }
        if matches!(pc.kind, 0 | 1 | 4) {
            let lv = s.symbol_str(pc.lhs_sym);
            let rv = s.symbol_str(pc.rhs_sym);
            if !lv.is_empty() && !matches!(rv, "NULL" | "nullptr" | "0") {
                reassigns_by_fn.entry(pc.enclosing_fn).or_default().push((pc.node_id, lv));
            }
        }
        if pc.kind == 4 {
            let v = s.symbol_str(pc.lhs_sym);
            let rhs = s.symbol_str(pc.rhs_sym);
            if !v.is_empty() {
                alloc_reassigns_by_fn
                    .entry(pc.enclosing_fn)
                    .or_default()
                    .push((pc.node_id, v));
                if rhs.starts_with("heap@") {
                    heap_alloc_vars_by_fn.entry(pc.enclosing_fn).or_default().insert(v);
                    if !rhs.starts_with("heap@dyncast:") {
                        alloc_kind_by_fn.entry(pc.enclosing_fn).or_default().insert(v, 0);
                    }
                } else if rhs.starts_with("heap_new@") {
                    alloc_kind_by_fn.entry(pc.enclosing_fn).or_default().insert(v, 1);
                } else if rhs.starts_with("heap_new_null@") {
                    heap_alloc_vars_by_fn.entry(pc.enclosing_fn).or_default().insert(v);
                    alloc_kind_by_fn.entry(pc.enclosing_fn).or_default().insert(v, 1);
                } else if rhs.starts_with("heap_arr@") {
                    alloc_kind_by_fn.entry(pc.enclosing_fn).or_default().insert(v, 2);
                } else if rhs.starts_with("heap_arr_null@") {
                    heap_alloc_vars_by_fn.entry(pc.enclosing_fn).or_default().insert(v);
                    alloc_kind_by_fn.entry(pc.enclosing_fn).or_default().insert(v, 2);
                }
            }
        } else if pc.kind == 1 {
            let lhs = s.symbol_str(pc.lhs_sym);
            let rhs = s.symbol_str(pc.rhs_sym);
            // Exclude interprocedural `callee::param = actual_arg` bindings from intra-function copy aliases!
            if !lhs.is_empty() && !rhs.is_empty() && lhs != rhs && !lhs.contains("::") && !rhs.contains("::") {
                copy_aliases_by_fn
                    .entry(pc.enclosing_fn)
                    .or_default()
                    .push((pc.node_id, lhs, rhs));
            }
        }
    }

    let mut fn_params_by_fn: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
    let mut fn_signed_params_by_fn: FxHashMap<u32, FxHashSet<&str>> = FxHashMap::default();
    let mut fn_mut_char_params_by_fn: FxHashMap<u32, FxHashSet<&str>> = FxHashMap::default();
    for nid in 0..n {
        if s.node_kind[nid] == NodeKind::VarDecl.as_u8() {
            let var = s.symbol_str(s.node_sym[nid].0);
            let mut cur = nid;
            for _ in 0..32 {
                let parent = ast_parent[cur];
                if parent == u32::MAX || var.is_empty() {
                    break;
                }
                cur = parent as usize;
                let kind = s.node_kind[cur];
                if kind == NodeKind::FunctionDecl.as_u8() || kind == NodeKind::MethodDecl.as_u8() {
                    reassigns_by_fn.entry(parent).or_default().push((nid as u32, var));
                    break;
                }
            }
        }
        if s.node_kind[nid] == NodeKind::ParamDecl.as_u8() {
            let p = ast_parent[nid];
            if p != u32::MAX {
                let pk = s.node_kind[p as usize];
                if pk == NodeKind::FunctionDecl.as_u8() || pk == NodeKind::MethodDecl.as_u8() {
                    let pname = s.symbol_str(s.node_sym[nid].0);
                    let pty = s.symbol_str(s.node_type[nid].0);
                    fn_params_by_fn.entry(p).or_default().push(pname);
                    let is_signed_int = !pty.contains("unsigned")
                        && !pty.contains("size_t")
                        && !pty.contains("uint")
                        && !pty.contains('*')
                        && (pty == "int"
                            || pty == "long"
                            || pty == "short"
                            || pty == "ssize_t"
                            || pty == "int32_t"
                            || pty == "int64_t"
                            || pty.starts_with("signed "));
                    if is_signed_int && !pname.is_empty() {
                        fn_signed_params_by_fn.entry(p).or_default().insert(pname);
                    }
                    let is_mut_char_ptr = pty.contains("char")
                        && !pty.contains("const")
                        && !pname.is_empty();
                    if is_mut_char_ptr {
                        fn_mut_char_params_by_fn.entry(p).or_default().insert(pname);
                    }
                }
            }
        }
    }

    let mut calls_by_callee: FxHashMap<&str, Vec<usize>> = FxHashMap::default();
    for (ci, cs) in s.call_sites.iter().enumerate() {
        let cname = s.symbol_str(cs.callee_sym);
        if !cname.is_empty() {
            calls_by_callee.entry(cname).or_default().push(ci);
        }
    }

    for (fn_id, indices) in by_fn {
        let fn_conds = conds_by_fn.get(&fn_id).map(|v| v.as_slice()).unwrap_or(&[]);
        let zone_states = if !fn_conds.is_empty() {
            run_zone_abstract_interp(fn_id, &cfg_adj, fn_conds, s)
        } else {
            FxHashMap::default()
        };

        let mut array_sizes: FxHashMap<&str, i64> = FxHashMap::default();
        let mut cfg_frees: FxHashMap<u32, Vec<(&str, u32)>> = FxHashMap::default();
        let mut moved_from_nodes: FxHashSet<u32> = FxHashSet::default();
        let mut reported_mismatch: FxHashSet<(u32, &str)> = FxHashSet::default();
        let mut cfg_reassigns: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
        let mut cfg_nonnull_reassigns: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
        let mut cfg_reassign_min_byte: FxHashMap<(u32, &str), u32> = FxHashMap::default();
        if let Some(allocs) = alloc_reassigns_by_fn.get(&fn_id) {
            for &(nid, v) in allocs {
                cfg_reassigns.entry(lift_to_cfg(nid)).or_default().push(v);
            }
        }
        if let Some(entries) = reassigns_by_fn.get(&fn_id) {
            for &(nid, var) in entries {
                cfg_reassigns.entry(lift_to_cfg(nid)).or_default().push(var);
            }
        }
        // Address-of out-parameter calls (e.g. `redisFormatCommand(&buf, ...)`, `asprintf(&p, ...)`) redefine `buf`
        if let Some(cidxs) = calls_by_fn.get(&fn_id) {
            for &ci in cidxs {
                let cs = &s.call_sites[ci];
                let cfg_n = lift_to_cfg(cs.call_node);
                let arg_strs: Vec<&str> = if let Some(list) = call_args_by_call.get(&cs.call_node) {
                    list.iter().map(|&(_, asym, _)| asym).collect()
                } else {
                    vec![
                        s.symbol_str(cs.arg0_sym),
                        s.symbol_str(cs.arg1_sym),
                        s.symbol_str(cs.arg2_sym),
                    ]
                };
                for raw in arg_strs {
                    let t = raw.trim();
                    if let Some(rest) = t.strip_prefix('&') {
                        let base = rest.trim().trim_start_matches('(').trim_end_matches(')').trim();
                        if !base.is_empty() && !base.contains(' ') {
                            cfg_reassigns.entry(cfg_n).or_default().push(base);
                        }
                    }
                }
            }
        }
        let mut cfg_derefs: FxHashMap<u32, Vec<(&str, u32, u8)>> = FxHashMap::default();
        let mut correlated_out_guards: FxHashMap<&str, (&str, bool)> = FxHashMap::default();
        let mut null_init_cfg_by_var: FxHashMap<&str, Vec<u32>> = FxHashMap::default();
        let mut heap_alloc_cfgs_by_var: FxHashMap<&str, Vec<u32>> = FxHashMap::default();
        let mut heap_alloc_calls_by_var: FxHashMap<&str, Vec<(u32, u32)>> = FxHashMap::default();
        let mut uninit_decl_cfg_by_var: FxHashMap<&str, u32> = FxHashMap::default();
        let mut reported_uninit_vars: FxHashSet<&str> = FxHashSet::default();
        let mut iter_binds: FxHashMap<&str, (&str, u32, u32)> = FxHashMap::default();
        let mut container_muts: FxHashMap<&str, Vec<(u32, u32, &str)>> = FxHashMap::default();
        let mut addr_passed_vars: FxHashSet<&str> = FxHashSet::default();
        let mut guarded_out_bases: FxHashSet<&str> = FxHashSet::default();
        let mut local_heap_vars: FxHashSet<&str> = heap_alloc_vars_by_fn
            .get(&fn_id)
            .cloned()
            .unwrap_or_default();
        let mut local_nullable_assign_byte: FxHashMap<&str, u32> = FxHashMap::default();
        let mut nonnull_reassigned_vars: FxHashSet<&str> = FxHashSet::default();
        let mut zero_assigned_vars: FxHashSet<&str> = FxHashSet::default();
        let mut reported_null_deref_vars: FxHashSet<&str> = FxHashSet::default();
        let mut reported_div_zero_vars: FxHashSet<&str> = FxHashSet::default();
        let mut raii_managed_vars: FxHashSet<&str> = FxHashSet::default();
        let scoped_fn_name = scoped_fn_by_id
            .get(&fn_id)
            .copied()
            .unwrap_or_else(|| s.symbol_str(s.node_sym[fn_id as usize].0));

        if let Some(dtors) = raii_by_fn.get(&fn_id) {
            for &(_, v, dk) in dtors {
                if dk == 1 {
                    raii_managed_vars.insert(v);
                }
            }
        }

        // First collect FixedArrayDecl sizes, NULL-initialized pointers, and STL iterator/mutation metadata
        for &idx in &indices {
            let gm = &s.guard_metas[idx];
            let v = s.symbol_str(gm.var_sym);
            if v.is_empty() {
                continue;
            }
            if gm.kind == 5 {
                array_sizes.insert(v, gm.const_val);
            } else if gm.kind == 7 && gm.const_val == 0 && s.symbol_str(gm.aux_sym) == "NULL" {
                null_init_cfg_by_var.entry(v).or_default().push(lift_to_cfg(gm.node_id));
            } else if gm.kind == 7 && gm.const_val == 1 && s.symbol_str(gm.aux_sym) == "ADDR_PASS" {
                addr_passed_vars.insert(v);
                cfg_reassigns.entry(lift_to_cfg(gm.node_id)).or_default().push(v);
            } else if gm.kind == 10 {
                let cname = s.symbol_str(gm.aux_sym);
                if !cname.is_empty() {
                    iter_binds.insert(v, (cname, lift_to_cfg(gm.node_id), gm.node_id));
                }
            } else if gm.kind == 11 {
                let mname = s.symbol_str(gm.aux_sym);
                container_muts
                    .entry(v)
                    .or_default()
                    .push((lift_to_cfg(gm.node_id), gm.node_id, mname));
            } else if gm.kind == 7 {
                let cn = lift_to_cfg(gm.node_id);
                cfg_reassigns.entry(cn).or_default().push(v);
                let w_byte = if (gm.node_id as usize) < n {
                    s.node_span[gm.node_id as usize].start_byte
                } else {
                    u32::MAX
                };
                cfg_reassign_min_byte
                    .entry((cn, v))
                    .and_modify(|b| {
                        if w_byte < *b {
                            *b = w_byte;
                        }
                    })
                    .or_insert(w_byte);
            } else if gm.kind == 13 {
                uninit_decl_cfg_by_var.insert(v, lift_to_cfg(gm.node_id));
            }
        }

        // Interprocedural summary + LibraryModelDb injection
        if let Some(cidxs) = calls_by_fn.get(&fn_id) {
            for &ci in cidxs {
                let cs_addr = &s.call_sites[ci];
                for sym_id in [cs_addr.arg0_sym, cs_addr.arg1_sym, cs_addr.arg2_sym] {
                    if let Some(rest) = s.symbol_str(sym_id).trim().strip_prefix('&') {
                        let b = rest.trim().trim_matches(|c| c == '(' || c == ')').trim();
                        if !b.is_empty() && !b.contains(' ') {
                            addr_passed_vars.insert(b);
                            cfg_reassigns.entry(lift_to_cfg(cs_addr.call_node)).or_default().push(b);
                        }
                    }
                }
                if let Some(alist) = call_args_by_call.get(&cs_addr.call_node) {
                    for &(_, asym, _) in alist {
                        if let Some(rest) = asym.trim().strip_prefix('&') {
                            let b = rest.trim().trim_matches(|c| c == '(' || c == ')').trim();
                            if !b.is_empty() && !b.contains(' ') {
                                addr_passed_vars.insert(b);
                                cfg_reassigns.entry(lift_to_cfg(cs_addr.call_node)).or_default().push(b);
                            }
                        }
                    }
                }
                let cs = &s.call_sites[ci];
                let cname = s.symbol_str(cs.callee_sym);
                let cargs = call_args_by_call.get(&cs.call_node);
                let get_arg_sym_at = |idx: usize| -> &str {
                    if let Some(list) = cargs {
                        if let Some(found) = list.iter().find(|a| a.0 as usize == idx) {
                            return found.1;
                        }
                    }
                    match idx {
                        0 => s.symbol_str(cs.arg0_sym),
                        1 => s.symbol_str(cs.arg1_sym),
                        2 => s.symbol_str(cs.arg2_sym),
                        _ => "",
                    }
                };
                let get_arg_int_at = |idx: usize| -> i64 {
                    if let Some(list) = cargs {
                        if let Some(found) = list.iter().find(|a| a.0 as usize == idx) {
                            return found.2;
                        }
                    }
                    match idx {
                        0 => cs.arg0_int,
                        1 => cs.arg1_int,
                        2 => cs.arg2_int,
                        _ => NO_INT_VAL,
                    }
                };

                let cname_norm = strip_template_args(cname);
                let skey = if summaries.frees_param.contains_key(cname)
                    || summaries.returns_heap.contains(cname)
                    || summaries.returns_alloc_kind.contains_key(cname)
                    || summaries.out_param_heap.contains_key(cname)
                    || summaries.out_param_inits.contains_key(cname)
                    || summaries.nullable_returns.contains(cname)
                    || summaries.div_params.contains_key(cname)
                    || summaries.deref_params.contains_key(cname)
                {
                    cname
                } else {
                    cname_norm.as_str()
                };
                if let Some(pidxs) = summaries.frees_param.get(skey) {
                    for &pidx in pidxs {
                        let arg_v = get_arg_sym_at(pidx);
                        if !arg_v.is_empty() {
                            // Cross-function / template / virtual CWE-762-MISMATCHED-DEALLOC
                            if let (Some(&ak), Some(&dk)) = (
                                alloc_kind_by_fn.get(&fn_id).and_then(|m| m.get(arg_v)),
                                summaries.frees_param_kind.get(&(skey.to_string(), pidx)),
                            ) {
                                if ak != dk {
                                    let ak_str = match ak { 0 => "malloc/calloc", 1 => "new", _ => "new[]" };
                                    let dk_str = match dk { 0 => "free()", 1 => "delete", _ => "delete[]" };
                                    let sp = s.node_span[cs.call_node as usize];
                                    report.uaf_double_free_findings += 1;
                                    report.findings.push(
                                        Finding::new(
                                            "CWE-762-MISMATCHED-DEALLOC",
                                            format!(
                                                "Interprocedural mismatched deallocation on `{}`: allocated with `{}` but freed via `{}` using `{}`",
                                                arg_v, ak_str, cname, dk_str
                                            ),
                                            file_uri.clone(),
                                            sp.start_byte,
                                            sp.len,
                                            NodeId(node_base + cs.call_node),
                                        )
                                        .with_confidence(Confidence::Must),
                                    );
                                }
                            }
                            cfg_frees
                                .entry(lift_to_cfg(cs.call_node))
                                .or_default()
                                .push((arg_v, cs.call_node));
                        }
                    }
                }
                let is_heap_ret = summaries.returns_heap.contains(skey);
                let is_null_ret = summaries.nullable_returns.contains(skey);
                let ret_ak = summaries.returns_alloc_kind.get(skey).copied();
                if ((is_heap_ret || is_null_ret) && !summaries.nonnull_returns.contains(skey))
                    || ret_ak.is_some()
                {
                    let assign_byte = s.node_span[cs.call_node as usize].start_byte;
                    let is_param = |name: &str| -> bool {
                        fn_params_by_fn
                            .get(&fn_id)
                            .is_some_and(|ps| ps.contains(&name))
                    };
                    let parent = value_parent(cs.call_node);
                    if parent != u32::MAX {
                        let pk = s.node_kind[parent as usize];
                        let psym = s.symbol_str(s.node_sym[parent as usize].0);
                        let target_var = if pk == NodeKind::VarDecl.as_u8() && !psym.is_empty() {
                            Some(psym)
                        } else if psym == "=" {
                            // `*outp = alloc()` assigns to the pointee, NOT to `outp` itself!
                            ast_children
                                .get(&parent)
                                .and_then(|ch| ch.first())
                                .and_then(|&lhs_nid| assigned_variable(lhs_nid))
                        } else {
                            None
                        };
                        if let Some(tv) = target_var {
                            if let Some(ak) = ret_ak {
                                alloc_kind_by_fn.entry(fn_id).or_default().insert(tv, ak);
                            }
                            let is_infallible_alloc = matches!(
                                skey,
                                "xmalloc" | "xcalloc" | "xrealloc" | "xstrdup" | "xstrndup"
                                | "xmemdupz" | "xmemdup" | "xasprintf" | "xstrfmt"
                                | "g_malloc" | "g_malloc0" | "g_malloc_n" | "g_malloc0_n"
                                | "g_new" | "g_new0" | "g_strdup" | "g_strndup"
                                | "zmalloc" | "zcalloc" | "zrealloc" | "zstrdup"
                                | "emalloc" | "ecalloc" | "erealloc" | "estrdup" | "estrndup"
                                | "palloc" | "palloc0" | "repalloc" | "pstrdup"
                            );
                            if !summaries.nonnull_returns.contains(skey) && !is_infallible_alloc {
                                if is_heap_ret {
                                    local_heap_vars.insert(tv);
                                    let acfg = lift_to_cfg(cs.call_node);
                                    heap_alloc_cfgs_by_var.entry(tv).or_default().push(acfg);
                                    heap_alloc_calls_by_var.entry(tv).or_default().push((acfg, cs.call_node));
                                } else if is_null_ret && !is_param(tv) {
                                    local_nullable_assign_byte
                                        .entry(tv)
                                        .and_modify(|b| {
                                            if assign_byte < *b {
                                                *b = assign_byte;
                                            }
                                        })
                                        .or_insert(assign_byte);
                                }
                            } else {
                                nonnull_reassigned_vars.insert(tv);
                            }
                        }
                    }
                }
                // Out-param heap allocation ownership transfer (`alloc_buf(&p)`)
                // + Guarded Bi-Abduction correlated return code (`(ret == 0) => (*out != NULL)`).
                if let Some(oh_pidxs) = summaries.out_param_heap.get(skey) {
                    let parent = ast_parent[cs.call_node as usize];
                    let ret_var = if parent != u32::MAX {
                        let psym = s.symbol_str(s.node_sym[parent as usize].0);
                        if !psym.is_empty() && !matches!(psym, "=" | "==") {
                            Some(psym)
                        } else if psym == "=" {
                            ast_children
                                .get(&parent)
                                .and_then(|ch| ch.first())
                                .map(|&c| s.symbol_str(s.node_sym[c as usize].0))
                                .filter(|v| !v.is_empty())
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    for &pidx in oh_pidxs {
                        let is_zero_succ = summaries
                            .out_param_on_zero_ret
                            .get(skey)
                            .is_some_and(|set| set.contains(&pidx));
                        let is_nz_succ = summaries
                            .out_param_on_nonzero_ret
                            .get(skey)
                            .is_some_and(|set| set.contains(&pidx));
                        let raw = get_arg_sym_at(pidx).trim();
                        let base = raw
                            .strip_prefix('&')
                            .unwrap_or(raw)
                            .trim()
                            .trim_matches(|c| c == '(' || c == ')')
                            .trim();
                        if !base.is_empty() && !base.contains(' ') {
                            if let Some(&oak) = summaries.out_param_alloc_kind.get(&(skey.to_string(), pidx)) {
                                alloc_kind_by_fn.entry(fn_id).or_default().insert(base, oak);
                                if oak == 0 {
                                    local_heap_vars.insert(base);
                                }
                            } else {
                                local_heap_vars.insert(base);
                            }
                            if is_zero_succ || is_nz_succ {
                                guarded_out_bases.insert(base);
                                if let Some(rv) = ret_var {
                                    correlated_out_guards.insert(base, (rv, is_zero_succ));
                                }
                            }
                        }
                    }
                }
                if let Some(out_pidxs) = summaries.out_param_inits.get(skey) {
                    let cfg_n = lift_to_cfg(cs.call_node);
                    for &pidx in out_pidxs {
                        let raw = get_arg_sym_at(pidx).trim();
                        let base = raw
                            .strip_prefix('&')
                            .unwrap_or(raw)
                            .trim()
                            .trim_matches(|c| c == '(' || c == ')')
                            .trim();
                        if !base.is_empty() && !base.contains(' ') {
                            cfg_reassigns.entry(cfg_n).or_default().push(base);
                            if !guarded_out_bases.contains(base) {
                                nonnull_reassigned_vars.insert(base);
                            }
                        }
                    }
                }
                // Stage-2 Z3 QF_BV Integer Overflow Check (CWE-190) on `malloc(param * factor)`
                if matches!(cname, "malloc" | "realloc") {
                    let sz_idx = if cname == "realloc" { 1 } else { 0 };
                    let sz_expr = get_arg_sym_at(sz_idx).trim();
                    if let Some((lhs_m, rhs_m)) = sz_expr.split_once('*') {
                        fn strip_outer(mut s: &str) -> &str {
                            loop {
                                let t = s.trim();
                                if let Some(inner) = t.strip_prefix('(').and_then(|x| x.strip_suffix(')')) {
                                    s = inner;
                                } else {
                                    return t;
                                }
                            }
                        }
                        let l = strip_outer(lhs_m);
                        let r = strip_outer(rhs_m);
                        let eval_factor = |t: &str| -> Option<u64> {
                            if let Ok(v) = t.parse::<u64>() {
                                return (v >= 2).then_some(v);
                            }
                            if t.starts_with("sizeof(") && t.ends_with(')') {
                                return Some(8);
                            }
                            None
                        };
                        let (var_part, factor_opt) = if let Some(f) = eval_factor(r) {
                            (l, Some(f))
                        } else if let Some(f) = eval_factor(l) {
                            (r, Some(f))
                        } else {
                            ("", None)
                        };
                        if let Some(factor) = factor_opt {
                            let is_param_var = fn_params_by_fn
                                .get(&fn_id)
                                .is_some_and(|ps| ps.contains(&var_part));
                            if is_param_var {
                                let cfg_n = lift_to_cfg(cs.call_node);
                                let iv = zone_states
                                    .get(&cfg_n)
                                    .map(|z| z.interval_of(var_part));
                                let lo = iv.and_then(|i| (i.lo > i64::MIN / 4).then_some(i.lo));
                                let hi = iv.and_then(|i| (i.hi < i64::MAX / 4).then_some(i.hi));
                                if check_bvmul_can_overflow(var_part, factor, lo, hi, 32)
                                    == FeasibilityResult::Sat
                                {
                                    let sp = s.node_span[cs.call_node as usize];
                                    report.oob_findings += 1;
                                    report.findings.push(
                                        Finding::new(
                                            "CWE-190-INT-OVERFLOW",
                                            format!(
                                                "Potential 32-bit integer overflow in allocation size `{}`: unbounded parameter `{}` multiplied by {} (Z3 QF_BV SAT)",
                                                sz_expr, var_part, factor
                                            ),
                                            file_uri.clone(),
                                            sp.start_byte,
                                            sp.len,
                                            NodeId(node_base + cs.call_node),
                                        )
                                        .with_confidence(Confidence::May),
                                    );
                                } else {
                                    report.z3_smt_verified += 1;
                                }
                            }
                        }
                    }
                }
                // Signed-to-Unsigned Negative Size Conversion (CWE-195-SIGN-CONV) with Z3 QF_LIA
                if matches!(cname, "memcpy" | "memmove" | "malloc") {
                    let sz_idx = if cname == "malloc" { 0 } else { 2 };
                    let sz_var = get_arg_sym_at(sz_idx).trim();
                    let is_signed_p = fn_signed_params_by_fn
                        .get(&fn_id)
                        .is_some_and(|ps| ps.contains(sz_var));
                    if is_signed_p {
                        let cfg_n = lift_to_cfg(cs.call_node);
                        if let Some(z) = zone_states.get(&cfg_n) {
                            let iv = z.interval_of(sz_var);
                            // Programmer bounded upper limit (e.g. `if (len < 64)`) without guarding `len >= 0`
                            if iv.hi < i64::MAX / 4 && iv.lo <= i64::MIN / 4 {
                                let rels = [
                                    RelConstraint::VarLeConst(sz_var.to_string(), iv.hi),
                                    RelConstraint::VarLtConst(sz_var.to_string(), 0),
                                ];
                                if check_path_feasible(&rels) == FeasibilityResult::Sat {
                                    let sp = s.node_span[cs.call_node as usize];
                                    report.z3_smt_verified += 1;
                                    report.findings.push(
                                        Finding::new(
                                            "CWE-195-SIGN-CONV",
                                            format!(
                                                "Signed-to-unsigned conversion bug in `{}()`: signed parameter `{}` has upper bound <= {} but no non-negative check (Z3 SAT for `{}` < 0)",
                                                cname, sz_var, iv.hi, sz_var
                                            ),
                                            file_uri.clone(),
                                            sp.start_byte,
                                            sp.len,
                                            NodeId(node_base + cs.call_node),
                                        )
                                        .with_confidence(Confidence::Must),
                                    );
                                }
                            } else if iv.lo >= 0 {
                                report.z3_smt_verified += 1;
                                report.guarded_false_positives_suppressed += 1;
                            }
                        }
                    }
                }
                // Format String Vulnerability (CWE-134-FORMAT-STRING) on printf/fprintf/sprintf/snprintf/syslog
                if matches!(cname, "printf" | "fprintf" | "sprintf" | "snprintf" | "syslog") {
                    let fmt_idx = match cname {
                        "printf" => 0,
                        "snprintf" => 2,
                        _ => 1,
                    };
                    let fmt_arg = get_arg_sym_at(fmt_idx).trim();
                    let next_arg = get_arg_sym_at(fmt_idx + 1).trim();
                    if !fmt_arg.is_empty()
                        && next_arg.is_empty()
                        && !fmt_arg.starts_with('"')
                        && fmt_arg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    {
                        let is_local_arr = array_sizes.contains_key(fmt_arg);
                        let is_sanitized_local = is_local_arr
                            && calls_by_fn.get(&fn_id).is_some_and(|cidxs| {
                                cidxs.iter().any(|&ci| {
                                    let cs2 = &s.call_sites[ci];
                                    if s.node_span[cs2.call_node as usize].start_byte >= s.node_span[cs.call_node as usize].start_byte {
                                        return false;
                                    }
                                    let cn2 = s.symbol_str(cs2.callee_sym).to_ascii_lowercase();
                                    let looks_validator = cn2.contains("check")
                                        || cn2.contains("valid")
                                        || cn2.contains("sanitiz")
                                        || cn2.contains("format");
                                    if !looks_validator {
                                        return false;
                                    }
                                    s.symbol_str(cs2.arg0_sym).trim() == fmt_arg
                                        || s.symbol_str(cs2.arg1_sym).trim() == fmt_arg
                                        || s.symbol_str(cs2.arg2_sym).trim() == fmt_arg
                                        || call_args_by_call.get(&cs2.call_node).is_some_and(|al| {
                                            al.iter().any(|a| a.1.trim() == fmt_arg)
                                        })
                                })
                            });
                        let is_tainted_buf = fn_mut_char_params_by_fn
                            .get(&fn_id)
                            .is_some_and(|ps| ps.contains(fmt_arg))
                            || (is_local_arr && !is_sanitized_local);
                        if is_tainted_buf {
                            let sp = s.node_span[cs.call_node as usize];
                            report.oob_findings += 1;
                            report.findings.push(
                                Finding::new(
                                    "CWE-134-FORMAT-STRING",
                                    format!(
                                        "Uncontrolled format string in `{}()`: non-literal mutable buffer `{}` passed directly as format argument",
                                        cname, fmt_arg
                                    ),
                                    file_uri.clone(),
                                    sp.start_byte,
                                    sp.len,
                                    NodeId(node_base + cs.call_node),
                                )
                                .with_confidence(Confidence::Must),
                            );
                        }
                    }
                }
                if let Some(div_pidxs) = summaries.div_params.get(skey) {
                    for &pidx in div_pidxs {
                        let arg_int = get_arg_int_at(pidx);
                        let arg_v = get_arg_sym_at(pidx).trim();
                        let is_lit_zero = arg_int == 0 || arg_v == "0";
                        let is_zero_var = !arg_v.is_empty()
                            && !is_lit_zero
                            && zero_assigned_vars.contains(arg_v);
                        if is_lit_zero || is_zero_var {
                            let cfg_n = lift_to_cfg(cs.call_node);
                            let zone_nz = !is_lit_zero
                                && zone_states.get(&cfg_n).is_some_and(|z| !z.interval_of(arg_v).contains(0));
                            if !zone_nz {
                                let sp = s.node_span[cs.call_node as usize];
                                report.div_zero_findings += 1;
                                report.findings.push(
                                    Finding::new(
                                        "CWE-369-DIV-ZERO",
                                        format!(
                                            "Interprocedural division by zero: passing zero value `{}` to divisor parameter #{} of `{}`",
                                            if arg_v.is_empty() { "0" } else { arg_v },
                                            pidx,
                                            cname
                                        ),
                                        file_uri.clone(),
                                        sp.start_byte,
                                        sp.len,
                                        NodeId(node_base + cs.call_node),
                                    )
                                    .with_confidence(if is_lit_zero { Confidence::Must } else { Confidence::May }),
                                );
                            }
                        }
                    }
                }
                // 1-CFA Call-Site Context Sensitivity: passing literal NULL/nullptr to an unconditionally dereferenced parameter
                if let Some(deref_pidxs) = summaries.deref_params.get(skey) {
                    for &pidx in deref_pidxs {
                        let arg_v = get_arg_sym_at(pidx).trim();
                        if matches!(arg_v, "NULL" | "nullptr") {
                            let sp = s.node_span[cs.call_node as usize];
                            report.null_deref_findings += 1;
                            report.findings.push(
                                Finding::new(
                                    "CWE-476-NULL-DEREF",
                                    format!(
                                        "Interprocedural NULL dereference: passing `{}` to unconditionally dereferenced parameter #{} of `{}`",
                                        arg_v, pidx, cname
                                    ),
                                    file_uri.clone(),
                                    sp.start_byte,
                                    sp.len,
                                    NodeId(node_base + cs.call_node),
                                )
                                .with_confidence(Confidence::Must),
                            );
                        }
                    }
                }

                // Variable-length buffer write check using sizeof() resolution + ZoneDomain + SMT Stage-2
                if let Some(bw) = lib_db.buffer_writes.get(cname) {
                    if let Some(sz_idx) = bw.size_arg {
                        let dst_v = get_arg_sym_at(bw.dst_arg);
                        let sz_v = get_arg_sym_at(sz_idx);
                        let sz_const = get_arg_int_at(sz_idx);
                        if let Some(&arr_sz) = array_sizes.get(dst_v) {
                            if sz_const == NO_INT_VAL && !sz_v.is_empty() {
                                if let Some(resolved_sz) = eval_sizeof_expr(sz_v, dst_v, &array_sizes) {
                                    if resolved_sz <= arr_sz {
                                        report.abstract_interp_suppressed += 1;
                                        continue;
                                    }
                                    let sp = s.node_span[cs.call_node as usize];
                                    report.z3_smt_verified += 1;
                                    report.oob_findings += 1;
                                    report.findings.push(
                                        Finding::new(
                                            "CWE-120-OOB",
                                            format!(
                                                "Buffer overflow in `{}`: sizeof expression `{}` ({} bytes) exceeds `{}` ({} bytes)",
                                                cname, sz_v, resolved_sz, dst_v, arr_sz
                                            ),
                                            file_uri.clone(),
                                            sp.start_byte,
                                            sp.len,
                                            NodeId(node_base + cs.call_node),
                                        )
                                        .with_confidence(Confidence::Must),
                                    );
                                    continue;
                                }
                                if v2_by_fn
                                    .get(&fn_id)
                                    .and_then(|fv| fv.oob_verdicts.get(&cs.call_node))
                                    == Some(&crate::v2_ai::V2Verdict::MustSafe)
                                {
                                    report.abstract_interp_suppressed += 1;
                                    continue;
                                }
                                let cfg_n = lift_to_cfg(cs.call_node);
                                if let Some(z) = zone_states.get(&cfg_n) {
                                    match z.check_lt_const(sz_v, arr_sz + 1) {
                                        Some(true) => {
                                            report.abstract_interp_suppressed += 1;
                                        }
                                        _ => {
                                            let iv = z.interval_of(sz_v);
                                            let has_concrete_bound =
                                                iv.lo > i64::MIN / 4 || iv.hi < i64::MAX / 4;
                                            if !has_concrete_bound {
                                                continue;
                                            }
                                            let mut rels = vec![RelConstraint::VarGtConst(sz_v.to_string(), arr_sz)];
                                            if iv.lo > i64::MIN / 4 {
                                                rels.push(RelConstraint::VarGeConst(sz_v.to_string(), iv.lo));
                                            }
                                            if iv.hi < i64::MAX / 4 {
                                                rels.push(RelConstraint::VarLeConst(sz_v.to_string(), iv.hi));
                                            }
                                            if check_path_feasible(&rels) != FeasibilityResult::Unsat {
                                                let sp = s.node_span[cs.call_node as usize];
                                                let conf = if iv.lo > arr_sz { Confidence::Must } else { Confidence::May };
                                                report.z3_smt_verified += 1;
                                                report.oob_findings += 1;
                                                report.findings.push(
                                                    Finding::new(
                                                        "CWE-120-OOB",
                                                        format!(
                                                            "Potential buffer overflow in `{}`: size `{}` (range [{}, {}]) may exceed fixed buffer `{}` ({} bytes)",
                                                            cname, sz_v, iv.lo, iv.hi, dst_v, arr_sz
                                                        ),
                                                        file_uri.clone(),
                                                        sp.start_byte,
                                                        sp.len,
                                                        NodeId(node_base + cs.call_node),
                                                    )
                                                    .with_confidence(conf),
                                                );
                                            } else {
                                                report.abstract_interp_suppressed += 1;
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

        for &idx in &indices {
            let gm = &s.guard_metas[idx];
            let v = s.symbol_str(gm.var_sym);
            let sp = s.node_span[gm.node_id as usize];
            let gnid = NodeId(node_base + gm.node_id);

            match gm.kind {
                1 => {
                    // Pointer arithmetic fixed-array OOB check: `*(buf + idx)` with Zone + Z3.
                    // Note: GuardMeta kind=1 with is_guarded==1 is a BoundsGuard (`if (x < N)`), not a deref.
                    if gm.is_guarded == 0 && !v.is_empty() {
                        if let Some(&arr_sz) = array_sizes.get(v) {
                            let idx_sym = s.symbol_str(gm.aux_sym);
                            let cfg_n = lift_to_cfg(gm.node_id);
                            if gm.const_val != NO_INT_VAL {
                                if gm.const_val < 0 || gm.const_val >= arr_sz {
                                    report.oob_findings += 1;
                                    report.findings.push(
                                        Finding::new(
                                            "CWE-119-OOB",
                                            format!(
                                                "Pointer arithmetic out-of-bounds access `*({} + {})` on buffer of size {}",
                                                v, gm.const_val, arr_sz
                                            ),
                                            file_uri.clone(),
                                            sp.start_byte,
                                            sp.len,
                                            gnid,
                                        )
                                        .with_confidence(Confidence::Must),
                                    );
                                }
                            } else if !idx_sym.is_empty() {
                                let iv = zone_states
                                    .get(&cfg_n)
                                    .map(|z| z.interval_of(idx_sym));
                                let proven_safe = iv.is_some_and(|i| i.lo >= 0 && i.hi < arr_sz);
                                let proven_oob = iv.is_some_and(|i| i.lo >= arr_sz);
                                if proven_safe {
                                    report.abstract_interp_suppressed += 1;
                                    report.z3_smt_verified += 1;
                                } else if proven_oob {
                                    report.oob_findings += 1;
                                    report.findings.push(
                                        Finding::new(
                                            "CWE-119-OOB",
                                            format!(
                                                "Pointer arithmetic out-of-bounds access `*({} + {})` exceeds buffer size {}",
                                                v, idx_sym, arr_sz
                                            ),
                                            file_uri.clone(),
                                            sp.start_byte,
                                            sp.len,
                                            gnid,
                                        )
                                        .with_confidence(Confidence::Must),
                                    );
                                }
                            }
                        }
                    }
                }
                9 => {
                    // Modern C++ Lifetime: Lambda capturing local variable by reference returned from function
                    if !v.is_empty() {
                        report.uaf_double_free_findings += 1;
                        report.findings.push(
                            Finding::new(
                                "CWE-416-DANGLING-CAPTURE",
                                format!(
                                    "Dangling lambda reference capture: returned lambda captures local variable `{}` by reference",
                                    v
                                ),
                                file_uri.clone(),
                                sp.start_byte,
                                sp.len,
                                gnid,
                            )
                            .with_confidence(Confidence::Must),
                        );
                    }
                }
                14 => {
                    // Uninitialized local scalar/pointer read (CWE-457-UNINIT-VAR) verified via Disjunctive Z3 Path-Splitting
                    if !v.is_empty()
                        && !addr_passed_vars.contains(v)
                        && !reported_uninit_vars.contains(v)
                    {
                        if let Some(&decl_cfg) = uninit_decl_cfg_by_var.get(v) {
                            let read_cfg = lift_to_cfg(gm.node_id);
                            let init_earlier_in_stmt = cfg_reassign_min_byte
                                .get(&(read_cfg, v))
                                .is_some_and(|&wb| wb <= sp.start_byte);
                            let has_switch = ast_children.get(&fn_id).is_some_and(|_| {
                                cfg_adj.keys().any(|&cn| {
                                    (cn as usize) < n && s.node_kind[cn as usize] == NodeKind::SwitchStmt.as_u8()
                                })
                            });
                            if !has_switch
                                && !init_earlier_in_stmt
                                && read_cfg != decl_cfg
                                && disjunctive_null_path_feasible(
                                    decl_cfg,
                                    read_cfg,
                                    v,
                                    &cfg_adj,
                                    &reverse_cfg,
                                    fn_conds,
                                    &cfg_reassigns,
                                    &ast_parent,
                                    fn_id,
                                    s,
                                )
                            {
                                if reported_uninit_vars.insert(v) {
                                    report.z3_smt_verified += 1;
                                    report.findings.push(
                                        Finding::new(
                                            "CWE-457-UNINIT-VAR",
                                            format!(
                                                "Path-sensitive use of uninitialized local variable `{}` (Z3-feasible path from declaration avoids initialization)",
                                                v
                                            ),
                                            file_uri.clone(),
                                            sp.start_byte,
                                            sp.len,
                                            gnid,
                                        )
                                        .with_confidence(Confidence::Must),
                                    );
                                }
                            } else if read_cfg != decl_cfg {
                                report.z3_smt_verified += 1;
                                report.guarded_false_positives_suppressed += 1;
                            }
                        }
                    }
                }
                12 => {
                    // Modern C++ Lifetime: std::string_view / std::span bound to temporary object
                    if !v.is_empty() {
                        let rhs_txt = s.symbol_str(gm.aux_sym);
                        report.uaf_double_free_findings += 1;
                        report.findings.push(
                            Finding::new(
                                "CWE-416-DANGLING-VIEW",
                                format!(
                                    "Dangling view `{}` initialized from temporary `{}` whose lifetime ends at the full-expression",
                                    v, rhs_txt
                                ),
                                file_uri.clone(),
                                sp.start_byte,
                                sp.len,
                                gnid,
                            )
                            .with_confidence(Confidence::Must),
                        );
                    }
                }
                6 => {
                    // Constant MemCopySize OOB check with Stage-2 feasibility check
                    if gm.const_val != NO_INT_VAL && gm.const_val > 0 {
                        if let Some(&arr_sz) = array_sizes.get(v) {
                            let rels = [
                                RelConstraint::VarEqConst("copy_sz".to_string(), gm.const_val),
                                RelConstraint::VarGtConst("copy_sz".to_string(), arr_sz),
                            ];
                            if gm.const_val > arr_sz && check_path_feasible(&rels) != FeasibilityResult::Unsat {
                                report.z3_smt_verified += 1;
                                report.oob_findings += 1;
                                report.findings.push(
                                    Finding::new(
                                        "CWE-120-OOB",
                                        format!(
                                            "Buffer overflow: write of {} bytes into fixed buffer `{}` of {} bytes",
                                            gm.const_val, v, arr_sz
                                        ),
                                        file_uri.clone(),
                                        sp.start_byte,
                                        sp.len,
                                        gnid,
                                    )
                                    .with_confidence(Confidence::Must),
                                );
                            }
                        }
                    }
                }
                4 => {
                    if !v.is_empty() {
                        if gm.const_val == 2 {
                            moved_from_nodes.insert(gm.node_id);
                        } else if let Some(ak) = alloc_kind_by_fn.get(&fn_id).and_then(|m| m.get(v).copied()) {
                            let aux = if gm.aux_sym != u32::MAX {
                                s.symbol_str(gm.aux_sym)
                            } else {
                                ""
                            };
                            let dealloc_kind: Option<u8> = if gm.const_val == 1 || aux == "delete[]" {
                                Some(2) // delete[]
                            } else if aux == "delete" {
                                Some(1) // scalar delete
                            } else if aux == "free" {
                                Some(0) // C free()
                            } else {
                                None
                            };
                            if let Some(dk) = dealloc_kind {
                                if ak != dk && reported_mismatch.insert((gm.node_id, v)) {
                                    let ak_str = match ak { 0 => "malloc/calloc", 1 => "new", _ => "new[]" };
                                    let dk_str = match dk { 0 => "free()", 1 => "delete", _ => "delete[]" };
                                    report.uaf_double_free_findings += 1;
                                    report.findings.push(
                                        Finding::new(
                                            "CWE-762-MISMATCHED-DEALLOC",
                                            format!(
                                                "Mismatched memory management on `{}`: allocated with `{}` but freed with `{}`",
                                                v, ak_str, dk_str
                                            ),
                                            file_uri.clone(),
                                            sp.start_byte,
                                            sp.len,
                                            gnid,
                                        )
                                        .with_confidence(Confidence::Must),
                                    );
                                }
                            }
                        }
                        let entry = cfg_frees.entry(lift_to_cfg(gm.node_id)).or_default();
                        if !entry.iter().any(|&(ev, enid)| ev == v && enid == gm.node_id) {
                            entry.push((v, gm.node_id));
                        }
                    }
                }
                7 => {
                    if !v.is_empty() {
                        cfg_reassigns.entry(lift_to_cfg(gm.node_id)).or_default().push(v);
                        if gm.const_val == 0 {
                            zero_assigned_vars.insert(v);
                        } else {
                            zero_assigned_vars.remove(v);
                        }
                        if gm.const_val == 1 {
                            nonnull_reassigned_vars.insert(v);
                            cfg_nonnull_reassigns.entry(lift_to_cfg(gm.node_id)).or_default().push(v);
                        } else if gm.const_val == 2 {
                            nonnull_reassigned_vars.remove(v);
                            local_heap_vars.insert(v);
                            heap_alloc_cfgs_by_var.entry(v).or_default().push(lift_to_cfg(gm.node_id));
                        } else {
                            nonnull_reassigned_vars.remove(v);
                        }
                    }
                }
                2 => {
                    if !v.is_empty() {
                        cfg_derefs
                            .entry(lift_to_cfg(gm.node_id))
                            .or_default()
                            .push((v, gm.node_id, gm.is_guarded));
                        let scoped_v_key = scoped_var_by_fn
                            .get(&(fn_id, v))
                            .map(|sc| sc.to_string())
                            .or_else(|| {
                                if !scoped_fn_name.is_empty() && !v.contains("::") {
                                    Some(format!("{}::{}", scoped_fn_name, v))
                                } else {
                                    None
                                }
                            });
                        let v_root = v.split(&['.', '['][..]).next().unwrap_or(v);
                        let is_fn_param = fn_params_by_fn
                            .get(&fn_id)
                            .is_some_and(|ps| ps.contains(&v) || ps.contains(&v_root));
                        // 1-CFA Heap-Null Isolation: never pollute callee parameters or unscoped array/field
                        // expressions (e.g. `args[arg]`, `argv[i]`) from unrelated functions' Andersen heap points-to sets.
                        let pts_has_heap = !is_fn_param
                            && scoped_v_key
                                .as_deref()
                                .and_then(|k| andersen.pts.get(k))
                                .is_some_and(|set| set.iter().any(|t| t.starts_with("heap@")));
                        let is_nullable_after_assign = local_nullable_assign_byte
                            .get(v)
                            .is_some_and(|&ab| {
                                if sp.start_byte <= ab {
                                    return false;
                                }
                                // Suppress if `v` is passed to a validator call inside an `IfStmt` between assign and deref
                                let validated_between = calls_by_fn.get(&fn_id).is_some_and(|cidxs| {
                                    cidxs.iter().any(|&ci| {
                                        let cs2 = &s.call_sites[ci];
                                        let csp = s.node_span[cs2.call_node as usize].start_byte;
                                        if csp <= ab || csp >= sp.start_byte {
                                            return false;
                                        }
                                        let arg_uses_v = call_args_by_call
                                            .get(&cs2.call_node)
                                            .is_some_and(|al| al.iter().any(|a| a.1.trim() == v))
                                            || s.symbol_str(cs2.arg0_sym).trim() == v
                                            || s.symbol_str(cs2.arg1_sym).trim() == v
                                            || s.symbol_str(cs2.arg2_sym).trim() == v;
                                        if !arg_uses_v {
                                            return false;
                                        }
                                        let mut cur = cs2.call_node;
                                        for _ in 0..16 {
                                            let p = ast_parent[cur as usize];
                                            if p == u32::MAX || p == fn_id {
                                                break;
                                            }
                                            if s.node_kind[p as usize] == NodeKind::IfStmt.as_u8() {
                                                return true;
                                            }
                                            cur = p;
                                        }
                                        false
                                    })
                                });
                                !validated_between
                            });
                        let is_heap_ptr = (local_heap_vars.contains(v) || pts_has_heap || is_nullable_after_assign)
                            && !raii_managed_vars.contains(v)
                            && !nonnull_reassigned_vars.contains(v);
                        // STL Container Iterator/Reference Invalidation (CWE-416-ITERATOR-INVAL)
                        if let Some(&(cname, bind_cfg, _bind_nid)) = iter_binds.get(v) {
                            if let Some(muts) = container_muts.get(cname) {
                                let use_cfg = lift_to_cfg(gm.node_id);
                                let use_byte = sp.start_byte;
                                for &(mut_cfg, mut_nid, mname) in muts {
                                    let mut_byte = s.node_span[mut_nid as usize].start_byte;
                                    let bind_byte = s.node_span[_bind_nid as usize].start_byte;
                                    if mut_byte > bind_byte && use_byte > mut_byte {
                                        // Check CFG reachability from mut_cfg -> use_cfg without intervening reassign of `v`
                                        let mut q = VecDeque::new();
                                        let mut seen = FxHashSet::default();
                                        if let Some(succs) = cfg_adj.get(&mut_cfg) {
                                            for &w in succs {
                                                if seen.insert(w) {
                                                    q.push_back(w);
                                                }
                                            }
                                        }
                                        let mut reached = false;
                                        let mut steps = 0usize;
                                        while let Some(cur) = q.pop_front() {
                                            steps += 1;
                                            if crate::budget::exceeded(crate::budget::Pass::Path1, steps, 512) {
                                                break;
                                            }
                                            if cur == use_cfg {
                                                reached = true;
                                                break;
                                            }
                                            if cur == bind_cfg
                                                || cfg_reassigns
                                                    .get(&cur)
                                                    .is_some_and(|vs| vs.contains(&v))
                                            {
                                                continue;
                                            }
                                            if let Some(succs) = cfg_adj.get(&cur) {
                                                for &w in succs {
                                                    if seen.insert(w) {
                                                        q.push_back(w);
                                                    }
                                                }
                                            }
                                        }
                                        // Also handle same-statement reassignment like `it = v.erase(it);`
                                        let same_stmt_reassign = cfg_reassigns
                                            .get(&mut_cfg)
                                            .is_some_and(|vs| vs.contains(&v));
                                        if reached
                                            && !same_stmt_reassign
                                            && reported_null_deref_vars.insert(v)
                                        {
                                            report.uaf_double_free_findings += 1;
                                            report.findings.push(
                                                Finding::new(
                                                    "CWE-416-ITERATOR-INVAL",
                                                    format!(
                                                        "Use of invalidated iterator/reference `{}` after reallocating container mutation `{}.{}()`",
                                                        v, cname, mname
                                                    ),
                                                    file_uri.clone(),
                                                    sp.start_byte,
                                                    sp.len,
                                                    gnid,
                                                )
                                                .with_confidence(Confidence::Must),
                                            );
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        // V2 Reduced-Product Abstract Interpretation MustBug NULL dereference check
                        let v2_null_verdict = v2_by_fn.get(&fn_id).and_then(|fv| {
                            let mut cur = gm.node_id;
                            for _ in 0..4 {
                                if let Some(&vd) = fv.null_verdicts.get(&cur) {
                                    return Some(vd);
                                }
                                let par = ast_parent.get(cur as usize).copied().unwrap_or(u32::MAX);
                                if par == u32::MAX || par == fn_id {
                                    break;
                                }
                                cur = par;
                            }
                            None
                        });
                        if v2_null_verdict == Some(crate::v2_ai::V2Verdict::MustSafe) {
                            report.guarded_false_positives_suppressed += 1;
                            report.abstract_interp_suppressed += 1;
                            continue;
                        }
                        if v2_null_verdict == Some(crate::v2_ai::V2Verdict::MustBug)
                            && reported_null_deref_vars.insert(v)
                        {
                            report.null_deref_findings += 1;
                            report.findings.push(
                                Finding::new(
                                    "CWE-476-NULL-DEREF",
                                    format!(
                                        "Proven NULL dereference of `{}` (V2 reduced-product abstract interpretation)",
                                        v
                                    ),
                                    file_uri.clone(),
                                    sp.start_byte,
                                    sp.len,
                                    gnid,
                                )
                                .with_confidence(Confidence::Must),
                            );
                            continue;
                        }
                        // Disjunctive Path-Splitting Correlated Branch NULL Check for explicit `nullptr`/`NULL`-initialized pointers
                        if !is_heap_ptr
                            && gm.is_guarded == 0
                            && !addr_passed_vars.contains(v)
                            && !fn_conds.is_empty()
                        {
                            if let Some(null_cfgs) = null_init_cfg_by_var.get(v) {
                                let deref_cfg = lift_to_cfg(gm.node_id);
                                let mut any_other = false;
                                let mut any_feasible = false;
                                for &null_cfg in null_cfgs {
                                    if deref_cfg != null_cfg {
                                        any_other = true;
                                        if disjunctive_null_path_feasible(
                                            null_cfg,
                                            deref_cfg,
                                            v,
                                            &cfg_adj,
                                            &reverse_cfg,
                                            fn_conds,
                                            &cfg_reassigns,
                                            &ast_parent,
                                            fn_id,
                                            s,
                                        ) {
                                            any_feasible = true;
                                            break;
                                        }
                                    }
                                }
                                if any_feasible {
                                    if reported_null_deref_vars.insert(v) {
                                        report.null_deref_findings += 1;
                                        report.z3_smt_verified += 1;
                                        report.findings.push(
                                            Finding::new(
                                                "CWE-476-NULL-DEREF",
                                                format!(
                                                    "Path-sensitive NULL dereference of `{}`: Z3-feasible branch path from NULL assignment reaches dereference without non-null assignment",
                                                    v
                                                ),
                                                file_uri.clone(),
                                                sp.start_byte,
                                                sp.len,
                                                gnid,
                                            )
                                            .with_confidence(Confidence::Must),
                                        );
                                    }
                                } else if any_other {
                                    report.z3_smt_verified += 1;
                                    report.guarded_false_positives_suppressed += 1;
                                }
                            }
                        }
                        if is_heap_ptr {
                            let cfg_n = lift_to_cfg(gm.node_id);
                            let zone_nonnull = zone_states.get(&cfg_n).is_some_and(|z| {
                                let iv = z.interval_of(v);
                                if !iv.contains(0) {
                                    let mut rels = vec![RelConstraint::VarEqConst(v.to_string(), 0)];
                                    if iv.lo > i64::MIN / 4 {
                                        rels.push(RelConstraint::VarGeConst(v.to_string(), iv.lo));
                                    }
                                    if iv.hi < i64::MAX / 4 {
                                        rels.push(RelConstraint::VarLeConst(v.to_string(), iv.hi));
                                    }
                                    check_path_feasible(&rels) == FeasibilityResult::Unsat
                                } else {
                                    false
                                }
                            });
                            let correlated_ret_safe = correlated_out_guards
                                .get(v)
                                .is_some_and(|&(rc_var, zero_is_ok)| {
                                    zone_states.get(&cfg_n).is_some_and(|z| {
                                        let iv = z.interval_of(rc_var);
                                        if zero_is_ok {
                                            iv.lo == 0 && iv.hi == 0
                                        } else {
                                            !iv.contains(0)
                                        }
                                    })
                                });
                            // Step 3: Bounded Exploded Graph + Z3 path-sensitive check for heap-allocated pointers
                            // (handles lazy-init `if (!p) { p = alloc(); if (!p) return; } *p;` & correlated flag branches).
                            let exploded_proven_nonnull = if gm.is_guarded == 0
                                && !zone_nonnull
                                && !correlated_ret_safe
                                && !fn_conds.is_empty()
                            {
                                if let Some(alloc_cfgs) = heap_alloc_cfgs_by_var.get(v) {
                                    !alloc_cfgs.is_empty()
                                        && alloc_cfgs.iter().all(|&acfg| {
                                            if acfg == cfg_n {
                                                // Self-reassignment `p = alloc(..., p->field)`: arguments are sequenced strictly before the call returns and overwrites `p`.
                                                let same_cfg_calls = heap_alloc_calls_by_var
                                                    .get(v)
                                                    .map(|cs_list| cs_list.iter().filter(|&&(c, _)| c == cfg_n).map(|&(_, cn)| cn).collect::<Vec<_>>())
                                                    .unwrap_or_default();
                                                !same_cfg_calls.is_empty() && same_cfg_calls.iter().all(|&cn| {
                                                    let mut cur = gm.node_id;
                                                    let mut is_inside_call = false;
                                                    for _ in 0..16 {
                                                        let par = ast_parent.get(cur as usize).copied().unwrap_or(u32::MAX);
                                                        if par == u32::MAX { break; }
                                                        if par == cn { is_inside_call = true; break; }
                                                        cur = par;
                                                    }
                                                    is_inside_call
                                                })
                                            } else {
                                                !heap_null_path_feasible(
                                                    acfg,
                                                    cfg_n,
                                                    v,
                                                    &cfg_adj,
                                                    fn_conds,
                                                    &cfg_nonnull_reassigns,
                                                    s,
                                                )
                                            }
                                        })
                                } else {
                                    false
                                }
                            } else {
                                false
                            };
                            let v2_null_safe = v2_by_fn
                                .get(&fn_id)
                                .and_then(|fv| {
                                    fv.null_verdicts.get(&gm.node_id).copied().or_else(|| {
                                        let par = ast_parent.get(gm.node_id as usize).copied().unwrap_or(u32::MAX);
                                        if par != u32::MAX { fv.null_verdicts.get(&par).copied() } else { None }
                                    })
                                })
                                == Some(crate::v2_ai::V2Verdict::MustSafe);
                            if gm.is_guarded == 1 || zone_nonnull || correlated_ret_safe || exploded_proven_nonnull || v2_null_safe {
                                report.guarded_false_positives_suppressed += 1;
                                if zone_nonnull || correlated_ret_safe || exploded_proven_nonnull || v2_null_safe {
                                    report.z3_smt_verified += 1;
                                    report.abstract_interp_suppressed += 1;
                                }
                            } else if reported_null_deref_vars.insert(v) {
                                report.null_deref_findings += 1;
                                report.findings.push(
                                    Finding::new(
                                        "CWE-476-NULL-DEREF",
                                        format!(
                                            "Unguarded dereference of heap-allocated pointer `{}` without dominating NULL check",
                                            v
                                        ),
                                        file_uri.clone(),
                                        sp.start_byte,
                                        sp.len,
                                        gnid,
                                    )
                                    .with_confidence(Confidence::May),
                                );
                            }
                        }
                    }
                }
                3 => {
                    if gm.const_val == 0 {
                        report.div_zero_findings += 1;
                        report.findings.push(
                            Finding::new(
                                "CWE-369-DIV-ZERO",
                                "Division by constant zero",
                                file_uri.clone(),
                                sp.start_byte,
                                sp.len,
                                gnid,
                            )
                            .with_confidence(Confidence::Must),
                        );
                    } else if gm.const_val == NO_INT_VAL && !v.is_empty() {
                        if v.contains("sizeof") || (is_const_nonzero_divisor(v) && !zero_assigned_vars.contains(v)) {
                            report.guarded_false_positives_suppressed += 1;
                            continue;
                        }
                        // Interprocedural `nonzero_params` & `returns_nonzero` check:
                        // Suppress if `v` is a parameter whose callers all pass statically non-zero values,
                        // or `v` is directly returned by a `returns_nonzero` callee (and never assigned 0).
                        let fn_name_cur = s.symbol_str(s.node_sym[fn_id as usize].0);
                        let is_interproc_nonzero_param = !zero_assigned_vars.contains(v)
                            && summaries.nonzero_params.get(fn_name_cur).is_some_and(|pidxs| {
                                fn_params_by_fn.get(&fn_id).is_some_and(|params| {
                                    params.iter().enumerate().any(|(i, &p)| p == v && pidxs.contains(&i))
                                })
                            });
                        let is_interproc_nonzero_call = v
                            .split_once('(')
                            .is_some_and(|(cname, _)| summaries.returns_nonzero.contains(cname.trim()));
                        let inv_key = if gm.aux_sym != u32::MAX {
                            s.symbol_str(gm.aux_sym)
                        } else {
                            ""
                        };
                        let is_whole_prog_nonzero_inv = !inv_key.is_empty()
                            && !zero_assigned_vars.contains(v)
                            && summaries.nonzero_invariants.contains(inv_key);
                        let v2_div_verdict = v2_by_fn
                            .get(&fn_id)
                            .and_then(|fv| {
                                fv.div_verdicts.get(&gm.node_id).copied().or_else(|| {
                                    let par = ast_parent.get(gm.node_id as usize).copied().unwrap_or(u32::MAX);
                                    if par != u32::MAX { fv.div_verdicts.get(&par).copied() } else { None }
                                })
                            });
                        let v2_div_narrow_reason = v2_by_fn
                            .get(&fn_id)
                            .and_then(|fv| {
                                fv.div_narrow_reasons.get(&gm.node_id).cloned().or_else(|| {
                                    let par = ast_parent.get(gm.node_id as usize).copied().unwrap_or(u32::MAX);
                                    if par != u32::MAX { fv.div_narrow_reasons.get(&par).cloned() } else { None }
                                })
                            });
                        if v2_div_verdict == Some(crate::v2_ai::V2Verdict::MustSafe) {
                            report.guarded_false_positives_suppressed += 1;
                            report.abstract_interp_suppressed += 1;
                            continue;
                        }
                        if v2_div_verdict == Some(crate::v2_ai::V2Verdict::MustBug) {
                            report.div_zero_findings += 1;
                            report.findings.push(
                                Finding::new(
                                    "CWE-369-DIV-ZERO",
                                    format!("Division by proven zero `{}` (V2 abstract interpretation)", v),
                                    file_uri.clone(),
                                    sp.start_byte,
                                    sp.len,
                                    gnid,
                                )
                                .with_confidence(Confidence::Must),
                            );
                            continue;
                        }
                        if is_interproc_nonzero_param || is_interproc_nonzero_call || is_whole_prog_nonzero_inv {
                            report.guarded_false_positives_suppressed += 1;
                            continue;
                        }
                        let zone_ref = zone_states.get(&lift_to_cfg(gm.node_id));
                        let bv_or_nonzero_safe = v.split_once('|').is_some_and(|(lv, rv)| {
                            let l = lv.trim().trim_matches(|c| c == '(' || c == ')').trim();
                            let r = rv.trim().trim_matches(|c| c == '(' || c == ')').trim();
                            let parse_nz = |t: &str| -> Option<u64> {
                                let val = if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                                    u64::from_str_radix(h, 16).ok()?
                                } else {
                                    t.parse::<u64>().ok()?
                                };
                                (val != 0).then_some(val)
                            };
                            if let Some(mask) = parse_nz(r) {
                                check_bv_path_feasible(
                                    &[BvConstraint::OrConstEq("__div".to_string(), l.to_string(), mask), BvConstraint::EqConst("__div".to_string(), 0)],
                                    32,
                                ) == FeasibilityResult::Unsat
                            } else if let Some(mask) = parse_nz(l) {
                                check_bv_path_feasible(
                                    &[BvConstraint::OrConstEq("__div".to_string(), r.to_string(), mask), BvConstraint::EqConst("__div".to_string(), 0)],
                                    32,
                                ) == FeasibilityResult::Unsat
                            } else {
                                false
                            }
                        });
                        if bv_or_nonzero_safe {
                            report.guarded_false_positives_suppressed += 1;
                            report.z3_smt_verified += 1;
                            continue;
                        }
                        let bitmask_safe = infer_bitmask_or_shift_bounds(v).is_some_and(|(lo, hi)| {
                            let rels = [
                                RelConstraint::VarGeConst(v.to_string(), lo),
                                RelConstraint::VarLeConst(v.to_string(), hi),
                                RelConstraint::VarEqConst(v.to_string(), 0),
                            ];
                            check_path_feasible(&rels) == FeasibilityResult::Unsat
                        });
                        let zone_smt_safe = zone_ref.is_some_and(|z| {
                            let iv = z.interval_of(v);
                            if !iv.contains(0) {
                                let mut rels = vec![RelConstraint::VarEqConst(v.to_string(), 0)];
                                if iv.lo > i64::MIN / 4 {
                                    rels.push(RelConstraint::VarGeConst(v.to_string(), iv.lo));
                                }
                                if iv.hi < i64::MAX / 4 {
                                    rels.push(RelConstraint::VarLeConst(v.to_string(), iv.hi));
                                }
                                check_path_feasible(&rels) == FeasibilityResult::Unsat
                            } else {
                                false
                            }
                        });
                        let static_param_nonzero = (s.node_flags[fn_id as usize] & NodeFlags::IS_STATIC) != 0
                            && fn_params_by_fn.get(&fn_id).and_then(|ps| {
                                ps.iter().position(|&p| p == v)
                            }).is_some_and(|pidx| {
                                let fn_name = s.symbol_str(s.node_sym[fn_id as usize].0);
                                let short_fn = fn_name.rsplit("::").next().unwrap_or(fn_name);
                                let callers = calls_by_callee.get(fn_name).or_else(|| calls_by_callee.get(short_fn));
                                callers.is_some_and(|cidxs| {
                                    !cidxs.is_empty() && cidxs.iter().all(|&ci| {
                                        let cs = &s.call_sites[ci];
                                        let (asym, aint) = if let Some(list) = call_args_by_call.get(&cs.call_node) {
                                            list.iter()
                                                .find(|a| a.0 as usize == pidx)
                                                .map(|a| (a.1, a.2))
                                                .unwrap_or_else(|| match pidx {
                                                    0 => (s.symbol_str(cs.arg0_sym), cs.arg0_int),
                                                    1 => (s.symbol_str(cs.arg1_sym), cs.arg1_int),
                                                    2 => (s.symbol_str(cs.arg2_sym), cs.arg2_int),
                                                    _ => ("", NO_INT_VAL),
                                                })
                                        } else {
                                            match pidx {
                                                0 => (s.symbol_str(cs.arg0_sym), cs.arg0_int),
                                                1 => (s.symbol_str(cs.arg1_sym), cs.arg1_int),
                                                2 => (s.symbol_str(cs.arg2_sym), cs.arg2_int),
                                                _ => ("", NO_INT_VAL),
                                            }
                                        };
                                        (aint != NO_INT_VAL && aint != 0) || asym.contains("sizeof")
                                    })
                                })
                            });
                        let zone_safe = zone_smt_safe || bitmask_safe || is_sum_positive_in_zone(v, zone_ref);
                        let validated_nonzero_by_call = calls_by_fn.get(&fn_id).is_some_and(|cidxs| {
                            cidxs.iter().any(|&ci| {
                                let cs2 = &s.call_sites[ci];
                                let csp = s.node_span[cs2.call_node as usize].start_byte;
                                if csp >= sp.start_byte { return false; }
                                let cn2 = s.symbol_str(cs2.callee_sym);
                                let Some(vpidxs) = summaries.validates_nonzero_param.get(cn2) else { return false; };
                                let passes_v = vpidxs.iter().any(|&pidx| {
                                    call_args_by_call
                                        .get(&cs2.call_node)
                                        .and_then(|al| al.iter().find(|a| a.0 as usize == pidx))
                                        .map(|a| a.1.trim() == v)
                                        .unwrap_or_else(|| match pidx {
                                            0 => s.symbol_str(cs2.arg0_sym).trim() == v,
                                            1 => s.symbol_str(cs2.arg1_sym).trim() == v,
                                            2 => s.symbol_str(cs2.arg2_sym).trim() == v,
                                            _ => false,
                                        })
                                });
                                if !passes_v { return false; }
                                let mut cur = cs2.call_node;
                                for _ in 0..16 {
                                    let p = ast_parent[cur as usize];
                                    if p == u32::MAX || p == fn_id { break; }
                                    if s.node_kind[p as usize] == NodeKind::IfStmt.as_u8() { return true; }
                                    cur = p;
                                }
                                false
                            })
                        });
                        let legacy_guarded = v2_div_verdict.is_none() && gm.is_guarded == 1;
                        let eff_zone_safe = v2_div_verdict.is_none() && zone_safe;
                        if legacy_guarded || eff_zone_safe || static_param_nonzero || validated_nonzero_by_call {
                            report.guarded_false_positives_suppressed += 1;
                            if zone_safe {
                                report.abstract_interp_suppressed += 1;
                            }
                            if zone_smt_safe || bitmask_safe {
                                report.z3_smt_verified += 1;
                            }
                        } else if reported_div_zero_vars.insert(v) {
                            let v2_has_zero_evidence = v2_by_fn
                                .get(&fn_id)
                                .is_some_and(|fv| {
                                    fv.div_zero_evidence.contains(&gm.node_id)
                                        || ast_parent
                                            .get(gm.node_id as usize)
                                            .copied()
                                            .is_some_and(|par| par != u32::MAX && fv.div_zero_evidence.contains(&par))
                                });
                            let has_zero_evidence = v2_has_zero_evidence
                                || zero_assigned_vars.contains(v)
                                || fn_conds.iter().any(|c| {
                                    s.symbol_str(c.lhs_sym).trim() == v
                                        && (c.const_val == 0
                                            || (c.op == 5
                                                && c.const_val != 0
                                                && c.const_val != NO_INT_VAL
                                                && (c.branch_node as usize) < n
                                                && s.node_kind[c.branch_node as usize] == NodeKind::SwitchStmt.as_u8()
                                                && !fn_conds.iter().any(|c2| {
                                                    c2.branch_node == c.branch_node
                                                        && c2.op == 5
                                                        && c2.const_val == 0
                                                        && s.symbol_str(c2.lhs_sym).trim() == v
                                                })))
                                })
                                || v.replace("->", "").contains('-')
                                || zone_ref.is_some_and(|z| {
                                    let iv = z.interval_of(v);
                                    let non_trivial_hi = iv.hi < i64::MAX / 4
                                        && iv.hi != i32::MAX as i64
                                        && iv.hi != u32::MAX as i64;
                                    let non_trivial_lo = iv.lo > i64::MIN / 4
                                        && iv.lo != i32::MIN as i64;
                                    (iv.lo == 0 && non_trivial_hi)
                                        || (iv.lo < 0 && non_trivial_lo && iv.hi >= 0)
                                });
                            let conf = if has_zero_evidence {
                                Confidence::May
                            } else {
                                Confidence::Low
                            };
                            let div_msg = if let Some(ref nr) = v2_div_narrow_reason {
                                format!(
                                    "Unguarded division/modulo by `{}` without dominating zero/bounds check ({})",
                                    v, nr
                                )
                            } else {
                                format!(
                                    "Unguarded division/modulo by `{}` without dominating zero/bounds check",
                                    v
                                )
                            };
                            report.div_zero_findings += 1;
                            report.findings.push(
                                Finding::new(
                                    "CWE-369-DIV-ZERO",
                                    div_msg,
                                    file_uri.clone(),
                                    sp.start_byte,
                                    sp.len,
                                    gnid,
                                )
                                .with_confidence(conf),
                            );
                        }
                    }
                }
                _ => {}
            }
        }

        // NULL Function Pointer Call check (`CWE-476-NULL-FN-CALL`):
        // If an indirect call target `fp` is explicitly NULL-checked on a sibling false branch or strictly after the call
        // without a dominating NonNull check, early-exit guard, or intervening reassignment, flag potential NULL fn-ptr call.
        if !fn_conds.is_empty() {
            if let Some(cidxs) = calls_by_fn.get(&fn_id) {
                let mut reported_null_fn_calls: FxHashSet<(u32, &str)> = FxHashSet::default();
                // Index GuardMeta(kind == 0) NullCheck markers by branch node for short-circuit condition detection
                let mut branch_null_guards: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
                for &gi in &indices {
                    let gm = &s.guard_metas[gi];
                    if gm.kind == 0 {
                        let v = s.symbol_str(gm.var_sym).trim();
                        if !v.is_empty() {
                            branch_null_guards.entry(gm.node_id).or_default().push(v);
                        }
                    }
                }
                let is_ast_descendant = |node: u32, anc: u32| -> bool {
                    let mut cur = node;
                    for _ in 0..32 {
                        let par = ast_parent.get(cur as usize).copied().unwrap_or(u32::MAX);
                        if par == u32::MAX {
                            return false;
                        }
                        if par == anc {
                            return true;
                        }
                        cur = par;
                    }
                    false
                };
                let is_terminating_node = |nid: u32| -> bool {
                    let k = s.node_kind.get(nid as usize).copied().unwrap_or(0);
                    if k == NodeKind::ReturnStmt.as_u8() {
                        return true;
                    }
                    let sym = s.node_sym.get(nid as usize).map(|id| s.symbol_str(id.0)).unwrap_or("");
                    matches!(sym, "return" | "break" | "continue" | "goto" | "throw")
                };
                let has_terminator_under = |branch_nid: u32, before_byte: u32| -> bool {
                    let b_sp = s.node_span[branch_nid as usize];
                    for cand in 0..n {
                        if is_terminating_node(cand as u32) {
                            let sp = s.node_span[cand];
                            if sp.start_byte >= b_sp.start_byte
                                && sp.start_byte < before_byte
                                && is_ast_descendant(cand as u32, branch_nid)
                            {
                                return true;
                            }
                        }
                    }
                    false
                };
                for &ci in cidxs {
                    let cs = &s.call_sites[ci];
                    if cs.is_indirect == 0 {
                        continue;
                    }
                    let raw_callee = s.symbol_str(cs.callee_sym).trim();
                    if raw_callee.contains("::") {
                        continue;
                    }
                    let callee = raw_callee
                        .trim_start_matches('*')
                        .trim_matches(|c| c == '(' || c == ')')
                        .trim();
                    if callee.is_empty() {
                        continue;
                    }
                    let callee_field = callee
                        .rsplit("::")
                        .next()
                        .unwrap_or(callee)
                        .rsplit("->")
                        .next()
                        .unwrap_or(callee)
                        .rsplit('.')
                        .next()
                        .unwrap_or(callee);
                    let sym_matches_callee = |sym: &str| -> bool {
                        let sym = sym.trim();
                        if sym == callee || sym == raw_callee {
                            return true;
                        }
                        if (callee.contains("::") || callee.contains("->"))
                            && (sym.contains("->") || sym.contains('.'))
                        {
                            let sf = sym
                                .rsplit("->")
                                .next()
                                .unwrap_or(sym)
                                .rsplit('.')
                                .next()
                                .unwrap_or(sym);
                            return !callee_field.is_empty() && sf == callee_field;
                        }
                        false
                    };
                    let matching_null_conds: Vec<&PathCondMeta> = fn_conds
                        .iter()
                        .copied()
                        .filter(|pc| {
                            let is_null_test = pc.op == 6
                                || pc.op == 7
                                || ((pc.op == 4 || pc.op == 5) && pc.const_val == 0);
                            if !is_null_test {
                                return false;
                            }
                            sym_matches_callee(s.symbol_str(pc.lhs_sym))
                        })
                        .collect();
                    if matching_null_conds.is_empty() {
                        continue;
                    }
                    let call_cfg = lift_to_cfg(cs.call_node);
                    let c_sp = s.node_span[cs.call_node as usize];
                    // 1. Skip calls inside the same `if`/`while` condition (short-circuit `if (!cb || !cb(x))` / `if (cb && cb(x))`)
                    let in_short_circuit_cond = matching_null_conds
                        .iter()
                        .any(|pc| lift_to_cfg(pc.branch_node) == call_cfg)
                        || branch_null_guards.get(&call_cfg).is_some_and(|vs| {
                            vs.iter().any(|&v| sym_matches_callee(v))
                        });
                    if in_short_circuit_cond {
                        continue;
                    }
                    // 2. Skip if ZoneDomain already proves `callee != 0` or `lhs != 0` at `call_cfg`
                    let already_nonnull = zone_states.get(&call_cfg).is_some_and(|z| {
                        if !z.interval_of(callee).contains(0) {
                            return true;
                        }
                        matching_null_conds.iter().any(|pc| {
                            let lhs = s.symbol_str(pc.lhs_sym).trim();
                            !lhs.is_empty() && !z.interval_of(lhs).contains(0)
                        })
                    });
                    if already_nonnull {
                        report.abstract_interp_suppressed += 1;
                        continue;
                    }
                    // 3. Skip if call is nested inside a positive `if (fp != NULL) { ... fp(); }` without an else branch
                    let inside_nonnull_then = matching_null_conds.iter().any(|pc| {
                        let is_nonnull_pred = pc.op == 6 || (pc.op == 5 && pc.const_val == 0);
                        if !is_nonnull_pred || pc.is_true_branch != 1 {
                            return false;
                        }
                        let has_sibling_else = matching_null_conds.iter().any(|other| {
                            other.branch_node == pc.branch_node && other.is_true_branch == 0
                        });
                        !has_sibling_else && is_ast_descendant(cs.call_node, pc.branch_node)
                    });
                    if inside_nonnull_then {
                        report.guarded_false_positives_suppressed += 1;
                        continue;
                    }
                    // 4. Skip if an earlier `if (fp == NULL) { return/goto/break/continue; }` early-exit guard exists
                    //    - Clang style: `op == 7 / (4, 0)` with `is_true_branch == 1` and terminator under `branch_node`
                    //    - Fuzzy style: `op == 6 / (5, 0)` with `is_true_branch == 0` (fallthrough `!cond`) and terminator under `branch_node`
                    let has_early_exit_guard = matching_null_conds.iter().any(|pc| {
                        let b_sp = s.node_span[pc.branch_node as usize];
                        if b_sp.start_byte >= c_sp.start_byte
                            || is_ast_descendant(cs.call_node, pc.branch_node)
                        {
                            return false;
                        }
                        let is_clang_early = (pc.op == 7 || (pc.op == 4 && pc.const_val == 0))
                            && pc.is_true_branch == 1;
                        let is_fuzzy_early = (pc.op == 6 || (pc.op == 5 && pc.const_val == 0))
                            && pc.is_true_branch == 0;
                        if !is_clang_early && !is_fuzzy_early {
                            return false;
                        }
                        let t_cfg = lift_to_cfg(pc.target_node);
                        let has_default_assign_under = cfg_reassigns.iter().any(|(&rnid, vs)| {
                            let rsp = s.node_span[rnid as usize];
                            rsp.start_byte >= b_sp.start_byte
                                && rsp.start_byte < c_sp.start_byte
                                && is_ast_descendant(rnid, pc.branch_node)
                                && vs.iter().any(|&v| sym_matches_callee(v))
                        });
                        is_terminating_node(pc.target_node)
                            || is_terminating_node(t_cfg)
                            || has_terminator_under(pc.branch_node, c_sp.start_byte)
                            || has_default_assign_under
                    });
                    if has_early_exit_guard {
                        report.guarded_false_positives_suppressed += 1;
                        continue;
                    }
                    let is_reassigned_at = |cfg_n: u32| -> bool {
                        cfg_reassigns
                            .get(&cfg_n)
                            .is_some_and(|vs| vs.iter().any(|&v| v == callee || v == raw_callee || v == callee_field))
                    };
                    // Check (a): A NULL-witness path reaches `call_cfg` without termination or reassignment:
                    //   (a1) Explicit NULL predicate (`op == 7` or `op == 4 && const_val == 0`) reaching `call_cfg`
                    //   (a2) Unguarded fallthrough after `if (fp != NULL) { ... }` (`op == 6 / (5, 0)`, `is_true_branch == 1`,
                    //        `call_node` strictly after the `if` statement, and no terminator in the `if` block)
                    let mut null_witness_reaches = false;
                    for pc in &matching_null_conds {
                        let b_sp = s.node_span[pc.branch_node as usize];
                        let b_kind = s.node_kind.get(pc.branch_node as usize).copied().unwrap_or(0);
                        let branch_reassigns_callee = cfg_reassigns.iter().any(|(&rnid, vs)| {
                            let rsp = s.node_span[rnid as usize];
                            rsp.start_byte >= b_sp.start_byte
                                && rsp.start_byte < c_sp.start_byte
                                && is_ast_descendant(rnid, pc.branch_node)
                                && vs.iter().any(|&v| sym_matches_callee(v))
                        });
                        let is_explicit_null = (pc.op == 7 || (pc.op == 4 && pc.const_val == 0))
                            && !branch_reassigns_callee
                            && !(lift_to_cfg(pc.target_node) == lift_to_cfg(pc.branch_node)
                                && is_ast_descendant(cs.call_node, pc.branch_node));
                        let is_unguarded_if_fallthrough = (pc.op == 6 || (pc.op == 5 && pc.const_val == 0))
                            && pc.is_true_branch == 1
                            && b_kind == NodeKind::IfStmt.as_u8()
                            && c_sp.start_byte >= b_sp.start_byte.saturating_add(b_sp.len)
                            && !is_ast_descendant(cs.call_node, pc.branch_node)
                            && !has_terminator_under(pc.branch_node, c_sp.start_byte);
                        if !is_explicit_null && !is_unguarded_if_fallthrough {
                            continue;
                        }
                        if b_sp.start_byte >= c_sp.start_byte {
                            continue;
                        }
                        let start = if is_explicit_null {
                            lift_to_cfg(pc.target_node)
                        } else {
                            lift_to_cfg(pc.branch_node)
                        };
                        if is_terminating_node(start) {
                            continue;
                        }
                        let mut vis: FxHashSet<u32> = FxHashSet::default();
                        let mut q: VecDeque<u32> = VecDeque::new();
                        q.push_back(start);
                        vis.insert(start);
                        let mut steps = 0usize;
                        while let Some(u) = q.pop_front() {
                            steps += 1;
                            if crate::budget::exceeded(crate::budget::Pass::Path2, steps, 2000) {
                                break;
                            }
                            if u == call_cfg {
                                null_witness_reaches = true;
                                break;
                            }
                            if is_terminating_node(u) || is_reassigned_at(u) {
                                continue;
                            }
                            if let Some(succs) = cfg_adj.get(&u) {
                                for &w in succs {
                                    // Avoid looping backward before the branch
                                    let w_sp = s.node_span[w as usize];
                                    if w_sp.start_byte < b_sp.start_byte {
                                        continue;
                                    }
                                    if vis.insert(w) {
                                        q.push_back(w);
                                    }
                                }
                            }
                        }
                        if null_witness_reaches {
                            break;
                        }
                    }
                    // Check (b): A BranchNode NULL check on `callee` is strictly forward CFG-reachable AFTER `call_cfg`
                    // (excludes LoopStmt conditions like `do { cb(); } while (cb != NULL);` and loop back-edges)
                    let mut post_call_null_check = false;
                    if !null_witness_reaches {
                        let check_nodes: FxHashSet<u32> = matching_null_conds
                            .iter()
                            .filter(|pc| {
                                let bn = pc.branch_node as usize;
                                s.node_kind.get(bn).copied().unwrap_or(0) == NodeKind::IfStmt.as_u8()
                                    && s.node_span[bn].start_byte > c_sp.start_byte
                            })
                            .map(|pc| lift_to_cfg(pc.branch_node))
                            .collect();
                        if !check_nodes.is_empty() {
                            let mut vis: FxHashSet<u32> = FxHashSet::default();
                            let mut q: VecDeque<u32> = VecDeque::new();
                            if let Some(succs) = cfg_adj.get(&call_cfg) {
                                for &w in succs {
                                    let w_sp = s.node_span[w as usize];
                                    if w_sp.start_byte > c_sp.start_byte
                                        && s.node_kind.get(w as usize).copied().unwrap_or(0)
                                            != NodeKind::LoopStmt.as_u8()
                                        && vis.insert(w)
                                    {
                                        q.push_back(w);
                                    }
                                }
                            }
                            let mut steps = 0usize;
                            while let Some(u) = q.pop_front() {
                                steps += 1;
                                if crate::budget::exceeded(crate::budget::Pass::Path3, steps, 2000) {
                                    break;
                                }
                                if check_nodes.contains(&u) {
                                    post_call_null_check = true;
                                    break;
                                }
                                if is_terminating_node(u) || is_reassigned_at(u) {
                                    continue;
                                }
                                let u_sp = s.node_span[u as usize];
                                if let Some(succs) = cfg_adj.get(&u) {
                                    for &w in succs {
                                        let w_sp = s.node_span[w as usize];
                                        if w_sp.start_byte > c_sp.start_byte
                                            && w_sp.start_byte >= u_sp.start_byte
                                            && s.node_kind.get(w as usize).copied().unwrap_or(0)
                                                != NodeKind::LoopStmt.as_u8()
                                            && vis.insert(w)
                                        {
                                            q.push_back(w);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let guarded_by_prior_early_exit = branch_null_guards.iter().any(|(&bn, vs)| {
                        vs.iter().any(|&gv| gv == callee)
                            && s.node_span[bn as usize].start_byte < s.node_span[cs.call_node as usize].start_byte
                            && cfg_adj.get(&lift_to_cfg(bn)).is_some_and(|succs| {
                                succs.iter().any(|&su| {
                                    s.node_kind[su as usize] == NodeKind::LoopStmt.as_u8()
                                        || s.node_kind[su as usize] == NodeKind::ReturnStmt.as_u8()
                                })
                            })
                    });
                    if !guarded_by_prior_early_exit
                        && (null_witness_reaches || post_call_null_check)
                        && reported_null_fn_calls.insert((cs.call_node, callee))
                    {
                        let sp = s.node_span[cs.call_node as usize];
                        report.null_deref_findings += 1;
                        report.findings.push(
                            Finding::new(
                                "CWE-476-NULL-FN-CALL",
                                format!(
                                    "Potential NULL function pointer call `{}`: checked for NULL on a sibling or subsequent path without guarding this call",
                                    callee
                                ),
                                file_uri.clone(),
                                sp.start_byte,
                                sp.len,
                                NodeId(node_base + cs.call_node),
                            )
                            .with_confidence(Confidence::May),
                        );
                    }
                }
            }
        }

        // Alias-aware forward CFG worklist for UAF & Double-Free (unified Andersen + flow-sensitive copy aliases)
        if !cfg_frees.is_empty() {
            let mut cfg_copies: FxHashMap<u32, Vec<(&str, &str)>> = FxHashMap::default();
            if let Some(copies) = copy_aliases_by_fn.get(&fn_id) {
                for &(nid, lhs, rhs) in copies {
                    cfg_copies.entry(lift_to_cfg(nid)).or_default().push((lhs, rhs));
                }
            }

            // Map cfg_node -> (freed variable -> free origin node_id, active copy-alias pairs)
            let mut in_freed: FxHashMap<u32, FxHashMap<&str, u32>> = FxHashMap::default();
            let mut in_copies: FxHashMap<u32, FxHashSet<(&str, &str)>> = FxHashMap::default();
            let mut visited_once: FxHashSet<u32> = FxHashSet::default();
            let mut wl: VecDeque<u32> = VecDeque::new();
            wl.push_back(fn_id);
            in_freed.entry(fn_id).or_default();
            in_copies.entry(fn_id).or_default();

            let mut steps = 0usize;
            while let Some(u) = wl.pop_front() {
                visited_once.insert(u);
                steps += 1;
                if crate::budget::exceeded(crate::budget::Pass::Path4, steps, 50_000) {
                    break;
                }
                let mut out_map = in_freed.get(&u).cloned().unwrap_or_default();
                let mut out_copies = in_copies.get(&u).cloned().unwrap_or_default();

                // Strong kill: reassignment revives pointer, breaks old copy-alias links, and clears rooted paths
                if let Some(reassigned) = cfg_reassigns.get(&u) {
                    for &v in reassigned {
                        out_map.remove(v);
                        out_copies.retain(|&(a, b)| a != v && b != v);
                        out_map.retain(|k, _| {
                            let k_inner = if let Some(lp) = k.find('(') {
                                if k.ends_with(')') { &k[lp + 1..k.len() - 1] } else { k }
                            } else {
                                k
                            }.trim();
                            let base_match = k_inner == v
                                || (k_inner.starts_with(v)
                                    && (k_inner.as_bytes().get(v.len()) == Some(&b'.')
                                        || k_inner[v.len()..].starts_with("->")
                                        || k_inner.as_bytes().get(v.len()) == Some(&b'[')));
                            let idx_match = k_inner.find('[').is_some_and(|lb| {
                                k_inner[lb + 1..].find(']').is_some_and(|rb| {
                                    k_inner[lb + 1..lb + 1 + rb].trim() == v
                                })
                            });
                            !(base_match || idx_match)
                        });
                    }
                }
                // Copy-alias transfer: `lhs = rhs` establishes alias (and propagates dangling state if `rhs` is freed)
                if let Some(copies) = cfg_copies.get(&u) {
                    for &(lhs, rhs) in copies {
                        out_copies.retain(|&(a, _)| a != lhs);
                        out_copies.insert((lhs, rhs));
                        if let Some(&orig_nid) = out_map.get(rhs) {
                            out_map.insert(lhs, orig_nid);
                        } else {
                            out_map.remove(lhs);
                        }
                    }
                }
                // Gen: free(v) marks v, its active flow-sensitive copy aliases, AND its scoped Andersen aliases as Freed
                if let Some(frees) = cfg_frees.get(&u) {
                    let fn_prefix = format!("{}::", scoped_fn_name);
                    for &(v, orig_nid) in frees {
                        // `v = realloc_or_copy(..., v)`: callee frees old `v` and returns a fresh pointer assigned back to `v`
                        let revived_by_same_stmt_assign = cfg_reassigns
                            .get(&u)
                            .is_some_and(|vs| vs.contains(&v))
                            && cfg_reassign_min_byte
                                .get(&(u, v))
                                .is_some_and(|&rb| rb < s.node_span[orig_nid as usize].start_byte);
                        if revived_by_same_stmt_assign {
                            out_map.remove(v);
                            continue;
                        }
                        out_map.insert(v, orig_nid);
                        // Transitive closure over active intra-function MUST-copy aliases
                        // (exclude LHS variables that received >1 distinct sources on merged paths,
                        // such as a selector pointer assigned different allocations in separate branches).
                        let mut lhs_src_count: FxHashMap<&str, usize> = FxHashMap::default();
                        for &(a, _) in &out_copies {
                            *lhs_src_count.entry(a).or_insert(0) += 1;
                        }
                        let mut alias_q: VecDeque<&str> = VecDeque::new();
                        let mut alias_vis: FxHashSet<&str> = FxHashSet::default();
                        alias_q.push_back(v);
                        alias_vis.insert(v);
                        while let Some(cur_a) = alias_q.pop_front() {
                            for &(a, b) in &out_copies {
                                if lhs_src_count.get(a).copied().unwrap_or(0) > 1 {
                                    continue;
                                }
                                if a == cur_a && alias_vis.insert(b) {
                                    out_map.entry(b).or_insert(orig_nid);
                                    alias_q.push_back(b);
                                } else if b == cur_a && alias_vis.insert(a) {
                                    out_map.entry(a).or_insert(orig_nid);
                                    alias_q.push_back(a);
                                }
                            }
                        }
                        let scoped_v = scoped_var_by_fn
                            .get(&(fn_id, v))
                            .map(|sc| sc.to_string())
                            .or_else(|| {
                                if !scoped_fn_name.is_empty() && !v.contains("::") {
                                    Some(format!("{}{}", fn_prefix, v))
                                } else {
                                    None
                                }
                            });
                        let is_local_or_param = scoped_var_by_fn.contains_key(&(fn_id, v));
                        // 1-CFA allocation-site precision: two distinct local variables populated via
                        // separate calls to an out-param allocator (`get(&path); get(&query);`) only
                        // share a foreign callee `heap@` target in context-insensitive Andersen; do NOT
                        // conflate them as aliases unless they share a local target in this function
                        // (or are already linked by flow-sensitive `out_copies`).
                        if let Some(ref sk) = scoped_v {
                            let fn_sp = s.node_span[fn_id as usize];
                            let fn_lo = fn_sp.start_byte;
                            let fn_hi = fn_sp.start_byte.saturating_add(fn_sp.len);
                            let v_pts = andersen.points_to(sk);
                            for alias in andersen.aliases_of(sk) {
                                if let Some(short) = alias.strip_prefix(&fn_prefix) {
                                    if short == v || alias_vis.contains(short) {
                                        out_map.entry(short).or_insert(orig_nid);
                                        continue;
                                    }
                                    let a_pts = andersen.points_to(alias);
                                    let shares_local_obj = match (v_pts, a_pts) {
                                        (Some(vp), Some(ap)) => vp.iter().any(|t| {
                                            if !ap.contains(t) {
                                                return false;
                                            }
                                            if let Some(rest) = t.strip_prefix("heap@")
                                                .or_else(|| t.strip_prefix("heap_new@"))
                                                .or_else(|| t.strip_prefix("heap_arr@"))
                                            {
                                                if let Some((tu_s, byte_s)) = rest.split_once(':') {
                                                    if let (Ok(t_tu), Ok(t_byte)) = (tu_s.parse::<u32>(), byte_s.parse::<u32>()) {
                                                        if (t_tu != 0 && t_tu != tu_idx as u32) || t_byte < fn_lo || t_byte > fn_hi {
                                                            return false;
                                                        }
                                                    }
                                                }
                                            }
                                            if t.contains("::") && !t.starts_with(&fn_prefix) {
                                                return false;
                                            }
                                            true
                                        }),
                                        _ => false,
                                    };
                                    if shares_local_obj {
                                        out_map.entry(short).or_insert(orig_nid);
                                    }
                                }
                            }
                        } else if !is_local_or_param {
                            for alias in andersen.aliases_of(v) {
                                if !alias.contains("::") {
                                    out_map.entry(alias).or_insert(orig_nid);
                                }
                            }
                        }
                    }
                }

                if let Some(succs) = cfg_adj.get(&u) {
                    for &w in succs {
                        let entry = in_freed.entry(w).or_default();
                        let prev_len = entry.len();
                        for (&v, &orig) in &out_map {
                            entry.entry(v).or_insert(orig);
                        }
                        let cp_entry = in_copies.entry(w).or_default();
                        let prev_cp_len = cp_entry.len();
                        for &pair in &out_copies {
                            cp_entry.insert(pair);
                        }
                        if entry.len() > prev_len || cp_entry.len() > prev_cp_len || !visited_once.contains(&w) {
                            wl.push_back(w);
                        }
                    }
                }
            }

            // Phase 2: Path-sensitive correlated-branch Z3 feasibility checker for UAF / Double-Free pairs
            let is_ast_anc_or_eq = |anc: u32, mut node: u32| -> bool {
                for _ in 0..48 {
                    if node == anc {
                        return true;
                    }
                    let p = ast_parent.get(node as usize).copied().unwrap_or(u32::MAX);
                    if p == u32::MAX {
                        return false;
                    }
                    node = p;
                }
                false
            };
            let mut conds_by_branch: FxHashMap<u32, Vec<&PathCondMeta>> = FxHashMap::default();
            for &pc in fn_conds {
                if pc.branch_node != u32::MAX && pc.target_node != pc.branch_node {
                    conds_by_branch.entry(pc.branch_node).or_default().push(pc);
                }
            }
            // A switch body is one AST block. Its sibling labels are alternatives,
            // never simultaneous requirements. Only a unique incoming arm can
            // constrain the point of interest (fallthrough can make it ambiguous).
            let unique_switch_arm = |branch: u32, point: u32| -> Option<u32> {
                let mut arm = None;
                for &entry in cfg_adj.get(&branch)? {
                    let mut work = vec![entry];
                    let mut seen = FxHashSet::default();
                    while let Some(u) = work.pop() {
                        if u == branch || !seen.insert(u) {
                            continue;
                        }
                        if u == point {
                            if arm.is_some() {
                                return None;
                            }
                            arm = Some(entry);
                            break;
                        }
                        if let Some(next) = cfg_adj.get(&u) {
                            work.extend(next);
                        }
                    }
                }
                arm
            };
            let collect_branch_conds = |start_nid: u32| -> Vec<&PathCondMeta> {
                let mut res = Vec::new();
                let mut cur = start_nid;
                for _ in 0..48 {
                    let par = ast_parent.get(cur as usize).copied().unwrap_or(u32::MAX);
                    if par == u32::MAX || par == fn_id {
                        break;
                    }
                    if let Some(pcs) = conds_by_branch.get(&par) {
                        if s.node_kind[par as usize] == NodeKind::SwitchStmt.as_u8() {
                            if let Some(entry) = unique_switch_arm(par, lift_to_cfg(start_nid)) {
                                res.extend(pcs.iter().copied().filter(|pc| pc.target_node == entry));
                            }
                        } else {
                            for &pc in pcs {
                                if is_ast_anc_or_eq(cur, pc.target_node) || is_ast_anc_or_eq(pc.target_node, start_nid) {
                                    res.push(pc);
                                }
                            }
                        }
                    }
                    cur = par;
                }
                res
            };
            let is_correlated_pair_unsat = |nid_a: u32, nid_b: u32| -> bool {
                if conds_by_branch.is_empty() {
                    return false;
                }
                let ca = collect_branch_conds(nid_a);
                let cb = collect_branch_conds(nid_b);
                if ca.is_empty() || cb.is_empty() {
                    return false;
                }
                let sp_a = s.node_span[nid_a as usize].start_byte;
                let sp_b = s.node_span[nid_b as usize].start_byte;
                let (lo_b, hi_b) = if sp_a <= sp_b { (sp_a, sp_b) } else { (sp_b, sp_a) };
                let mut mutated_between: FxHashSet<&str> = FxHashSet::default();
                for (&rnid, vs) in &cfg_reassigns {
                    let rsp = s.node_span[rnid as usize].start_byte;
                    if rsp > lo_b && rsp < hi_b {
                        for &mv in vs {
                            mutated_between.insert(mv);
                        }
                    }
                }
                let mut rels: Vec<RelConstraint> = Vec::new();
                for pc in ca.into_iter().chain(cb.into_iter()) {
                    let lhs = s.symbol_str(pc.lhs_sym).trim();
                    if lhs.is_empty() || mutated_between.contains(lhs) {
                        continue;
                    }
                    let rhs = if pc.rhs_sym != u32::MAX {
                        s.symbol_str(pc.rhs_sym).trim()
                    } else {
                        ""
                    };
                    if !rhs.is_empty() && mutated_between.contains(rhs) {
                        continue;
                    }
                    if rhs.is_empty() {
                        match pc.op {
                            0 if pc.const_val != NO_INT_VAL => rels.push(RelConstraint::VarLtConst(lhs.to_string(), pc.const_val)),
                            1 if pc.const_val != NO_INT_VAL => rels.push(RelConstraint::VarLeConst(lhs.to_string(), pc.const_val)),
                            2 if pc.const_val != NO_INT_VAL => rels.push(RelConstraint::VarGtConst(lhs.to_string(), pc.const_val)),
                            3 if pc.const_val != NO_INT_VAL => rels.push(RelConstraint::VarGeConst(lhs.to_string(), pc.const_val)),
                            4 if pc.const_val != NO_INT_VAL => rels.push(RelConstraint::VarEqConst(lhs.to_string(), pc.const_val)),
                            5 if pc.const_val != NO_INT_VAL => rels.push(RelConstraint::VarNeConst(lhs.to_string(), pc.const_val)),
                            6 => rels.push(RelConstraint::VarNeConst(lhs.to_string(), 0)),
                            7 => rels.push(RelConstraint::VarEqConst(lhs.to_string(), 0)),
                            _ => {}
                        }
                    } else {
                        match pc.op {
                            0 => rels.push(RelConstraint::VarSubVarLe(lhs.to_string(), rhs.to_string(), -1)),
                            1 => rels.push(RelConstraint::VarSubVarLe(lhs.to_string(), rhs.to_string(), 0)),
                            2 => rels.push(RelConstraint::VarSubVarLe(rhs.to_string(), lhs.to_string(), -1)),
                            3 => rels.push(RelConstraint::VarSubVarLe(rhs.to_string(), lhs.to_string(), 0)),
                            4 => {
                                rels.push(RelConstraint::VarSubVarLe(lhs.to_string(), rhs.to_string(), 0));
                                rels.push(RelConstraint::VarSubVarLe(rhs.to_string(), lhs.to_string(), 0));
                            }
                            _ => {}
                        }
                    }
                }
                if rels.len() < 2 {
                    return false;
                }
                check_path_feasible(&rels) == FeasibilityResult::Unsat
            };

            let all_reassigned_in_fn: FxHashSet<&str> = cfg_reassigns
                .values()
                .flat_map(|vs| vs.iter().copied())
                .collect();
            let var_or_base_reassigned = |var: &str| -> bool {
                let inner = if let Some(lp) = var.find('(') {
                    if var.ends_with(')') { &var[lp + 1..var.len() - 1] } else { var }
                } else {
                    var
                }.trim();
                if all_reassigned_in_fn.contains(var) || all_reassigned_in_fn.contains(inner) {
                    return true;
                }
                let base = inner
                    .split("->")
                    .next()
                    .unwrap_or(inner)
                    .split('.')
                    .next()
                    .unwrap_or(inner)
                    .split('[')
                    .next()
                    .unwrap_or(inner)
                    .trim();
                if !base.is_empty() && all_reassigned_in_fn.contains(base) {
                    return true;
                }
                if let Some(lb) = inner.find('[') {
                    if let Some(rb) = inner[lb + 1..].find(']') {
                        let idx = inner[lb + 1..lb + 1 + rb].trim();
                        if !idx.is_empty() && all_reassigned_in_fn.contains(idx) {
                            return true;
                        }
                    }
                }
                false
            };
            let mut reported_uaf: FxHashSet<(u32, &str)> = FxHashSet::default();
            for (&cfg_u, frees) in &cfg_frees {
                if let Some(incoming) = in_freed.get(&cfg_u) {
                    for &(v, orig_nid) in frees {
                        if let Some(&first_free_nid) = incoming.get(v) {
                            // Loop traversal (`for (p = head; p; p = next) free(p);`) frees distinct objects each iteration;
                            // also C++ member/global `delete db_; Open();` where a sibling call reinitializes `this->db_`
                            if first_free_nid == orig_nid {
                                if var_or_base_reassigned(v) {
                                    continue;
                                }
                                let is_member_or_global = !scoped_var_by_fn.contains_key(&(fn_id, v));
                                let has_other_call = calls_by_fn.get(&fn_id).is_some_and(|cidxs| {
                                    cidxs.iter().any(|&ci| s.call_sites[ci].call_node != orig_nid)
                                });
                                if is_member_or_global && has_other_call {
                                    continue;
                                }
                            }
                            // Re-moving or destroying a moved-from/reset smart pointer is valid C++ (not Double-Free)
                            if moved_from_nodes.contains(&first_free_nid) || moved_from_nodes.contains(&orig_nid) {
                                continue;
                            }
                            // Alias-disjointness check: `if (mlo != mhi) free(mlo); free(mhi);`
                            // Only suppress if `first_free_nid` is strictly inside the `then` branch span of `mlo != mhi`.
                            let first_free_var = cfg_frees
                                .get(&lift_to_cfg(first_free_nid))
                                .and_then(|fs| fs.iter().find(|&&(_, nid)| nid == first_free_nid).map(|&(fv, _)| fv));
                            let disjoint_alias_guard = first_free_var.is_some_and(|fv| {
                                fv != v
                                    && fn_conds.iter().any(|pc| {
                                        if pc.op != 5 || pc.is_true_branch != 1 || pc.rhs_sym == u32::MAX { return false; }
                                        let lv = s.symbol_str(pc.lhs_sym).trim();
                                        let rv = s.symbol_str(pc.rhs_sym).trim();
                                        if !((lv == fv && rv == v) || (lv == v && rv == fv)) {
                                            return false;
                                        }
                                        let bsp = s.node_span[pc.branch_node as usize];
                                        let fsp = s.node_span[first_free_nid as usize];
                                        let osp = s.node_span[orig_nid as usize];
                                        // first_free inside the `if (a != b)` span, second free outside it
                                        fsp.start_byte >= bsp.start_byte
                                            && fsp.start_byte < bsp.start_byte.saturating_add(bsp.len)
                                            && osp.start_byte >= bsp.start_byte.saturating_add(bsp.len)
                                    })
                            });
                            let v2_df_verdict = v2_by_fn
                                .get(&fn_id)
                                .and_then(|fv| fv.df_verdicts.get(&orig_nid).copied());
                            if v2_df_verdict == Some(crate::v2_ai::V2Verdict::MustSafe) {
                                report.abstract_interp_suppressed += 1;
                                report.guarded_false_positives_suppressed += 1;
                                continue;
                            }
                            if disjoint_alias_guard
                                || (first_free_nid != orig_nid && is_correlated_pair_unsat(first_free_nid, orig_nid))
                            {
                                report.z3_smt_verified += 1;
                                report.guarded_false_positives_suppressed += 1;
                                continue;
                            }
                            if reported_uaf.insert((orig_nid, v)) {
                                let sp = s.node_span[orig_nid as usize];
                                let fsp = s.node_span[first_free_nid as usize];
                                report.uaf_double_free_findings += 1;
                                report.findings.push(
                                    Finding::new(
                                        "CWE-415-DOUBLE-FREE",
                                        format!("CFG-reachable double-free of pointer `{}`", v),
                                        file_uri.clone(),
                                        sp.start_byte,
                                        sp.len,
                                        NodeId(node_base + orig_nid),
                                    )
                                    .with_confidence(Confidence::Must)
                                    .with_code_flow(vec![
                                        TraceStep {
                                            file_uri: file_uri.clone(),
                                            byte_offset: fsp.start_byte,
                                            byte_length: fsp.len,
                                            message: format!("First deallocation of `{}`", v),
                                            node_id: NodeId(node_base + first_free_nid),
                                        },
                                        TraceStep {
                                            file_uri: file_uri.clone(),
                                            byte_offset: sp.start_byte,
                                            byte_length: sp.len,
                                            message: format!("Second deallocation of `{}`", v),
                                            node_id: NodeId(node_base + orig_nid),
                                        },
                                    ]),
                                );
                            }
                        }
                    }
                }
            }
            let mut reported_uaf_var: FxHashSet<&str> = FxHashSet::default();
            for (&cfg_u, derefs) in &cfg_derefs {
                if let Some(incoming) = in_freed.get(&cfg_u) {
                    for &(v, orig_nid, _) in derefs {
                        if let Some(&free_nid) = incoming.get(v) {
                            let sp = s.node_span[orig_nid as usize];
                            let fsp = s.node_span[free_nid as usize];
                            // (a) LoopStmt initializer reassigns `v` on the same node (`for (a = head; a; a = a->next)`)
                            if s.node_kind.get(cfg_u as usize).copied().unwrap_or(0) == NodeKind::LoopStmt.as_u8()
                                && cfg_reassigns.get(&cfg_u).is_some_and(|vs| vs.contains(&v))
                            {
                                continue;
                            }
                            // (b) Back-edge deref strictly before `free()` in source when `v` (or its array index/base) advances per iteration
                            if sp.start_byte < fsp.start_byte
                                && (var_or_base_reassigned(v) || v.contains('['))
                            {
                                continue;
                            }
                            // (c) `safefree(v)` nulls `v`, so an intervening `if (!v) { v = alloc(); }` unconditionally reinitializes `v`
                            let free_sym = s.node_sym.get(free_nid as usize).map(|id| s.symbol_str(id.0)).unwrap_or("");
                            let is_safefree = free_sym.to_ascii_lowercase().contains("safefree")
                                || free_sym.to_ascii_lowercase().contains("safe_free");
                            if is_safefree && fsp.start_byte < sp.start_byte {
                                let has_intervening_reassign = cfg_reassigns.iter().any(|(&rnid, vs)| {
                                    let rsp = s.node_span[rnid as usize];
                                    rsp.start_byte > fsp.start_byte
                                        && rsp.start_byte < sp.start_byte
                                        && vs.contains(&v)
                                });
                                if has_intervening_reassign {
                                    continue;
                                }
                            }
                            if is_correlated_pair_unsat(free_nid, orig_nid) {
                                report.z3_smt_verified += 1;
                                report.guarded_false_positives_suppressed += 1;
                                continue;
                            }
                            let is_uam = moved_from_nodes.contains(&free_nid);
                            if !is_uam {
                                let v2_uaf_verdict = v2_by_fn.get(&fn_id).and_then(|fv| {
                                    let mut cur = orig_nid;
                                    for _ in 0..5 {
                                        if let Some(&vd) = fv.uaf_verdicts.get(&cur) {
                                            return Some(vd);
                                        }
                                        cur = ast_parent.get(cur as usize).copied().unwrap_or(u32::MAX);
                                        if cur == u32::MAX { break; }
                                    }
                                    fv.uaf_verdicts.get(&cfg_u).copied()
                                });
                                if v2_uaf_verdict == Some(crate::v2_ai::V2Verdict::MustSafe) {
                                    report.abstract_interp_suppressed += 1;
                                    report.guarded_false_positives_suppressed += 1;
                                    continue;
                                }
                            }
                            if (is_uam || zero_assigned_vars.contains(v))
                                && cfg_reassigns.get(&cfg_u).is_some_and(|vs| vs.contains(&v))
                            {
                                continue;
                            }
                            if reported_uaf.insert((orig_nid, v)) && reported_uaf_var.insert(v) {
                                let rule_id = if is_uam { "CWE-416-UAM" } else { "CWE-416-UAF" };
                                let msg = if is_uam {
                                    format!("CFG-reachable use-after-move/reset: dereference of moved-from C++ object `{}`", v)
                                } else {
                                    format!("CFG-reachable use-after-free: dereference of `{}` after deallocation", v)
                                };
                                let step1 = if is_uam {
                                    format!("Object `{}` moved-from or reset here", v)
                                } else {
                                    format!("Pointer `{}` freed here", v)
                                };
                                report.uaf_double_free_findings += 1;
                                report.findings.push(
                                    Finding::new(
                                        rule_id,
                                        msg,
                                        file_uri.clone(),
                                        sp.start_byte,
                                        sp.len,
                                        NodeId(node_base + orig_nid),
                                    )
                                    .with_confidence(Confidence::Must)
                                    .with_code_flow(vec![
                                        TraceStep {
                                            file_uri: file_uri.clone(),
                                            byte_offset: fsp.start_byte,
                                            byte_length: fsp.len,
                                            message: step1,
                                            node_id: NodeId(node_base + free_nid),
                                        },
                                        TraceStep {
                                            file_uri: file_uri.clone(),
                                            byte_offset: sp.start_byte,
                                            byte_length: sp.len,
                                            message: format!("Dangling dereference of `{}`", v),
                                            node_id: NodeId(node_base + orig_nid),
                                        },
                                    ]),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    // Separation-Logic Stack Lifetime Check: CWE-562-RETURN-LOCAL-ADDR
    // Detects returning `&local` or decaying a non-static local fixed-size array `return buf;`
    {
        let mut local_arrs_by_fn: FxHashMap<u32, FxHashSet<&str>> = FxHashMap::default();
        for gm in &s.guard_metas {
            if gm.kind == 5 && gm.enclosing_fn != u32::MAX {
                let v = s.symbol_str(gm.var_sym);
                if !v.is_empty() {
                    local_arrs_by_fn.entry(gm.enclosing_fn).or_default().insert(v);
                }
            }
        }
        for nid in 0..n {
            let k = s.node_kind[nid];
            if k != NodeKind::FunctionDecl.as_u8() && k != NodeKind::MethodDecl.as_u8() {
                continue;
            }
            let fn_id = nid as u32;
            let ret_ty = s.symbol_str(s.node_type[nid].0);
            let mut nonstatic_locals: FxHashSet<&str> = FxHashSet::default();
            let mut static_locals: FxHashSet<&str> = FxHashSet::default();
            let mut ret_nodes: Vec<u32> = Vec::new();
            let mut stack = vec![fn_id];
            while let Some(u) = stack.pop() {
                let uk = s.node_kind[u as usize];
                if uk == NodeKind::VarDecl.as_u8() {
                    let vname = s.symbol_str(s.node_sym[u as usize].0);
                    let vty = s.symbol_str(s.node_type[u as usize].0);
                    if !vname.is_empty() {
                        // Exclude `static` locals and C++ reference variables (`T& ref = ...; return &ref;`)
                        if (s.node_flags[u as usize] & NodeFlags::IS_STATIC) != 0 || vty.contains('&') {
                            static_locals.insert(vname);
                        } else {
                            nonstatic_locals.insert(vname);
                        }
                    }
                } else if uk == NodeKind::ReturnStmt.as_u8() {
                    let rs = s.symbol_str(s.node_sym[u as usize].0);
                    if !matches!(rs, "break" | "continue" | "goto" | "throw") {
                        ret_nodes.push(u);
                    }
                }
                if let Some(ch) = ast_children.get(&u) {
                    for &c in ch {
                        let ck = s.node_kind[c as usize];
                        if ck != NodeKind::FunctionDecl.as_u8() && ck != NodeKind::MethodDecl.as_u8() {
                            stack.push(c);
                        }
                    }
                }
            }
            if ret_nodes.is_empty() || nonstatic_locals.is_empty() {
                continue;
            }
            let local_arrs = local_arrs_by_fn.get(&fn_id);
            for r_nid in ret_nodes {
                let r_children = match ast_children.get(&r_nid) {
                    Some(ch) if ch.len() == 1 => ch,
                    _ => continue,
                };
                let expr_nid = r_children[0];
                let expr_k = s.node_kind[expr_nid as usize];
                let expr_sym = s.symbol_str(s.node_sym[expr_nid as usize].0).trim();
                let mut escaped_var: Option<&str> = None;
                // Case 1: `return &local;` (UnaryOp `&` whose child is a direct non-static local VarDecl)
                if expr_k == NodeKind::UnaryOp.as_u8() && expr_sym == "&" {
                    if let Some(uch) = ast_children.get(&expr_nid) {
                        if uch.len() == 1 {
                            let target = uch[0];
                            let tk = s.node_kind[target as usize];
                            let tsym = s.symbol_str(s.node_sym[target as usize].0).trim();
                            let expr_sp = s.node_span[expr_nid as usize];
                            let is_direct_addr_of_ident = (expr_sp.len as usize) <= tsym.len() + 2;
                            let target_ty = s.symbol_str(s.node_type[target as usize].0);
                            // Type soundness: taking `&ptr_var` yields `T **`, never a single-indirection `T *`
                            // (prevents macro expansions like `downcast(p)` = `&p->field` from falsely matching `&p`).
                            let ptr_depth_mismatch = target_ty.contains('*')
                                && ret_ty.contains('*')
                                && !ret_ty.contains("**");
                            if tk == NodeKind::Identifier.as_u8()
                                && is_direct_addr_of_ident
                                && !ptr_depth_mismatch
                                && nonstatic_locals.contains(tsym)
                                && !static_locals.contains(tsym)
                            {
                                escaped_var = Some(tsym);
                            }
                        }
                    }
                } else if expr_k == NodeKind::Identifier.as_u8()
                    && !expr_sym.is_empty()
                    && nonstatic_locals.contains(expr_sym)
                    && !static_locals.contains(expr_sym)
                    && local_arrs.is_some_and(|la| la.contains(expr_sym))
                    && (ret_ty.is_empty() || ret_ty.contains('*'))
                {
                    // Case 2: `char buf[64]; return buf;` (local fixed-size array decay)
                    escaped_var = Some(expr_sym);
                }
                if let Some(ev) = escaped_var {
                    let sp = s.node_span[r_nid as usize];
                    report.uaf_double_free_findings += 1;
                    report.findings.push(
                        Finding::new(
                            "CWE-562-RETURN-LOCAL-ADDR",
                            format!(
                                "Returning address of local stack variable `{}` which goes out of scope on function return",
                                ev
                            ),
                            file_uri.clone(),
                            sp.start_byte,
                            sp.len,
                            NodeId(node_base + r_nid),
                        )
                        .with_confidence(Confidence::Must),
                    );
                }
            }
        }
    }

    // Emit V2 SSA AI constant-capacity array OOB verdicts (`MustBug` / tight-bound `MayBug`)
    let already_oob_nodes: FxHashSet<u32> = report
        .findings
        .iter()
        .filter(|f| f.rule_id == "CWE-119-OOB" || f.rule_id == "CWE-120-OOB")
        .map(|f| f.node_id.0.saturating_sub(node_base))
        .collect();
    for fv in v2_by_fn.values() {
        for (&nid, &verdict) in &fv.oob_verdicts {
            if verdict == crate::v2_ai::V2Verdict::MustSafe || already_oob_nodes.contains(&nid) {
                continue;
            }
            if verdict == crate::v2_ai::V2Verdict::MayBug
                && (nid as usize) < s.node_flags.len()
                && (s.node_flags[nid as usize] & NodeFlags::IS_MACRO_EXPANDED) != 0
            {
                continue;
            }
            if (nid as usize) < s.node_span.len() {
                let sp = s.node_span[nid as usize];
                let conf = if verdict == crate::v2_ai::V2Verdict::MustBug {
                    Confidence::Must
                } else {
                    Confidence::May
                };
                report.oob_findings += 1;
                report.findings.push(
                    Finding::new(
                        "CWE-119-OOB",
                        if conf == Confidence::Must {
                            "Array out-of-bounds access: index is provably outside constant array capacity".to_string()
                        } else {
                            "Potential array out-of-bounds access: bounded index reaches or exceeds constant array capacity".to_string()
                        },
                        file_uri.clone(),
                        sp.start_byte,
                        sp.len,
                        NodeId(node_base + nid),
                    )
                    .with_confidence(conf),
                );
            }
        }
    }

    // Emit V2 SSA AI `MustBug` div-by-zero and null-deref verdicts for inline/C++ expressions not tracked in `guard_metas`
    let mut already_div_spans: FxHashSet<u32> = report
        .findings
        .iter()
        .filter(|f| f.rule_id == "CWE-369-DIV-ZERO")
        .map(|f| f.byte_offset)
        .collect();
    let mut already_null_spans: FxHashSet<u32> = report
        .findings
        .iter()
        .filter(|f| f.rule_id == "CWE-476-NULL-DEREF")
        .map(|f| f.byte_offset)
        .collect();
    let already_div_nodes: FxHashSet<u32> = report
        .findings
        .iter()
        .filter(|f| f.rule_id == "CWE-369-DIV-ZERO")
        .map(|f| f.node_id.0.saturating_sub(node_base))
        .collect();
    let already_null_nodes: FxHashSet<u32> = report
        .findings
        .iter()
        .filter(|f| f.rule_id == "CWE-476-NULL-DEREF")
        .map(|f| f.node_id.0.saturating_sub(node_base))
        .collect();
    for fv in v2_by_fn.values() {
        for (&nid, &verdict) in &fv.div_verdicts {
            if verdict != crate::v2_ai::V2Verdict::MustBug || already_div_nodes.contains(&nid) {
                continue;
            }
            if (nid as usize) < s.node_span.len() {
                let sp = s.node_span[nid as usize];
                if !already_div_spans.insert(sp.start_byte) {
                    continue;
                }
                report.div_zero_findings += 1;
                report.findings.push(
                    Finding::new(
                        "CWE-369-DIV-ZERO",
                        "Division or modulo by zero: divisor expression is provably zero on this path".to_string(),
                        file_uri.clone(),
                        sp.start_byte,
                        sp.len,
                        NodeId(node_base + nid),
                    )
                    .with_confidence(Confidence::Must),
                );
            }
        }
        for (&nid, &verdict) in &fv.null_verdicts {
            let is_nullable_ret = verdict == crate::v2_ai::V2Verdict::MayBug && fv.nullable_ret_verdicts.contains(&nid);
            if (verdict != crate::v2_ai::V2Verdict::MustBug && !is_nullable_ret) || already_null_nodes.contains(&nid) {
                continue;
            }
            if (nid as usize) < s.node_span.len() {
                let sp = s.node_span[nid as usize];
                if !already_null_spans.insert(sp.start_byte) {
                    continue;
                }
                report.null_deref_findings += 1;
                let (msg, conf) = if verdict == crate::v2_ai::V2Verdict::MustBug {
                    ("Null pointer dereference: pointer expression is provably null on this path".to_string(), Confidence::Must)
                } else {
                    ("Potential null pointer dereference: unchecked return from nullable function".to_string(), Confidence::May)
                };
                report.findings.push(
                    Finding::new(
                        "CWE-476-NULL-DEREF",
                        msg,
                        file_uri.clone(),
                        sp.start_byte,
                        sp.len,
                        NodeId(node_base + nid),
                    )
                    .with_confidence(conf),
                );
            }
        }
    }

    report
}

/// Evaluates `sizeof(var)`, `sizeof(*var)`, `sizeof(var) - K`, or `sizeof(Type)` against `array_sizes`.
fn eval_sizeof_expr(expr: &str, dst_v: &str, array_sizes: &FxHashMap<&str, i64>) -> Option<i64> {
    let t = expr.trim();
    if !t.starts_with("sizeof") {
        return None;
    }
    let after = t.strip_prefix("sizeof")?.trim();
    let (inner, delta) = if let Some(rest) = after.strip_prefix('(') {
        if let Some(close) = rest.find(')') {
            let arg = rest[..close].trim();
            let tail = rest[close + 1..].trim();
            let d = if let Some(sub) = tail.strip_prefix('-') {
                -(sub.trim().parse::<i64>().ok()?)
            } else if let Some(add) = tail.strip_prefix('+') {
                add.trim().parse::<i64>().ok()?
            } else if tail.is_empty() {
                0
            } else {
                return None;
            };
            (arg, d)
        } else {
            return None;
        }
    } else {
        (after, 0)
    };

    if let Some(&sz) = array_sizes.get(inner) {
        return Some((sz + delta).max(0));
    }
    if let Some(deref) = inner.strip_prefix('*') {
        let base = deref.trim();
        if base == dst_v {
            if let Some(&sz) = array_sizes.get(dst_v) {
                return Some(sz.min(16));
            }
        }
    }
    if inner == dst_v {
        if let Some(&sz) = array_sizes.get(dst_v) {
            return Some((sz + delta).max(0));
        }
    }
    None
}

fn is_sum_positive_in_zone(expr: &str, zone: Option<&crate::abstract_interp::ZoneDomain>) -> bool {
    let Some(z) = zone else {
        return false;
    };
    let t = expr.trim().trim_matches('(').trim_matches(')').trim();
    if let Some((l, r)) = t.split_once('+') {
        let l = l.trim();
        let r = r.trim();
        if let Ok(k) = r.parse::<i64>() {
            if k > 0 && z.interval_of(l).lo >= 0 {
                return true;
            }
        }
        if let Ok(k) = l.parse::<i64>() {
            if k > 0 && z.interval_of(r).lo >= 0 {
                return true;
            }
        }
    }
    false
}


type Adjacency = FxHashMap<u32, Vec<u32>>;

/// Exclude nodes outside the destination's reverse reachability set.
/// The reverse index is shared by queries after CFG construction is complete.
fn predecessors_of(
    target: u32,
    graph: &Adjacency,
    index: &std::cell::OnceCell<Adjacency>,
) -> FxHashSet<u32> {
    let reverse = index.get_or_init(|| {
        let mut reverse = Adjacency::default();
        for (&from, edges) in graph {
            for &to in edges {
                reverse.entry(to).or_default().push(from);
            }
        }
        reverse
    });
    let mut seen = FxHashSet::default();
    let mut stack = vec![target];
    seen.insert(target);
    while let Some(node) = stack.pop() {
        if let Some(parents) = reverse.get(&node) {
            for &parent in parents {
                if seen.insert(parent) {
                    stack.push(parent);
                }
            }
        }
    }
    seen
}

/// Bounded Disjunctive Path-Splitting Symbolic Verifier (`ExplodedGraph`-style).
/// Explores CFG paths from `null_cfg` (where `var` was explicitly initialized to `NULL`/`nullptr`)
/// to `deref_cfg`, maintaining per-path symbolic branch constraints (`RelConstraint`) and pruning
/// infeasible correlated branches via Z3 `check_path_feasible`.
/// Returns `true` iff there exists at least one Z3-feasible path reaching `deref_cfg` on which
/// `var` was NEVER assigned a non-null value.
fn disjunctive_null_path_feasible(
    null_cfg: u32,
    deref_cfg: u32,
    var: &str,
    cfg_adj: &FxHashMap<u32, Vec<u32>>,
    reverse_cfg: &std::cell::OnceCell<Adjacency>,
    fn_conds: &[&PathCondMeta],
    nonnull_ptr_assigns: &FxHashMap<u32, Vec<&str>>,
    ast_parent: &[u32],
    fn_id: u32,
    s: &TuShard,
) -> bool {
    let relevant = predecessors_of(deref_cfg, cfg_adj, reverse_cfg);
    if !relevant.contains(&null_cfg) {
        return false;
    }
    let mut cond_by_edge: FxHashMap<(u32, u32), Vec<&PathCondMeta>> = FxHashMap::default();
    let mut cond_by_branch: FxHashMap<u32, Vec<&PathCondMeta>> = FxHashMap::default();
    for &pc in fn_conds {
        if pc.target_node != pc.branch_node {
            cond_by_edge.entry((pc.branch_node, pc.target_node)).or_default().push(pc);
        } else {
            cond_by_branch.entry(pc.branch_node).or_default().push(pc);
        }
    }

    let push_pc_rel = |pc: &PathCondMeta, rels: &mut Vec<RelConstraint>| {
        let l = s.symbol_str(pc.lhs_sym);
        if l.is_empty() {
            return;
        }
        let r = if pc.rhs_sym == u32::MAX { None } else { Some(s.symbol_str(pc.rhs_sym)) };
        match (pc.op, r) {
            (0, None) => rels.push(RelConstraint::VarLtConst(l.to_string(), pc.const_val)),
            (1, None) => rels.push(RelConstraint::VarLeConst(l.to_string(), pc.const_val)),
            (2, None) => rels.push(RelConstraint::VarGtConst(l.to_string(), pc.const_val)),
            (3, None) => rels.push(RelConstraint::VarGeConst(l.to_string(), pc.const_val)),
            (4, None) => rels.push(RelConstraint::VarEqConst(l.to_string(), pc.const_val)),
            (5, None) => rels.push(RelConstraint::VarNeConst(l.to_string(), pc.const_val)),
            (6, None) => rels.push(RelConstraint::VarNeConst(l.to_string(), 0)),
            (7, None) => rels.push(RelConstraint::VarEqConst(l.to_string(), 0)),
            (0, Some(rv)) => rels.push(RelConstraint::VarSubVarLe(l.to_string(), rv.to_string(), -1)),
            (1, Some(rv)) => rels.push(RelConstraint::VarSubVarLe(l.to_string(), rv.to_string(), 0)),
            (2, Some(rv)) => rels.push(RelConstraint::VarSubVarLe(rv.to_string(), l.to_string(), -1)),
            (3, Some(rv)) => rels.push(RelConstraint::VarSubVarLe(rv.to_string(), l.to_string(), 0)),
            (4, Some(rv)) => {
                rels.push(RelConstraint::VarSubVarLe(l.to_string(), rv.to_string(), 0));
                rels.push(RelConstraint::VarSubVarLe(rv.to_string(), l.to_string(), 0));
            }
            _ => {}
        }
    };

    // Seed initial path conditions from AST-enclosing branch targets of `null_cfg`
    // (e.g., `if (cond) p = NULL;` carries `cond != 0` so correlated `if (!cond) *p;` is UNSAT).
    let mut init_rels: Vec<RelConstraint> = Vec::new();
    let mut anc_nodes: FxHashSet<u32> = FxHashSet::default();
    let mut cur_anc = null_cfg;
    for _ in 0..32 {
        anc_nodes.insert(cur_anc);
        let par = ast_parent.get(cur_anc as usize).copied().unwrap_or(u32::MAX);
        if par == u32::MAX || par == fn_id || par == cur_anc {
            break;
        }
        cur_anc = par;
    }
    for &pc in fn_conds {
        if pc.target_node != pc.branch_node && anc_nodes.contains(&pc.target_node) {
            push_pc_rel(pc, &mut init_rels);
        }
    }

    use crate::frontier::{Admission, Frontier};
    let mut atoms = FxHashMap::default();
    let mut intern = |rels: &[RelConstraint]| -> Vec<usize> {
        rels.iter().map(|rel| {
            let id = atoms.len();
            *atoms.entry(rel.clone()).or_insert(id)
        }).collect()
    };
    let mut admissions: FxHashMap<(u32, bool), Frontier> = FxHashMap::default();
    admissions.entry((null_cfg, true)).or_default().admit(intern(&init_rels), 4);
    let mut wl = VecDeque::from([(null_cfg, true, init_rels)]);
    let mut budget = crate::budget::GraphBudget::new(relevant.len());
    while let Some((u, is_null, rels)) = wl.pop_front() {
        if budget.exhausted() {
            // Budget exhausted -> fail safe (do not report noisy FP)
            return false;
        }
        let Some(succs) = cfg_adj.get(&u) else {
            continue;
        };
        for &w in succs {
            if !relevant.contains(&w) {
                continue;
            }
            let mut next_rels = rels.clone();
            let mut added_cond = false;
            if let Some(pcs) = cond_by_edge.get(&(u, w)).or_else(|| cond_by_branch.get(&u)) {
                for &pc in pcs {
                    if pc.target_node == w || pc.target_node == u {
                        push_pc_rel(pc, &mut next_rels);
                        added_cond = true;
                    }
                }
            } else {
                // Fallthrough edge of `if (cond) { ... }` (no explicit `else` block): taking `w != then_target`
                // must satisfy `!cond`!
                for &pc in fn_conds {
                    if pc.branch_node == u && pc.target_node != u && pc.target_node != w && pc.is_true_branch == 1 {
                        let neg_op = match pc.op {
                            0 => 3, // < -> >=
                            1 => 2, // <= -> >
                            2 => 1, // > -> <=
                            3 => 0, // >= -> <
                            4 => 5, // == -> !=
                            5 => 4, // != -> ==
                            6 => 7, // != 0 -> == 0
                            7 => 6, // == 0 -> != 0
                            other => other,
                        };
                        let mut neg_pc = *pc;
                        neg_pc.op = neg_op;
                        push_pc_rel(&neg_pc, &mut next_rels);
                        added_cond = true;
                    }
                }
            }
            if added_cond && !rels.is_empty() && next_rels.len() <= 24 {
                fn rel_vars(r: &RelConstraint) -> (&str, Option<&str>) {
                    match r {
                        RelConstraint::VarLtConst(v, _)
                        | RelConstraint::VarLeConst(v, _)
                        | RelConstraint::VarGtConst(v, _)
                        | RelConstraint::VarGeConst(v, _)
                        | RelConstraint::VarEqConst(v, _)
                        | RelConstraint::VarNeConst(v, _)
                        | RelConstraint::BitMaskBound(v, _)
                        | RelConstraint::RightShiftBound(v, _, _)
                        | RelConstraint::UnsignedRange(v, _) => (v.as_str(), None),
                        RelConstraint::VarSubVarLe(a, b, _) => (a.as_str(), Some(b.as_str())),
                    }
                }
                let shares_var = next_rels[rels.len()..].iter().any(|nr| {
                    let (na, nb) = rel_vars(nr);
                    rels.iter().any(|pr| {
                        let (pa, pb) = rel_vars(pr);
                        na == pa
                            || Some(na) == pb
                            || nb.is_some_and(|x| x == pa || Some(x) == pb)
                    })
                });
                if shares_var && check_path_feasible(&next_rels) == FeasibilityResult::Unsat {
                    continue;
                }
            }
            // If the branch explicitly proved `var != 0`, `var` cannot be null on this edge
            let branch_asserts_nonnull = cond_by_edge
                .get(&(u, w))
                .or_else(|| cond_by_branch.get(&u))
                .is_some_and(|pcs| {
                    pcs.iter().any(|pc| {
                        (pc.target_node == w || pc.target_node == u)
                            && s.symbol_str(pc.lhs_sym) == var
                            && (pc.op == 6 || (pc.op == 5 && pc.const_val == 0))
                    })
                });
            let mut next_null = if branch_asserts_nonnull { false } else { is_null };
            if next_null
                && w != null_cfg
                && nonnull_ptr_assigns
                    .get(&w)
                    .is_some_and(|vs| vs.contains(&var))
            {
                next_null = false;
            }
            if w == deref_cfg {
                if next_null {
                    return true;
                }
                continue;
            }
            // False is absorbing, and can never satisfy the target predicate.
            if !next_null {
                continue;
            }
            let states = admissions.entry((w, next_null)).or_default();
            match states.admit(intern(&next_rels), 4) {
                Admission::New => wl.push_back((w, next_null, next_rels)),
                Admission::Limit => budget.note_node_limit(),
                Admission::Equivalent => budget.note_merge(true),
                Admission::Covered => budget.note_merge(false),
            }
        }
    }
    false
}


/// Bounded Exploded Graph over `(cfg_node, ptr_state, path_rels)` for heap-allocated pointers:
/// Starts at `alloc_cfg` with symbolic constraint `var == 0` (allocation returned NULL) and checks
/// whether any Z3-feasible CFG path reaches `deref_cfg` without `var != 0` guard or non-null reassignment.
/// Returns `true` if a NULL-deref path is feasible (or exploration budget exhausted); `false` iff proven safe.
fn heap_null_path_feasible(
    alloc_cfg: u32,
    deref_cfg: u32,
    var: &str,
    cfg_adj: &FxHashMap<u32, Vec<u32>>,
    fn_conds: &[&PathCondMeta],
    nonnull_ptr_assigns: &FxHashMap<u32, Vec<&str>>,
    s: &TuShard,
) -> bool {
    let mut cond_by_edge: FxHashMap<(u32, u32), Vec<&PathCondMeta>> = FxHashMap::default();
    let mut cond_by_branch: FxHashMap<u32, Vec<&PathCondMeta>> = FxHashMap::default();
    for &pc in fn_conds {
        if pc.target_node != pc.branch_node {
            cond_by_edge.entry((pc.branch_node, pc.target_node)).or_default().push(pc);
        } else {
            cond_by_branch.entry(pc.branch_node).or_default().push(pc);
        }
    }

    let push_pc_rel = |pc: &PathCondMeta, rels: &mut Vec<RelConstraint>| {
        let l = s.symbol_str(pc.lhs_sym);
        if l.is_empty() {
            return;
        }
        let r = if pc.rhs_sym == u32::MAX { None } else { Some(s.symbol_str(pc.rhs_sym)) };
        match (pc.op, r) {
            (0, None) => rels.push(RelConstraint::VarLtConst(l.to_string(), pc.const_val)),
            (1, None) => rels.push(RelConstraint::VarLeConst(l.to_string(), pc.const_val)),
            (2, None) => rels.push(RelConstraint::VarGtConst(l.to_string(), pc.const_val)),
            (3, None) => rels.push(RelConstraint::VarGeConst(l.to_string(), pc.const_val)),
            (4, None) => rels.push(RelConstraint::VarEqConst(l.to_string(), pc.const_val)),
            (5, None) => rels.push(RelConstraint::VarNeConst(l.to_string(), pc.const_val)),
            (6, None) => rels.push(RelConstraint::VarNeConst(l.to_string(), 0)),
            (7, None) => rels.push(RelConstraint::VarEqConst(l.to_string(), 0)),
            (0, Some(rv)) => rels.push(RelConstraint::VarSubVarLe(l.to_string(), rv.to_string(), -1)),
            (1, Some(rv)) => rels.push(RelConstraint::VarSubVarLe(l.to_string(), rv.to_string(), 0)),
            (2, Some(rv)) => rels.push(RelConstraint::VarSubVarLe(rv.to_string(), l.to_string(), -1)),
            (3, Some(rv)) => rels.push(RelConstraint::VarSubVarLe(rv.to_string(), l.to_string(), 0)),
            (4, Some(rv)) => {
                rels.push(RelConstraint::VarSubVarLe(l.to_string(), rv.to_string(), 0));
                rels.push(RelConstraint::VarSubVarLe(rv.to_string(), l.to_string(), 0));
            }
            _ => {}
        }
    };

    if !cfg_adj.contains_key(&alloc_cfg) {
        return true; // Unlinked CFG node -> conservative (cannot prove unreachable)
    }
    let init_rels = vec![RelConstraint::VarEqConst(var.to_string(), 0)];
    let mut wl: VecDeque<(u32, Vec<RelConstraint>)> = VecDeque::new();
    let mut visited_count: FxHashMap<u32, u8> = FxHashMap::default();
    wl.push_back((alloc_cfg, init_rels));
    visited_count.insert(alloc_cfg, 1);

    let mut steps = 0usize;
    while let Some((u, rels)) = wl.pop_front() {
        steps += 1;
        if crate::budget::exceeded(crate::budget::Pass::Path6, steps, 256) {
            return true; // Budget exhausted -> conservative
        }
        let Some(succs) = cfg_adj.get(&u) else {
            continue;
        };
        for &w in succs {
            let mut next_rels = rels.clone();
            let mut added_cond = false;
            if let Some(pcs) = cond_by_edge.get(&(u, w)).or_else(|| cond_by_branch.get(&u)) {
                for &pc in pcs {
                    if pc.target_node == w || pc.target_node == u {
                        push_pc_rel(pc, &mut next_rels);
                        added_cond = true;
                    }
                }
            } else {
                // Fallthrough / else edge of `if (cond)`
                for &pc in fn_conds {
                    if pc.branch_node == u && pc.target_node != u && pc.target_node != w && pc.is_true_branch == 1 {
                        let neg_op = match pc.op {
                            0 => 3, 1 => 2, 2 => 1, 3 => 0,
                            4 => 5, 5 => 4, 6 => 7, 7 => 6,
                            other => other,
                        };
                        let mut neg_pc = *pc;
                        neg_pc.op = neg_op;
                        push_pc_rel(&neg_pc, &mut next_rels);
                        added_cond = true;
                    }
                }
            }
            // Fast syntactic contradiction check: if any new constraint asserts `var != 0` (or `var > 0` / `var < 0`), prune immediately!
            let direct_nonnull = next_rels[rels.len()..].iter().any(|r| match r {
                RelConstraint::VarNeConst(v, 0) if v == var => true,
                RelConstraint::VarGtConst(v, c) if v == var && *c >= 0 => true,
                RelConstraint::VarGeConst(v, c) if v == var && *c > 0 => true,
                RelConstraint::VarLtConst(v, c) if v == var && *c <= 0 => true,
                RelConstraint::VarLeConst(v, c) if v == var && *c < 0 => true,
                RelConstraint::VarEqConst(v, c) if v == var && *c != 0 => true,
                _ => false,
            });
            if direct_nonnull {
                continue;
            }
            if added_cond && next_rels.len() <= 24 {
                if check_path_feasible(&next_rels) == FeasibilityResult::Unsat {
                    continue;
                }
            }
            if w == deref_cfg {
                return true;
            }
            // Non-null reassignment kills the NULL state along this path
            if nonnull_ptr_assigns.get(&w).is_some_and(|vs| vs.contains(&var)) {
                continue;
            }
            let cnt = visited_count.entry(w).or_insert(0);
            if *cnt < 4 {
                *cnt += 1;
                wl.push_back((w, next_rels));
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::points_to::solve_andersen_points_to;
    use cpg_builder::{CallSiteMeta, GuardMeta, PtrConstraint, TuShardBuilder};
    use cpg_core::{EdgeLayer, NodeFlags, NodeKind, Span, SymbolId};

    #[test]
    fn reverse_reachability_handles_cycles_and_reuses_index() {
        let mut graph = Adjacency::default();
        graph.insert(1, vec![2, 3]);
        graph.insert(2, vec![1, 4]);
        graph.insert(3, vec![3]);
        let reverse = std::cell::OnceCell::new();
        let nodes = predecessors_of(4, &graph, &reverse);
        assert_eq!(nodes, [1, 2, 4].into_iter().collect());
        assert_eq!(predecessors_of(7, &graph, &reverse).len(), 1);
    }

    #[test]
    fn loop_realloc_and_static_nonzero_param_suppress_false_positives() {
        let mut b = TuShardBuilder::with_capacity("loop_static.c", 16, 16);
        let tu = b.add_node(NodeKind::TranslationUnit, NodeFlags::IS_DEFINITION, SymbolId::NONE, SymbolId::NONE, Span { file_id: 0, start_byte: 0, len: 100 });

        // 1. Function with loop-local malloc + free (no Double-Free)
        let f1_sym = b.intern("loop_alloc_free");
        let f1 = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, f1_sym, SymbolId::NONE, Span { file_id: 0, start_byte: 0, len: 50 });
        b.add_edge(EdgeLayer::Ast, tu, f1);
        let loop_n = b.add_node(NodeKind::LoopStmt, NodeFlags::NONE, SymbolId::NONE, SymbolId::NONE, Span { file_id: 0, start_byte: 10, len: 30 });
        let p_sym_id = b.intern("p");
        let free_sym_id = b.intern("free");
        let alloc_n = b.add_node(NodeKind::VarDecl, NodeFlags::NONE, p_sym_id, SymbolId::NONE, Span { file_id: 0, start_byte: 15, len: 10 });
        let free_n = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, free_sym_id, SymbolId::NONE, Span { file_id: 0, start_byte: 28, len: 7 });
        b.add_edge(EdgeLayer::Ast, f1, loop_n);
        b.add_edge(EdgeLayer::Ast, loop_n, alloc_n);
        b.add_edge(EdgeLayer::Ast, loop_n, free_n);
        b.add_edge(EdgeLayer::Cfg, f1, loop_n);
        b.add_edge(EdgeLayer::Cfg, loop_n, alloc_n);
        b.add_edge(EdgeLayer::Cfg, alloc_n, free_n);
        b.add_edge(EdgeLayer::Cfg, free_n, loop_n);

        let p_sym = b.intern("p").0;
        let h_sym = b.intern("heap@0:15").0;
        b.add_ptr_constraint(PtrConstraint { node_id: alloc_n.0, enclosing_fn: f1.0, lhs_sym: p_sym, rhs_sym: h_sym, field_sym: u32::MAX, kind: 4, _pad: [0; 3] });
        b.add_guard_meta(GuardMeta { const_val: 0, node_id: free_n.0, enclosing_fn: f1.0, var_sym: p_sym, aux_sym: u32::MAX, kind: 4, is_guarded: 0, _pad: [0; 6] });

        // 2. static helper called only with sizeof(...) -> no DivZero
        let f2_sym = b.intern("dump_align");
        let f2 = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION | NodeFlags::IS_STATIC, f2_sym, SymbolId::NONE, Span { file_id: 0, start_byte: 51, len: 30 });
        b.add_edge(EdgeLayer::Ast, tu, f2);
        let align_sym = b.intern("align");
        let p_align = b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, align_sym, SymbolId::NONE, Span { file_id: 0, start_byte: 55, len: 5 });
        b.add_edge(EdgeLayer::Ast, f2, p_align);
        let rem_sym = b.intern("%");
        let div_n = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, rem_sym, SymbolId::NONE, Span { file_id: 0, start_byte: 65, len: 5 });
        b.add_edge(EdgeLayer::Ast, f2, div_n);
        b.add_edge(EdgeLayer::Cfg, f2, div_n);
        b.add_guard_meta(GuardMeta { const_val: NO_INT_VAL, node_id: div_n.0, enclosing_fn: f2.0, var_sym: align_sym.0, aux_sym: u32::MAX, kind: 3, is_guarded: 0, _pad: [0; 6] });

        let caller_sym = b.intern("caller");
        let caller = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, caller_sym, SymbolId::NONE, Span { file_id: 0, start_byte: 82, len: 18 });
        let call_n = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, f2_sym, SymbolId::NONE, Span { file_id: 0, start_byte: 88, len: 10 });
        b.add_edge(EdgeLayer::Ast, tu, caller);
        b.add_edge(EdgeLayer::Ast, caller, call_n);
        let sizeof_sym = b.intern("sizeof(int)").0;
        b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL,
            arg1_int: NO_INT_VAL,
            arg2_int: NO_INT_VAL,
            call_node: call_n.0,
            enclosing_fn: caller.0,
            callee_sym: f2_sym.0,
            arg0_sym: sizeof_sym,
            arg1_sym: u32::MAX,
            arg2_sym: u32::MAX,
            is_indirect: 0,
            _pad: [0; 7],
        });

        let shards = vec![b.finish()];
        let andersen = solve_andersen_points_to(&shards);
        let lib_db = LibraryModelDb::builtin();
        let summaries = FunctionSummaries::default();
        let rep = run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &["loop_static.c".to_string()]);
        assert_eq!(rep.uaf_double_free_findings, 0, "loop-local alloc+free must not trigger Double-Free");
        assert_eq!(rep.div_zero_findings, 0, "static fn always called with sizeof(...) must not trigger DivZero");
    }

    /// Migrated from `config_struct_field_divisor_is_suppressed_while_local_div_remains_flagged`:
    /// Previously, struct field divisors whose names matched keywords like `size`/`count`/`width`
    /// were silently suppressed regardless of value. Under the value-based specification:
    /// 1. Unknown/unconstrained struct fields are NOT suppressed by name and receive `Confidence::Low`
    ///    consistently across all field names (`read_size`, `d`, `count`, `width`, `value`).
    /// 2. Guarded / proven-nonzero fields are suppressed regardless of name.
    /// 3. Zero-assigned fields are flagged with `Confidence::May`/`Must` regardless of name.
    #[test]
    fn struct_field_divisor_uses_value_evidence_not_field_name() {
        for field_name in ["lfs->cfg->read_size", "a.d", "a.count", "a.width", "a.value"] {
            // (a) Unknown value -> Low confidence finding, never suppressed by field name
            let mut b = TuShardBuilder::with_capacity("cfg_div.c", 16, 16);
            let sp = Span { file_id: 0, start_byte: 0, len: 10 };
            let tu = b.add_node(NodeKind::TranslationUnit, NodeFlags::IS_DEFINITION, SymbolId::NONE, SymbolId::NONE, sp);
            let f_sym = b.intern("calc");
            let f = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, f_sym, SymbolId::NONE, sp);
            let div_sym = b.intern("/");
            let div_unk = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, div_sym, SymbolId::NONE, sp);
            let div_grd = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, div_sym, SymbolId::NONE, sp);
            b.add_edge(EdgeLayer::Ast, tu, f);
            b.add_edge(EdgeLayer::Ast, f, div_unk);
            b.add_edge(EdgeLayer::Ast, f, div_grd);
            b.add_edge(EdgeLayer::Cfg, f, div_unk);
            b.add_edge(EdgeLayer::Cfg, div_unk, div_grd);
            let fld_sym = b.intern(field_name).0;
            let grd_sym = b.intern("b.guarded_field").0;
            b.add_guard_meta(GuardMeta {
                const_val: NO_INT_VAL, node_id: div_unk.0, enclosing_fn: f.0,
                var_sym: fld_sym, aux_sym: u32::MAX, kind: 3, is_guarded: 0, _pad: [0; 6],
            });
            b.add_guard_meta(GuardMeta {
                const_val: NO_INT_VAL, node_id: div_grd.0, enclosing_fn: f.0,
                var_sym: grd_sym, aux_sym: u32::MAX, kind: 3, is_guarded: 1, _pad: [0; 6],
            });
            let shards = vec![b.finish()];
            let andersen = solve_andersen_points_to(&shards);
            let rep = run_path_sensitive_checks_with_db(
                &shards, &andersen, &FunctionSummaries::default(), &LibraryModelDb::builtin(), &["cfg_div.c".to_string()],
            );
            assert_eq!(rep.div_zero_findings, 1, "field `{field_name}` unknown must emit 1 finding, got {:?}", rep.findings);
            assert_eq!(rep.findings[0].confidence, Confidence::Low, "field `{field_name}` unknown must have Low confidence regardless of field name");
        }
    }
}

fn is_const_nonzero_divisor(raw: &str) -> bool {
    let mut s = raw.trim().trim_matches(|c| c == '(' || c == ')').trim();
    if s.is_empty() {
        return false;
    }
    // Unwrap C++ functional / static casts around literals (e.g. `double(1_MiB)`, `static_cast<double>(1000)`)
    if let Some(lp) = s.find('(') {
        if s.ends_with(')') {
            let prefix = s[..lp].trim();
            if matches!(
                prefix,
                "double" | "float" | "int" | "long" | "unsigned" | "size_t"
                    | "int64_t" | "uint64_t" | "int32_t" | "uint32_t"
            ) || prefix.starts_with("static_cast<") {
                s = s[lp + 1..s.len() - 1].trim();
            }
        }
    }
    if s.is_empty() {
        return false;
    }
    // Strip ISO C++14 digit separators (`10'000'000`) and ISO C++11 user-defined numeric literal suffix (`1_MiB`, `1000_ms`)
    let clean_owned: String = s.chars().filter(|&c| c != '\'').collect();
    let clean_s = clean_owned.as_str();
    let udl_prefix = if clean_s.as_bytes()[0].is_ascii_digit() {
        clean_s.split('_').next().unwrap_or(clean_s)
    } else {
        clean_s
    };
    // Strip C numeric suffixes (`u`, `l`, `f`, `UL`, `ULL`, etc.) and check numeric / scientific literals (`1e9`, `1e6`, `1000.0`)
    let num_part = udl_prefix.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L' | 'f' | 'F'));
    if !num_part.is_empty() {
        if let Some(hex) = num_part.strip_prefix("0x").or_else(|| num_part.strip_prefix("0X")) {
            if let Ok(v) = u64::from_str_radix(hex, 16) {
                return v != 0;
            }
        } else if num_part.as_bytes()[0].is_ascii_digit() || num_part.as_bytes()[0] == b'.' {
            if let Ok(v) = num_part.parse::<f64>() {
                return v != 0.0 && v.is_finite();
            }
        }
    }
    // Compile-time constant macros (ALL_CAPS with >=2 uppercase letters, or RTOS tick/config macros)
    if s.starts_with("portTICK_") || s.starts_with("config") && s.chars().any(|c| c == '_') {
        return true;
    }
    if matches!(s, "getpagesize" | "getpagesize()" | "sysconf(_SC_CLK_TCK)") {
        return true;
    }
    let has_ident_chars = s.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
    let upper_count = s.chars().filter(|c| c.is_ascii_uppercase()).count();
    if has_ident_chars && (upper_count >= 3 || (upper_count >= 2 && s.contains('_'))) {
        return true;
    }
    false
}
