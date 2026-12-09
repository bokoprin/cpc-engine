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
    check_path_feasible, infer_bitmask_or_shift_bounds, FeasibilityResult, RelConstraint,
};
use crate::summary::FunctionSummaries;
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

    let per_tu: Vec<PathCheckReport> = shards
        .par_iter()
        .enumerate()
        .map(|(tu_idx, s)| {
            analyze_tu_path_sensitive(s, node_bases[tu_idx], tu_idx, andersen, summaries, lib_db, tu_files)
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
    lib_db: &LibraryModelDb,
    tu_files: &[String],
) -> PathCheckReport {
    let mut report = PathCheckReport::default();
    let file_uri = tu_files
        .get(tu_idx)
        .cloned()
        .unwrap_or_else(|| s.tu_name.clone());
    let n = s.num_nodes();

    let mut ast_parent = vec![u32::MAX; n];
    if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l) {
        for &(src, dst) in &s.edges[pos].1 {
            if (dst as usize) < n {
                ast_parent[dst as usize] = src;
            }
        }
    }

    let mut cfg_adj: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut is_cfg_node: FxHashSet<u32> = FxHashSet::default();
    if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Cfg.as_u32(), |(l, _)| *l) {
        for &(src, dst) in &s.edges[pos].1 {
            cfg_adj.entry(src).or_default().push(dst);
            is_cfg_node.insert(src);
            is_cfg_node.insert(dst);
        }
    }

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
            if summaries.frees_param.contains_key(cname)
                || summaries.returns_heap.contains(cname)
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

    let mut heap_alloc_vars_by_fn: FxHashMap<u32, FxHashSet<&str>> = FxHashMap::default();
    let mut alloc_reassigns_by_fn: FxHashMap<u32, Vec<(u32, &str)>> = FxHashMap::default();
    for &pc in &s.ptr_constraints {
        if pc.kind == 4 && pc.enclosing_fn != u32::MAX {
            let v = s.symbol_str(pc.lhs_sym);
            if !v.is_empty() {
                alloc_reassigns_by_fn
                    .entry(pc.enclosing_fn)
                    .or_default()
                    .push((pc.node_id, v));
                if s.symbol_str(pc.rhs_sym).starts_with("heap@") {
                    heap_alloc_vars_by_fn.entry(pc.enclosing_fn).or_default().insert(v);
                }
            }
        }
    }

    let mut fn_params_by_fn: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
    for nid in 0..n {
        if s.node_kind[nid] == NodeKind::ParamDecl.as_u8() {
            let p = ast_parent[nid];
            if p != u32::MAX {
                let pk = s.node_kind[p as usize];
                if pk == NodeKind::FunctionDecl.as_u8() || pk == NodeKind::MethodDecl.as_u8() {
                    let pname = s.symbol_str(s.node_sym[nid].0);
                    fn_params_by_fn.entry(p).or_default().push(pname);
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
        let mut cfg_reassigns: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
        if let Some(allocs) = alloc_reassigns_by_fn.get(&fn_id) {
            for &(nid, v) in allocs {
                cfg_reassigns.entry(lift_to_cfg(nid)).or_default().push(v);
            }
        }
        let mut cfg_derefs: FxHashMap<u32, Vec<(&str, u32, u8)>> = FxHashMap::default();
        let mut local_heap_vars: FxHashSet<&str> = heap_alloc_vars_by_fn
            .get(&fn_id)
            .cloned()
            .unwrap_or_default();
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

        // First collect FixedArrayDecl sizes so library buffer_write checks can use them
        for &idx in &indices {
            let gm = &s.guard_metas[idx];
            if gm.kind == 5 {
                let v = s.symbol_str(gm.var_sym);
                if !v.is_empty() {
                    array_sizes.insert(v, gm.const_val);
                }
            }
        }

        // Interprocedural summary + LibraryModelDb injection
        if let Some(cidxs) = calls_by_fn.get(&fn_id) {
            for &ci in cidxs {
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

                if let Some(pidxs) = summaries.frees_param.get(cname) {
                    for &pidx in pidxs {
                        let arg_v = get_arg_sym_at(pidx);
                        if !arg_v.is_empty() {
                            cfg_frees
                                .entry(lift_to_cfg(cs.call_node))
                                .or_default()
                                .push((arg_v, cs.call_node));
                        }
                    }
                }
                if summaries.returns_heap.contains(cname) && !summaries.nonnull_returns.contains(cname) {
                    let parent = ast_parent[cs.call_node as usize];
                    if parent != u32::MAX {
                        let psym = s.symbol_str(s.node_sym[parent as usize].0);
                        if !psym.is_empty() && !matches!(psym, "=" | "==") {
                            local_heap_vars.insert(psym);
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
                        cfg_frees.entry(lift_to_cfg(gm.node_id)).or_default().push((v, gm.node_id));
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
                        } else if gm.const_val == 2 {
                            nonnull_reassigned_vars.remove(v);
                            local_heap_vars.insert(v);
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
                        let is_local_or_param = scoped_var_by_fn.contains_key(&(fn_id, v));
                        let pts_has_heap = scoped_v_key
                            .as_deref()
                            .and_then(|k| andersen.pts.get(k))
                            .is_some_and(|set| set.iter().any(|t| t.starts_with("heap@")))
                            || (!is_local_or_param
                                && andersen
                                    .pts
                                    .get(v)
                                    .is_some_and(|set| set.iter().any(|t| t.starts_with("heap@"))));
                        let is_heap_ptr = (local_heap_vars.contains(v) || pts_has_heap)
                            && !raii_managed_vars.contains(v)
                            && !nonnull_reassigned_vars.contains(v);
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
                            if gm.is_guarded == 1 || zone_nonnull {
                                report.guarded_false_positives_suppressed += 1;
                                if zone_nonnull {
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
                        if v.contains("sizeof") {
                            report.guarded_false_positives_suppressed += 1;
                            continue;
                        }
                        let zone_ref = zone_states.get(&lift_to_cfg(gm.node_id));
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
                        let config_field_safe =
                            is_config_struct_divisor_field(v) && !zero_assigned_vars.contains(v);
                        if gm.is_guarded == 1 || zone_safe || static_param_nonzero || config_field_safe {
                            report.guarded_false_positives_suppressed += 1;
                            if zone_safe {
                                report.abstract_interp_suppressed += 1;
                            }
                            if zone_smt_safe || bitmask_safe {
                                report.z3_smt_verified += 1;
                            }
                        } else if reported_div_zero_vars.insert(v) {
                            report.div_zero_findings += 1;
                            report.findings.push(
                                Finding::new(
                                    "CWE-369-DIV-ZERO",
                                    format!(
                                        "Unguarded division/modulo by `{}` without dominating zero/bounds check",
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
                _ => {}
            }
        }

        // Alias-aware forward CFG worklist for UAF & Double-Free
        if !cfg_frees.is_empty() {
            // Map cfg_node -> map of freed variable -> free origin node_id
            let mut in_freed: FxHashMap<u32, FxHashMap<&str, u32>> = FxHashMap::default();
            let mut visited_once: FxHashSet<u32> = FxHashSet::default();
            let mut wl: VecDeque<u32> = VecDeque::new();
            wl.push_back(fn_id);
            in_freed.entry(fn_id).or_default();

            let mut steps = 0usize;
            while let Some(u) = wl.pop_front() {
                visited_once.insert(u);
                steps += 1;
                if steps > 50_000 {
                    break;
                }
                let mut out_map = in_freed.get(&u).cloned().unwrap_or_default();

                // Strong kill: reassignment revives pointer AND clears member paths rooted at `v` (`v->*`, `v.*`)
                if let Some(reassigned) = cfg_reassigns.get(&u) {
                    for &v in reassigned {
                        out_map.remove(v);
                        out_map.retain(|k, _| {
                            !(k.starts_with(v)
                                && (k.as_bytes().get(v.len()) == Some(&b'.')
                                    || k[v.len()..].starts_with("->")))
                        });
                    }
                }
                // Gen: free(v) marks v AND its scoped Andersen aliases (same function scope) as Freed
                if let Some(frees) = cfg_frees.get(&u) {
                    let fn_prefix = format!("{}::", scoped_fn_name);
                    for &(v, orig_nid) in frees {
                        out_map.insert(v, orig_nid);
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
                        if let Some(ref sk) = scoped_v {
                            for alias in andersen.aliases_of(sk) {
                                if let Some(short) = alias.strip_prefix(&fn_prefix) {
                                    out_map.entry(short).or_insert(orig_nid);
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
                        if entry.len() > prev_len || !visited_once.contains(&w) {
                            wl.push_back(w);
                        }
                    }
                }
            }

            let all_reassigned_in_fn: FxHashSet<&str> = cfg_reassigns
                .values()
                .flat_map(|vs| vs.iter().copied())
                .collect();
            let var_or_base_reassigned = |var: &str| -> bool {
                if all_reassigned_in_fn.contains(var) {
                    return true;
                }
                let base = var.split("->").next().unwrap_or(var).split('.').next().unwrap_or(var);
                if !base.is_empty() && all_reassigned_in_fn.contains(base) {
                    return true;
                }
                if let Some(lb) = var.find('[') {
                    if let Some(rb) = var[lb + 1..].find(']') {
                        let idx = var[lb + 1..lb + 1 + rb].trim();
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
                            // Loop traversal (`for (p = head; p; p = next) free(p);`) frees distinct objects each iteration
                            if first_free_nid == orig_nid && var_or_base_reassigned(v) {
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
                            if reported_uaf.insert((orig_nid, v)) && reported_uaf_var.insert(v) {
                                let sp = s.node_span[orig_nid as usize];
                                let fsp = s.node_span[free_nid as usize];
                                report.uaf_double_free_findings += 1;
                                report.findings.push(
                                    Finding::new(
                                        "CWE-416-UAF",
                                        format!(
                                            "CFG-reachable use-after-free: dereference of `{}` after free()",
                                            v
                                        ),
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
                                            message: format!("Pointer `{}` freed here", v),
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

fn is_config_struct_divisor_field(expr: &str) -> bool {
    if !expr.contains("->") && !expr.contains('.') {
        return false;
    }
    let field = expr
        .rsplit("->")
        .next()
        .unwrap_or(expr)
        .rsplit('.')
        .next()
        .unwrap_or(expr)
        .trim()
        .to_ascii_lowercase();
    if field.is_empty() {
        return false;
    }
    const CONFIG_KEYWORDS: &[&str] = &[
        "size", "len", "cap", "count", "num", "max", "hz", "freq", "rate", "step",
        "width", "align", "block", "page", "slot", "bucket", "granularity", "interval",
        "period", "timeout", "retry", "cache", "lookahead", "inline", "cycles",
    ];
    CONFIG_KEYWORDS.iter().any(|kw| field.contains(kw))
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::points_to::solve_andersen_points_to;
    use cpg_builder::{CallSiteMeta, GuardMeta, PtrConstraint, TuShardBuilder};
    use cpg_core::{EdgeLayer, NodeFlags, NodeKind, Span, SymbolId};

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

    #[test]
    fn config_struct_field_divisor_is_suppressed_while_local_div_remains_flagged() {
        let mut b = TuShardBuilder::with_capacity("cfg_div.c", 16, 16);
        let sp = Span { file_id: 0, start_byte: 0, len: 10 };
        let tu = b.add_node(NodeKind::TranslationUnit, NodeFlags::IS_DEFINITION, SymbolId::NONE, SymbolId::NONE, sp);
        let f_sym = b.intern("calc");
        let f = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, f_sym, SymbolId::NONE, sp);
        let div_sym = b.intern("/");
        let div_cfg = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, div_sym, SymbolId::NONE, sp);
        let div_loc = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, div_sym, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, f);
        b.add_edge(EdgeLayer::Ast, f, div_cfg);
        b.add_edge(EdgeLayer::Ast, f, div_loc);
        b.add_edge(EdgeLayer::Cfg, f, div_cfg);
        b.add_edge(EdgeLayer::Cfg, div_cfg, div_loc);

        let cfg_field = b.intern("lfs->cfg->read_size").0;
        let loc_var = b.intern("n").0;
        b.add_guard_meta(GuardMeta {
            const_val: NO_INT_VAL, node_id: div_cfg.0, enclosing_fn: f.0,
            var_sym: cfg_field, aux_sym: u32::MAX, kind: 3, is_guarded: 0, _pad: [0; 6],
        });
        b.add_guard_meta(GuardMeta {
            const_val: NO_INT_VAL, node_id: div_loc.0, enclosing_fn: f.0,
            var_sym: loc_var, aux_sym: u32::MAX, kind: 3, is_guarded: 0, _pad: [0; 6],
        });

        let shards = vec![b.finish()];
        let andersen = solve_andersen_points_to(&shards);
        let rep = run_path_sensitive_checks_with_db(
            &shards, &andersen, &FunctionSummaries::default(), &LibraryModelDb::builtin(), &["cfg_div.c".to_string()],
        );
        assert_eq!(rep.div_zero_findings, 1, "expected only local `n` DivZero, got {:?}", rep.findings);
    }
}
