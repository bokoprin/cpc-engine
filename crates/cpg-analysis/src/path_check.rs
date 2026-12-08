use crate::points_to::AndersenResult;
use crate::smt_z3::{z3_check_feasible, LinearConstraint};
use crate::summary::FunctionSummaries;
use cpg_builder::{TuShard, NO_INT_VAL};
use cpg_core::{EdgeLayer, NodeId};
use cpg_io::Finding;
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
}

/// High-precision CFG-flow-sensitive & dominating-guard path analyzer:
/// 1. True intra-procedural CFG forward worklist for UAF (`CWE-416`) & Double-Free (`CWE-415`):
///    - Respects `return` branch termination (`if (err) { free(p); return; } ... free(p);` = 0 FP!)
///    - Respects strong-kill reassignments (`free(p); p = malloc(...);` = 0 FP!)
/// 2. True CFG-dominated guard path sensitivity (`gm.is_guarded == 1`) for NULL-deref (`CWE-476`)
///    and Div-by-Zero (`CWE-369`), suppressing guarded paths (`if (p != NULL)` / `if (!p) return;`)
/// 3. Constant-size Buffer OOB (`CWE-120`) for `memcpy`/`memmove`/`memset` into fixed arrays.
pub fn run_path_sensitive_checks(
    shards: &[TuShard],
    andersen: &AndersenResult,
    summaries: &FunctionSummaries,
    tu_files: &[String],
) -> PathCheckReport {
    let mut report = PathCheckReport::default();
    let mut node_base = 0u32;

    for (tu_idx, s) in shards.iter().enumerate() {
        let file_uri = tu_files
            .get(tu_idx)
            .cloned()
            .unwrap_or_else(|| s.tu_name.clone());
        let n = s.num_nodes();

        // Build AST parent map & CFG adjacency for this TU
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

        // Helper: lift any expression node up to its enclosing CFG statement node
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

        // Group GuardMeta by enclosing function
        let mut by_fn: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
        for (i, gm) in s.guard_metas.iter().enumerate() {
            if gm.enclosing_fn != u32::MAX {
                by_fn.entry(gm.enclosing_fn).or_default().push(i);
            }
        }

        // Also collect functions that have interprocedural wrapper_free calls even if no direct GuardMeta
        for &cs in &s.call_sites {
            if cs.enclosing_fn != u32::MAX {
                let cname = s.symbol_str(cs.callee_sym);
                if summaries.frees_param.contains_key(cname) || summaries.returns_heap.contains(cname) {
                    by_fn.entry(cs.enclosing_fn).or_default();
                }
            }
        }

        // Index call_sites by enclosing_fn for O(1) interprocedural summary lookup
        let mut calls_by_fn: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
        for (ci, cs) in s.call_sites.iter().enumerate() {
            if cs.enclosing_fn != u32::MAX {
                calls_by_fn.entry(cs.enclosing_fn).or_default().push(ci);
            }
        }

        for (fn_id, indices) in by_fn {
            let mut array_sizes: FxHashMap<&str, i64> = FxHashMap::default();
            let mut cfg_frees: FxHashMap<u32, Vec<(&str, u32)>> = FxHashMap::default();
            let mut cfg_reassigns: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
            let mut cfg_derefs: FxHashMap<u32, Vec<(&str, u32, u8)>> = FxHashMap::default();
            let mut local_heap_vars: FxHashSet<&str> = FxHashSet::default();

            // Interprocedural summary injection: wrapper_free(p) -> cfg_frees, p = wrapper_alloc() -> local_heap_vars
            if let Some(cidxs) = calls_by_fn.get(&fn_id) {
                for &ci in cidxs {
                    let cs = &s.call_sites[ci];
                    let cname = s.symbol_str(cs.callee_sym);
                    if let Some(pidxs) = summaries.frees_param.get(cname) {
                        for &pidx in pidxs {
                            let arg_raw = match pidx {
                                0 => cs.arg0_sym,
                                1 => cs.arg1_sym,
                                2 => cs.arg2_sym,
                                _ => u32::MAX,
                            };
                            let arg_v = s.symbol_str(arg_raw);
                            if !arg_v.is_empty() {
                                cfg_frees.entry(lift_to_cfg(cs.call_node)).or_default().push((arg_v, cs.call_node));
                            }
                        }
                    }
                    if summaries.returns_heap.contains(cname) {
                        // Find VarDecl/LHS receiving this call via AST parent
                        let parent = ast_parent[cs.call_node as usize];
                        if parent != u32::MAX {
                            let psym = s.symbol_str(s.node_sym[parent as usize].0);
                            if !psym.is_empty() && !matches!(psym, "=" | "==") {
                                local_heap_vars.insert(psym);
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
                    5 => {
                        if !v.is_empty() {
                            array_sizes.insert(v, gm.const_val);
                        }
                    }
                    6 => {
                        // MemCopySize OOB check
                        if gm.const_val != NO_INT_VAL && gm.const_val > 0 {
                            if let Some(&arr_sz) = array_sizes.get(v) {
                                if gm.const_val > arr_sz && z3_check_feasible(&[LinearConstraint::Eq(gm.const_val), LinearConstraint::Gt(arr_sz)]) {
                                    report.z3_smt_verified += 1;
                                    report.oob_findings += 1;
                                    report.findings.push(Finding {
                                        rule_id: "CWE-120-OOB".to_string(),
                                        message: format!(
                                            "Buffer overflow: write of {} bytes into fixed buffer `{}` of {} bytes",
                                            gm.const_val, v, arr_sz
                                        ),
                                        file_uri: file_uri.clone(),
                                        byte_offset: sp.start_byte,
                                        byte_length: sp.len,
                                        node_id: gnid,
                                    });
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
                        }
                    }
                    2 => {
                        if !v.is_empty() {
                            cfg_derefs
                                .entry(lift_to_cfg(gm.node_id))
                                .or_default()
                                .push((v, gm.node_id, gm.is_guarded));
                            // Path-sensitive NULL-deref check on heap-allocated pointers
                            let is_heap_ptr = local_heap_vars.contains(v)
                                || andersen
                                    .pts
                                    .get(v)
                                    .is_some_and(|set| set.iter().any(|t| t.starts_with("heap@")));
                            if is_heap_ptr {
                                if gm.is_guarded == 1 {
                                    report.guarded_false_positives_suppressed += 1;
                                } else {
                                    report.null_deref_findings += 1;
                                    report.findings.push(Finding {
                                        rule_id: "CWE-476-NULL-DEREF".to_string(),
                                        message: format!(
                                            "Unguarded dereference of heap-allocated pointer `{}` without dominating NULL check",
                                            v
                                        ),
                                        file_uri: file_uri.clone(),
                                        byte_offset: sp.start_byte,
                                        byte_length: sp.len,
                                        node_id: gnid,
                                    });
                                }
                            }
                        }
                    }
                    3 => {
                        // Path-sensitive Div-by-Zero check
                        if gm.const_val == 0 {
                            report.div_zero_findings += 1;
                            report.findings.push(Finding {
                                rule_id: "CWE-369-DIV-ZERO".to_string(),
                                message: "Division by constant zero".to_string(),
                                file_uri: file_uri.clone(),
                                byte_offset: sp.start_byte,
                                byte_length: sp.len,
                                node_id: gnid,
                            });
                        } else if gm.const_val == NO_INT_VAL && !v.is_empty() {
                            if gm.is_guarded == 1 {
                                report.guarded_false_positives_suppressed += 1;
                            } else {
                                report.div_zero_findings += 1;
                                report.findings.push(Finding {
                                    rule_id: "CWE-369-DIV-ZERO".to_string(),
                                    message: format!(
                                        "Unguarded division/modulo by `{}` without dominating zero/bounds check",
                                        v
                                    ),
                                    file_uri: file_uri.clone(),
                                    byte_offset: sp.start_byte,
                                    byte_length: sp.len,
                                    node_id: gnid,
                                });
                            }
                        }
                    }
                    _ => {}
                }
            }

            // True forward CFG worklist for UAF & Double-Free (only if this function has >= 1 free())
            if !cfg_frees.is_empty() {
                let mut in_freed: FxHashMap<u32, FxHashSet<&str>> = FxHashMap::default();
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
                    let mut out_set = in_freed.get(&u).cloned().unwrap_or_default();

                    // Strong kill: reassignment revives pointer
                    if let Some(reassigned) = cfg_reassigns.get(&u) {
                        for &v in reassigned {
                            out_set.remove(v);
                        }
                    }
                    // Gen: free(v) marks v as Freed on outgoing CFG paths
                    if let Some(frees) = cfg_frees.get(&u) {
                        for &(v, _) in frees {
                            out_set.insert(v);
                        }
                    }

                    if let Some(succs) = cfg_adj.get(&u) {
                        for &w in succs {
                            let entry = in_freed.entry(w).or_default();
                            let prev_len = entry.len();
                            for &v in &out_set {
                                entry.insert(v);
                            }
                            if entry.len() > prev_len || !visited_once.contains(&w) {
                                wl.push_back(w);
                            }
                        }
                    }
                }

                // Check every FreeCall and Deref against its CFG incoming `in_freed[u]`
                let mut reported_uaf: FxHashSet<(u32, &str)> = FxHashSet::default();
                for (&cfg_u, frees) in &cfg_frees {
                    if let Some(incoming) = in_freed.get(&cfg_u) {
                        for &(v, orig_nid) in frees {
                            if incoming.contains(v) && reported_uaf.insert((orig_nid, v)) {
                                let sp = s.node_span[orig_nid as usize];
                                report.uaf_double_free_findings += 1;
                                report.findings.push(Finding {
                                    rule_id: "CWE-415-DOUBLE-FREE".to_string(),
                                    message: format!(
                                        "CFG-reachable double-free of pointer `{}`",
                                        v
                                    ),
                                    file_uri: file_uri.clone(),
                                    byte_offset: sp.start_byte,
                                    byte_length: sp.len,
                                    node_id: NodeId(node_base + orig_nid),
                                });
                            }
                        }
                    }
                }
                for (&cfg_u, derefs) in &cfg_derefs {
                    if let Some(incoming) = in_freed.get(&cfg_u) {
                        for &(v, orig_nid, _) in derefs {
                            if incoming.contains(v) && reported_uaf.insert((orig_nid, v)) {
                                let sp = s.node_span[orig_nid as usize];
                                report.uaf_double_free_findings += 1;
                                report.findings.push(Finding {
                                    rule_id: "CWE-416-UAF".to_string(),
                                    message: format!(
                                        "CFG-reachable use-after-free: dereference of `{}` after free()",
                                        v
                                    ),
                                    file_uri: file_uri.clone(),
                                    byte_offset: sp.start_byte,
                                    byte_length: sp.len,
                                    node_id: NodeId(node_base + orig_nid),
                                });
                            }
                        }
                    }
                }
            }
        }

        node_base += n as u32;
    }

    report
}
