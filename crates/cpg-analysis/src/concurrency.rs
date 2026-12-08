use crate::summary::FunctionSummaries;
use cpg_builder::TuShard;
use cpg_core::{EdgeLayer, MmapGraph, NodeId, NodeKind};
use cpg_io::Finding;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Debug, Clone, Default)]
pub struct ConcurrencyReport {
    pub findings: Vec<Finding>,
    pub lock_edges: usize,
    pub deadlocks_detected: usize,
    pub mhp_races_detected: usize,
    pub concurrent_entry_fns: usize,
}

/// Lockset + Lock-Order Graph AB-BA Deadlock Detector (`CWE-833`)
/// + True Call-Graph MHP (May-Happen-in-Parallel) Data Race Analyzer (`CWE-362`).
pub fn run_concurrency_analysis(
    shards: &[TuShard],
    graph: &MmapGraph,
    summaries: &FunctionSummaries,
    tu_files: &[String],
) -> ConcurrencyReport {
    let mut report = ConcurrencyReport::default();

    // 1. Build Lock-Order Graph (`lock_A -> lock_B`) & collect concurrent task/ISR roots
    let mut lock_order: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut fn_held_locks: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut concurrent_roots: FxHashSet<String> = FxHashSet::default();

    for s in shards {
        let mut local_fn_names: FxHashMap<u32, String> = FxHashMap::default();
        for nid in 0..s.num_nodes() {
            let k = s.node_kind[nid];
            if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                let name = s.symbol_str(s.node_sym[nid].0).to_string();
                if !name.is_empty() {
                    let lower = name.to_ascii_lowercase();
                    if lower == "main"
                        || lower.contains("_isr")
                        || lower.contains("isr_")
                        || lower.contains("_task")
                        || lower.contains("worker_thread")
                    {
                        concurrent_roots.insert(name.clone());
                    }
                    local_fn_names.insert(nid as u32, name);
                }
            }
        }

        // Thread/async callback registrations create real concurrent execution roots
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            if matches!(
                cname,
                "pthread_create"
                    | "uv_queue_work"
                    | "uv_async_init"
                    | "uv_thread_create"
                    | "xTaskCreate"
            ) {
                for raw in [cs.arg0_sym, cs.arg1_sym, cs.arg2_sym] {
                    let cb = s.symbol_str(raw);
                    if !cb.is_empty() {
                        concurrent_roots.insert(cb.to_string());
                    }
                }
            }
        }

        // Group LockEventMeta by enclosing_fn and replay lock stack in `seq_order`
        let mut by_fn: FxHashMap<u32, Vec<_>> = FxHashMap::default();
        for &ev in &s.lock_events {
            by_fn.entry(ev.enclosing_fn).or_default().push(ev);
        }

        // Cross-function lock-order edges: if fn holds lock A and calls helper acquiring lock B -> A -> B
        let mut calls_by_fn: FxHashMap<u32, Vec<&str>> = FxHashMap::default();
        for &cs in &s.call_sites {
            if cs.enclosing_fn != u32::MAX {
                let cn = s.symbol_str(cs.callee_sym);
                if !cn.is_empty() {
                    calls_by_fn.entry(cs.enclosing_fn).or_default().push(cn);
                }
            }
        }
        for (fn_id, mut evs) in by_fn {
            evs.sort_unstable_by_key(|e| e.seq_order);
            let fn_name = local_fn_names
                .get(&fn_id)
                .cloned()
                .unwrap_or_else(|| format!("fn_{}", fn_id));
            let mut held: Vec<String> = Vec::new();

            // Record interprocedural lock edges for any callee acquiring locks while this fn holds a lock
            if let Some(callees) = calls_by_fn.get(&fn_id) {
                let mut my_locks: Vec<String> = Vec::new();
                for ev in &evs {
                    if ev.is_unlock == 0 {
                        let ln = s.symbol_str(ev.lock_sym).to_string();
                        if !ln.is_empty() && !my_locks.contains(&ln) { my_locks.push(ln); }
                    }
                }
                for &callee in callees {
                    if let Some(clocks) = summaries.acquired_locks.get(callee) {
                        for a in &my_locks {
                            for b in clocks {
                                if a != b && lock_order.entry(a.clone()).or_default().insert(b.clone()) {
                                    report.lock_edges += 1;
                                }
                            }
                        }
                    }
                }
            }
            for ev in evs {
                let lock_name = s.symbol_str(ev.lock_sym).to_string();
                if lock_name.is_empty() {
                    continue;
                }
                if ev.is_unlock == 0 {
                    for prev_lock in &held {
                        if prev_lock != &lock_name
                            && lock_order
                                .entry(prev_lock.clone())
                                .or_default()
                                .insert(lock_name.clone())
                        {
                            report.lock_edges += 1;
                        }
                    }
                    held.push(lock_name.clone());
                    fn_held_locks
                        .entry(fn_name.clone())
                        .or_default()
                        .insert(lock_name);
                } else if let Some(pos) = held.iter().rposition(|x| x == &lock_name) {
                    held.remove(pos);
                }
            }
        }
    }

    report.concurrent_entry_fns = concurrent_roots.len();

    // 2. Cycle detection on Lock-Order Graph -> AB-BA Deadlocks (`CWE-833`)
    let mut reported_cycles: FxHashSet<(String, String)> = FxHashSet::default();
    for (a, nexts) in &lock_order {
        for b in nexts {
            let mut visited: FxHashSet<&str> = FxHashSet::default();
            let mut stack = vec![b.as_str()];
            let mut cycle_found = false;
            while let Some(cur) = stack.pop() {
                if cur == a.as_str() {
                    cycle_found = true;
                    break;
                }
                if visited.insert(cur) {
                    if let Some(nbrs) = lock_order.get(cur) {
                        for n in nbrs {
                            stack.push(n.as_str());
                        }
                    }
                }
            }
            if cycle_found {
                let key = if a < b {
                    (a.clone(), b.clone())
                } else {
                    (b.clone(), a.clone())
                };
                if reported_cycles.insert(key) {
                    report.deadlocks_detected += 1;
                    report.findings.push(Finding {
                        rule_id: "CWE-833-DEADLOCK".to_string(),
                        message: format!(
                            "Lock-order inversion (potential AB-BA deadlock) between `{}` and `{}`",
                            a, b
                        ),
                        file_uri: "lock_order_graph".to_string(),
                        byte_offset: 0,
                        byte_length: 0,
                        node_id: NodeId(0),
                    });
                }
            }
        }
    }

    // 3. True Call-Graph MHP Reachability: map each function name -> set of concurrent root tasks that can reach it
    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let n = graph.num_nodes();

    let mut owner_fn = vec![u32::MAX; n];
    let mut fn_name_to_ids: FxHashMap<&str, Vec<u32>> = FxHashMap::default();
    for i in 0..n {
        if kinds[i] == NodeKind::FunctionDecl.as_u8() || kinds[i] == NodeKind::MethodDecl.as_u8() {
            let name = graph.symbol_str(syms[i]);
            if !name.is_empty() {
                fn_name_to_ids.entry(name).or_default().push(i as u32);
            }
        }
    }
    if let Some(ast) = graph.edge_layer(EdgeLayer::Ast) {
        let mut stack: Vec<(u32, u32)> = (0..n)
            .filter(|&i| {
                kinds[i] == NodeKind::FunctionDecl.as_u8() || kinds[i] == NodeKind::MethodDecl.as_u8()
            })
            .map(|i| (i as u32, i as u32))
            .collect();
        while let Some((u, fn_id)) = stack.pop() {
            if owner_fn[u as usize] != u32::MAX {
                continue;
            }
            owner_fn[u as usize] = fn_id;
            for &v in ast.neighbors(NodeId(u)) {
                if owner_fn[v.0 as usize] == u32::MAX {
                    stack.push((v.0, fn_id));
                }
            }
        }
    }

    let mut fn_call_adj: FxHashMap<&str, FxHashSet<&str>> = FxHashMap::default();
    for layer in [EdgeLayer::Call, EdgeLayer::IndirectCall, EdgeLayer::MsgFlow] {
        if let Some(csr) = graph.edge_layer(layer) {
            for u in 0..n {
                let cf = owner_fn[u];
                if cf == u32::MAX {
                    continue;
                }
                let caller_name = graph.symbol_str(syms[cf as usize]);
                for &v in csr.neighbors(NodeId(u as u32)) {
                    let target_fn = if owner_fn[v.0 as usize] != u32::MAX {
                        owner_fn[v.0 as usize]
                    } else {
                        v.0
                    };
                    let callee_name = graph.symbol_str(syms[target_fn as usize]);
                    if !caller_name.is_empty() && !callee_name.is_empty() {
                        fn_call_adj.entry(caller_name).or_default().insert(callee_name);
                    }
                }
            }
        }
    }

    // For each concurrent root task, BFS forward over `fn_call_adj` to compute `fn_tasks[fn]`
    let mut fn_tasks: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    for root in &concurrent_roots {
        if !fn_name_to_ids.contains_key(root.as_str()) {
            continue;
        }
        let mut visited: FxHashSet<&str> = FxHashSet::default();
        let mut stack = vec![root.as_str()];
        while let Some(cur) = stack.pop() {
            if visited.insert(cur) {
                fn_tasks
                    .entry(cur.to_string())
                    .or_default()
                    .insert(root.clone());
                if let Some(nbrs) = fn_call_adj.get(cur) {
                    for &next in nbrs {
                        if !visited.contains(next) {
                            stack.push(next);
                        }
                    }
                }
            }
        }
    }

    // 4. Only report MHP Data Races when >= 2 distinct concurrent tasks can reach the variable with disjoint locksets!
    if concurrent_roots.len() < 2 {
        // Single-threaded library/binary -> zero concurrent MHP data races
        return report;
    }

    let mut var_accesses: FxHashMap<String, Vec<(String, bool, String, u32, u32)>> =
        FxHashMap::default();
    for (tu_idx, s) in shards.iter().enumerate() {
        let file_uri = tu_files
            .get(tu_idx)
            .cloned()
            .unwrap_or_else(|| s.tu_name.clone());
        let mut local_fn_names: FxHashMap<u32, String> = FxHashMap::default();
        for nid in 0..s.num_nodes() {
            let k = s.node_kind[nid];
            if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                local_fn_names.insert(nid as u32, s.symbol_str(s.node_sym[nid].0).to_string());
            }
        }
        for &g in &s.global_accesses {
            if g.is_global == 1 && g.enclosing_fn != u32::MAX {
                let v = s.symbol_str(g.var_sym).to_string();
                let fn_name = local_fn_names
                    .get(&g.enclosing_fn)
                    .cloned()
                    .unwrap_or_default();
                if !v.is_empty() && !fn_name.is_empty() {
                    let sp = s.node_span[g.access_node as usize];
                    var_accesses.entry(v).or_default().push((
                        fn_name,
                        g.is_write == 1,
                        file_uri.clone(),
                        sp.start_byte,
                        sp.len,
                    ));
                }
            }
        }
    }

    for (var, accs) in &var_accesses {
        let has_write = accs.iter().any(|a| a.1);
        if !has_write {
            continue;
        }
        let mut accessing_tasks: FxHashSet<&str> = FxHashSet::default();
        let mut distinct_fns: FxHashSet<&str> = FxHashSet::default();
        for (fn_name, _, _, _, _) in accs {
            distinct_fns.insert(fn_name.as_str());
            if let Some(tasks) = fn_tasks.get(fn_name) {
                for t in tasks {
                    accessing_tasks.insert(t.as_str());
                }
            }
        }
        if accessing_tasks.len() < 2 {
            continue;
        }

        let mut common_locks: Option<FxHashSet<String>> = None;
        for &fn_name in &distinct_fns {
            let ls = fn_held_locks.get(fn_name).cloned().unwrap_or_default();
            common_locks = match common_locks {
                None => Some(ls),
                Some(prev) => Some(prev.intersection(&ls).cloned().collect()),
            };
        }
        if common_locks.map_or(true, |c| c.is_empty()) {
            let first = &accs[0];
            report.mhp_races_detected += 1;
            report.findings.push(Finding {
                rule_id: "CWE-362-DATA-RACE".to_string(),
                message: format!(
                    "MHP data race on shared mutable global `{}` across {} concurrent task(s) [{}] with disjoint locksets",
                    var,
                    accessing_tasks.len(),
                    accessing_tasks.into_iter().take(4).collect::<Vec<_>>().join(", ")
                ),
                file_uri: first.2.clone(),
                byte_offset: first.3,
                byte_length: first.4,
                node_id: NodeId(0),
            });
        }
    }

    report
}
