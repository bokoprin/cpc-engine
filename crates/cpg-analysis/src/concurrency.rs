use crate::summary::FunctionSummaries;
use cpg_builder::TuShard;
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeId, NodeKind};
use cpg_io::{Confidence, Finding, TraceStep};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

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

    // 1. Build Lock-Order Graph (`lock_A -> lock_B`) with source locations & collect concurrent task/ISR roots
    let mut lock_order: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut lock_edge_loc: FxHashMap<(String, String), (String, u32, u32, u32)> =
        FxHashMap::default();
    let mut fn_held_locks: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    // Each concurrent task instance is `(task_label, entry_fn_name)` so spawning the same worker
    // function twice still produces 2 distinct concurrent tasks.
    let mut concurrent_tasks: Vec<(String, String)> = Vec::new();
    let mut named_root_seen: FxHashSet<String> = FxHashSet::default();
    let mut spawn_counts: FxHashMap<String, usize> = FxHashMap::default();
    let mut main_tu_count: usize = 0;
    let mut task_tus: FxHashMap<String, FxHashSet<usize>> = FxHashMap::default();
    let mut task_spawners: FxHashMap<String, Vec<String>> = FxHashMap::default();
    // Flow-sensitive lockset at each global_access node: (tu_idx, access_node) -> held locks
    let mut access_held_locks: FxHashMap<(usize, u32), FxHashSet<String>> = FxHashMap::default();
    // TU-scoped static globals (`static int x;` cannot race across distinct TUs)
    let mut static_globals: FxHashSet<(usize, String)> = FxHashSet::default();
    // Atomic variables (C11 `_Atomic`, C++ `std::atomic`, `__sync_*` / `__atomic_*` / `atomic_*`)
    let mut atomic_vars: FxHashSet<(usize, String)> = FxHashSet::default();
    let mut global_atomic_vars: FxHashSet<String> = FxHashSet::default();
    // Earliest thread-spawn byte offset inside each `(tu_idx, enclosing_fn)` to exclude pre-spawn init
    let mut first_spawn_byte: FxHashMap<(usize, u32), u32> = FxHashMap::default();
    // Interprocedural caller-held locks at call sites: `callee_name -> Vec<held_locks_at_call>`
    let mut callee_caller_locks: FxHashMap<String, Vec<FxHashSet<String>>> = FxHashMap::default();
    let mut unlocked_callees: FxHashSet<String> = FxHashSet::default();

    let mut node_bases = Vec::with_capacity(shards.len());
    let mut base_acc = 0u32;
    for s in shards {
        node_bases.push(base_acc);
        base_acc += s.node_span.len() as u32;
    }
    let has_explicit_thread_spawns = shards.iter().any(|s| {
        s.call_sites.iter().any(|cs| {
            matches!(
                s.symbol_str(cs.callee_sym),
                "pthread_create" | "CreateThread" | "thrd_create" | "uv_thread_create"
                    | "xTaskCreate" | "std::thread" | "thread" | "std::jthread" | "jthread"
            )
        })
    });
    let g_kinds = graph.node_kinds();
    let g_syms = graph.node_syms();
    let g_ast = graph.edge_layer(EdgeLayer::Ast);
    let g_cfg = graph.edge_layer(EdgeLayer::Cfg);

    for (tu_idx, s) in shards.iter().enumerate() {
        let file_uri = tu_files
            .get(tu_idx)
            .cloned()
            .unwrap_or_else(|| s.tu_name.clone());
        let n_nodes = s.node_span.len();
        let base = node_bases[tu_idx];
        let mut ast_parent = vec![u32::MAX; n_nodes];
        if let Some(ast) = g_ast {
            for local_u in 0..n_nodes {
                for &v in ast.neighbors(NodeId(base + local_u as u32)) {
                    let lv = v.0.wrapping_sub(base) as usize;
                    if lv < n_nodes {
                        ast_parent[lv] = local_u as u32;
                    }
                }
            }
        }
        let mut cfg_adj: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut is_cfg_node: FxHashSet<u32> = FxHashSet::default();
        if let Some(cfg) = g_cfg {
            for local_u in 0..n_nodes {
                let mut succs = Vec::new();
                for &v in cfg.neighbors(NodeId(base + local_u as u32)) {
                    let lv = v.0.wrapping_sub(base);
                    if (lv as usize) < n_nodes {
                        succs.push(lv);
                        is_cfg_node.insert(local_u as u32);
                        is_cfg_node.insert(lv);
                    }
                }
                if !succs.is_empty() {
                    cfg_adj.insert(local_u as u32, succs);
                }
            }
        }
        let lift_to_cfg = |mut nid: u32| -> u32 {
            let mut steps = 0;
            while !is_cfg_node.contains(&nid) && (nid as usize) < n_nodes && steps < 16 {
                let p = ast_parent[nid as usize];
                if p == u32::MAX {
                    break;
                }
                nid = p;
                steps += 1;
            }
            nid
        };

        let mut local_fn_names: FxHashMap<u32, String> = FxHashMap::default();
        let g_tys = graph.node_types();
        let g_flags = graph.node_flags();
        for nid in 0..n_nodes {
            let gnid = (base as usize) + nid;
            if gnid < g_kinds.len() {
                let k = g_kinds[gnid];
                if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                    let raw_name = graph.symbol_str(g_syms[gnid]).to_string();
                    if !raw_name.is_empty() {
                        let lower = raw_name.to_ascii_lowercase();
                        // Scope `main` and TU-local `static` functions per TU (ISO C/C++ internal linkage)
                        let is_static_fn = (g_flags[gnid] & NodeFlags::IS_STATIC) != 0;
                        let name = if lower == "main" {
                            format!("main@tu{}", tu_idx)
                        } else if is_static_fn {
                            format!("{}@tu{}", raw_name, tu_idx)
                        } else {
                            raw_name
                        };
                        let mut fn_param_count = 0usize;
                        if !has_explicit_thread_spawns && lower.ends_with("_task") {
                            if let Some(ast) = g_ast {
                                for &ch in ast.neighbors(NodeId(base + nid as u32)) {
                                    let ci = ch.0 as usize;
                                    if ci < g_kinds.len() && g_kinds[ci] == NodeKind::ParamDecl.as_u8() {
                                        fn_param_count += 1;
                                    }
                                }
                            }
                        }
                        if (lower == "main"
                            || lower.contains("_isr")
                            || lower.contains("isr_")
                            || (!has_explicit_thread_spawns
                                && lower.ends_with("_task")
                                && fn_param_count <= 1
                                && !lower.starts_with("init_")
                                && !lower.contains("_init_")
                                && !lower.contains("_register_")
                                && !lower.contains("_unregister_")
                                && !lower.contains("_alloc_")
                                && !lower.contains("_free_")
                                && !lower.contains("_destroy_")
                                && !lower.contains("_create_")
                                && !lower.contains("_release_")
                                && !lower.contains("_delete_")
                                && !lower.contains("_new_"))
                            )
                            && named_root_seen.insert(name.clone())
                        {
                            if lower == "main" {
                                main_tu_count += 1;
                            } else {
                                task_tus.entry(name.clone()).or_default().insert(tu_idx);
                            }
                            concurrent_tasks.push((name.clone(), name.clone()));
                        }
                        local_fn_names.insert(nid as u32, name);
                    }
                } else if k == NodeKind::VarDecl.as_u8() {
                    let vname = graph.symbol_str(g_syms[gnid]).to_string();
                    if !vname.is_empty() {
                        if (g_flags[gnid] & NodeFlags::IS_STATIC) != 0 {
                            static_globals.insert((tu_idx, vname.clone()));
                        }
                        let ty = graph.symbol_str(g_tys[gnid]);
                        let ty_l = ty.to_ascii_lowercase();
                        if ty.contains("_Atomic")
                            || ty.contains("std::atomic")
                            || ty_l.contains("atomic_")
                            || ty_l.contains("atomic_t")
                            || ty.contains("__thread")
                            || ty.contains("_Thread_local")
                            || ty.contains("thread_local")
                            || ty_l.contains("mutex")
                            || ty_l.contains("rwlock")
                            || ty_l.contains("spinlock")
                            || ty_l.contains("shmtx")
                            || ty_l.contains("pthread_cond")
                            || ty_l.contains("pthread_barrier")
                            || ty_l.contains("pthread_once")
                            || ty_l.contains("sem_t")
                            || ty_l.contains("mtx_t")
                            || ty_l.contains("cnd_t")
                            || ty_l.contains("once_flag")
                        {
                            if (g_flags[gnid] & NodeFlags::IS_STATIC) == 0 {
                                global_atomic_vars.insert(vname.clone());
                            }
                            atomic_vars.insert((tu_idx, vname));
                        }
                    }
                }
            }
        }

        // Thread/async callback registrations create real concurrent execution roots.
        // Extract only the actual callback argument position per API.
        for &cs in &s.call_sites {
            let cname = s.symbol_str(cs.callee_sym);
            let cname_l = cname.to_ascii_lowercase();
            if cname_l.starts_with("__sync_")
                || cname_l.starts_with("__atomic_")
                || cname_l.starts_with("atomic_")
                || cname_l.contains("_atomic_")
            {
                let a0 = s.symbol_str(cs.arg0_sym).trim_start_matches('&').trim();
                if !a0.is_empty() {
                    atomic_vars.insert((tu_idx, a0.to_string()));
                    global_atomic_vars.insert(a0.to_string());
                }
            }
            if let Some((recv, mth)) = cname.rsplit_once('.').or_else(|| cname.rsplit_once("->")) {
                if matches!(
                    mth.trim(),
                    "load" | "store" | "fetch_add" | "fetch_sub" | "fetch_or" | "fetch_and"
                        | "exchange" | "compare_exchange_weak" | "compare_exchange_strong"
                ) {
                    let r = recv.trim();
                    if !r.is_empty() {
                        atomic_vars.insert((tu_idx, r.to_string()));
                    }
                }
            }
            let cb_raw = match cname {
                "pthread_create" | "uv_queue_work" | "uv_async_init" | "CreateThread" => Some(cs.arg2_sym),
                "uv_thread_create" | "thrd_create" => Some(cs.arg1_sym),
                "xTaskCreate" | "std::thread" | "thread" | "std::jthread" | "jthread" => {
                    Some(cs.arg0_sym)
                }
                "std::async" | "async" => {
                    let a0 = s.symbol_str(cs.arg0_sym);
                    if a0.contains("launch::") {
                        Some(cs.arg1_sym)
                    } else {
                        Some(cs.arg0_sym)
                    }
                }
                _ => None,
            };
            if let Some(raw) = cb_raw {
                if cs.enclosing_fn != u32::MAX && (cs.call_node as usize) < n_nodes {
                    let sp_byte = s.node_span[cs.call_node as usize].start_byte;
                    first_spawn_byte
                        .entry((tu_idx, cs.enclosing_fn))
                        .and_modify(|e| *e = (*e).min(sp_byte))
                        .or_insert(sp_byte);
                }
                let cb_raw_str = s.symbol_str(raw);
                if !cb_raw_str.is_empty() {
                    let static_cb = format!("{}@tu{}", cb_raw_str, tu_idx);
                    let cb_entry = if local_fn_names.values().any(|n| n == &static_cb) {
                        static_cb
                    } else {
                        cb_raw_str.to_string()
                    };
                    let cnt = spawn_counts.entry(cb_raw_str.to_string()).or_insert(0);
                    *cnt += 1;
                    let label = if *cnt == 1 {
                        cb_raw_str.to_string()
                    } else {
                        format!("{}#{}", cb_raw_str, *cnt)
                    };
                    task_tus.entry(label.clone()).or_default().insert(tu_idx);
                    if let Some(spawner_fn) = local_fn_names.get(&cs.enclosing_fn) {
                        task_spawners.entry(label.clone()).or_default().push(spawner_fn.clone());
                    }
                    if *cnt > 1 || named_root_seen.insert(cb_entry.clone()) {
                        concurrent_tasks.push((label, cb_entry));
                    }
                }
            }
        }

        // Group LockEventMeta, RAII lock_guard dtors, call sites, and global accesses by enclosing_fn
        let mut by_fn: FxHashMap<u32, Vec<_>> = FxHashMap::default();
        let mut existing_lock_nodes: FxHashSet<u32> = FxHashSet::default();
        let mut synth_seq: u32 = s.lock_events.len() as u32 + 1;
        for &ev in &s.lock_events {
            existing_lock_nodes.insert(ev.node_id);
            by_fn.entry(ev.enclosing_fn).or_default().push(ev);
        }
        // Phase B: Inject virtual LockEventMeta for every call to an automatically inferred custom lock/unlock wrapper!
        for &cs in &s.call_sites {
            if cs.enclosing_fn == u32::MAX || existing_lock_nodes.contains(&cs.call_node) {
                continue;
            }
            let cname = s.symbol_str(cs.callee_sym);
            let synth = if let Some(&pidx) = summaries.inferred_lock_fns.get(cname) {
                let lsym = match pidx {
                    0 => cs.arg0_sym,
                    1 => cs.arg1_sym,
                    2 => cs.arg2_sym,
                    _ => cs.arg0_sym,
                };
                Some((if lsym != u32::MAX { lsym } else { cs.callee_sym }, 0u8))
            } else if let Some(&pidx) = summaries.inferred_unlock_fns.get(cname) {
                let lsym = match pidx {
                    0 => cs.arg0_sym,
                    1 => cs.arg1_sym,
                    2 => cs.arg2_sym,
                    _ => cs.arg0_sym,
                };
                Some((if lsym != u32::MAX { lsym } else { cs.callee_sym }, 1u8))
            } else {
                None
            };
            if let Some((lock_sym, is_unlock)) = synth {
                synth_seq += 1;
                by_fn.entry(cs.enclosing_fn).or_default().push(cpg_builder::LockEventMeta {
                    node_id: cs.call_node,
                    enclosing_fn: cs.enclosing_fn,
                    lock_sym,
                    api_sym: cs.callee_sym,
                    seq_order: synth_seq,
                    is_unlock,
                    _pad: [0; 3],
                });
            }
        }
        // Emit RAII lock acquire (`is_unlock = 0`) at VarDecl of inferred RAII lock guard, and unlock (`is_unlock = 1`) at scope-exit dtor!
        if !summaries.inferred_raii_lock_types.is_empty() {
            for nid in 0..n_nodes {
                let gnid = (base as usize) + nid;
                if gnid < g_kinds.len() && g_kinds[gnid] == NodeKind::VarDecl.as_u8() {
                    let ty_s = graph.symbol_str(g_tys[gnid]);
                    let bare_ty = ty_s
                        .split('<')
                        .next()
                        .unwrap_or(ty_s)
                        .trim()
                        .trim_start_matches("class ")
                        .trim_start_matches("struct ")
                        .trim();
                    let short_ty = bare_ty.rsplit("::").next().unwrap_or(bare_ty);
                    if summaries.inferred_raii_lock_types.contains(bare_ty)
                        || summaries.inferred_raii_lock_types.contains(short_ty)
                    {
                        // Walk ast_parent to find enclosing FunctionDecl/MethodDecl
                        let mut cur = nid as u32;
                        let mut enc_fn = u32::MAX;
                        for _ in 0..32 {
                            let p = ast_parent[cur as usize];
                            if p == u32::MAX { break; }
                            let gp = (base + p) as usize;
                            if gp < g_kinds.len()
                                && (g_kinds[gp] == NodeKind::FunctionDecl.as_u8()
                                    || g_kinds[gp] == NodeKind::MethodDecl.as_u8())
                            {
                                enc_fn = p;
                                break;
                            }
                            cur = p;
                        }
                        if enc_fn != u32::MAX {
                            synth_seq += 1;
                            let lsym = s.node_type.get(nid).map(|t| t.0).unwrap_or(0);
                            by_fn.entry(enc_fn).or_default().push(cpg_builder::LockEventMeta {
                                node_id: nid as u32,
                                enclosing_fn: enc_fn,
                                lock_sym: lsym,
                                api_sym: lsym,
                                seq_order: synth_seq,
                                is_unlock: 0,
                                _pad: [0; 3],
                            });
                        }
                    }
                }
            }
            for rm in &s.raii_dtors {
                if rm.enclosing_fn != u32::MAX && rm.dtor_kind != 2 {
                    let ty_s = s.symbol_str(rm.type_sym);
                    let bare_ty = ty_s
                        .split('<')
                        .next()
                        .unwrap_or(ty_s)
                        .trim()
                        .trim_start_matches("class ")
                        .trim_start_matches("struct ")
                        .trim();
                    let short_ty = bare_ty.rsplit("::").next().unwrap_or(bare_ty);
                    if summaries.inferred_raii_lock_types.contains(bare_ty)
                        || summaries.inferred_raii_lock_types.contains(short_ty)
                    {
                        synth_seq += 1;
                        by_fn.entry(rm.enclosing_fn).or_default().push(cpg_builder::LockEventMeta {
                            node_id: rm.node_id,
                            enclosing_fn: rm.enclosing_fn,
                            lock_sym: rm.type_sym,
                            api_sym: rm.type_sym,
                            seq_order: synth_seq,
                            is_unlock: 1,
                            _pad: [0; 3],
                        });
                    }
                }
            }
        }
        let mut raii_locks_by_fn: FxHashMap<u32, Vec<(u32, String)>> = FxHashMap::default();
        for rm in &s.raii_dtors {
            if rm.dtor_kind == 2 && rm.enclosing_fn != u32::MAX {
                let ln = s.symbol_str(rm.var_sym).to_string();
                if !ln.is_empty() {
                    raii_locks_by_fn
                        .entry(rm.enclosing_fn)
                        .or_default()
                        .push((rm.node_id, ln));
                }
            }
        }
        let local_static_fns: FxHashSet<String> = local_fn_names.values().cloned().collect();
        let mut calls_by_fn: FxHashMap<u32, Vec<(u32, String)>> = FxHashMap::default();
        for &cs in &s.call_sites {
            if cs.enclosing_fn != u32::MAX {
                let cn = s.symbol_str(cs.callee_sym);
                if !cn.is_empty() {
                    let static_cn = format!("{}@tu{}", cn, tu_idx);
                    let resolved = if local_static_fns.contains(&static_cn) {
                        static_cn
                    } else {
                        cn.to_string()
                    };
                    calls_by_fn
                        .entry(cs.enclosing_fn)
                        .or_default()
                        .push((cs.call_node, resolved));
                }
            }
        }
        let mut globals_by_fn: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for &g in &s.global_accesses {
            if g.enclosing_fn != u32::MAX {
                globals_by_fn
                    .entry(g.enclosing_fn)
                    .or_default()
                    .push(g.access_node);
            }
        }

        for (&fn_id_u, callees_u) in &calls_by_fn {
            if !by_fn.contains_key(&fn_id_u) {
                for (_, callee_u) in callees_u {
                    unlocked_callees.insert(callee_u.to_string());
                }
            }
        }
        for (fn_id, mut evs) in by_fn {
            evs.sort_unstable_by_key(|e| e.seq_order);
            let fn_name = local_fn_names
                .get(&fn_id)
                .cloned()
                .unwrap_or_else(|| format!("fn_{}", fn_id));

            // Map CFG node -> ordered (lock_name, is_unlock, node_id, is_deadlock_free_multi)
            let mut lock_ops_at: FxHashMap<u32, Vec<(String, bool, u32, bool)>> = FxHashMap::default();
            let mut multi_lock_groups: FxHashMap<u32, FxHashSet<String>> = FxHashMap::default();
            for ev in &evs {
                let lock_name = s.symbol_str(ev.lock_sym).to_string();
                if lock_name.is_empty() || is_non_lock_context_sym(&lock_name) {
                    continue;
                }
                let api_name = s.symbol_str(ev.api_sym);
                let is_multi_safe = api_name.contains("scoped_lock") || api_name == "std::lock";
                if is_multi_safe && ev.is_unlock == 0 {
                    multi_lock_groups
                        .entry(ev.node_id)
                        .or_default()
                        .insert(lock_name.clone());
                }
                let cfg_n = lift_to_cfg(ev.node_id);
                lock_ops_at
                    .entry(cfg_n)
                    .or_default()
                    .push((lock_name.clone(), ev.is_unlock != 0, ev.node_id, is_multi_safe));
                if ev.is_unlock == 0 {
                    fn_held_locks
                        .entry(fn_name.clone())
                        .or_default()
                        .insert(lock_name);
                }
            }
            if let Some(raii_unlocks) = raii_locks_by_fn.get(&fn_id) {
                for (nid, ln) in raii_unlocks {
                    lock_ops_at
                        .entry(lift_to_cfg(*nid))
                        .or_default()
                        .push((ln.clone(), true, *nid, false));
                }
            }

            // Flow-sensitive CFG lockset propagation inside `fn_id` (must-lock intersection on merge)
            let has_cfg = cfg_adj.contains_key(&fn_id);
            let mut cfg_held: FxHashMap<u32, FxHashSet<String>> = FxHashMap::default();
            if has_cfg {
                let mut wl: VecDeque<u32> = VecDeque::new();
                cfg_held.insert(fn_id, FxHashSet::default());
                wl.push_back(fn_id);
                let mut steps = 0usize;
                while let Some(u) = wl.pop_front() {
                    steps += 1;
                    if steps > 10_000 {
                        break;
                    }
                    let mut cur_ls = cfg_held.get(&u).cloned().unwrap_or_default();
                    if let Some(ops) = lock_ops_at.get(&u) {
                        for (ln, is_unl, ev_nid, is_multi_safe) in ops {
                            if *is_unl {
                                cur_ls.remove(ln);
                            } else {
                                let same_group = if *is_multi_safe {
                                    multi_lock_groups.get(ev_nid)
                                } else {
                                    None
                                };
                                for prev_lock in &cur_ls {
                                    if same_group.is_some_and(|g| g.contains(prev_lock)) {
                                        continue; // Acquired simultaneously by deadlock-free std::scoped_lock / std::lock
                                    }
                                    if prev_lock != ln
                                        && lock_order
                                            .entry(prev_lock.clone())
                                            .or_default()
                                            .insert(ln.clone())
                                    {
                                        report.lock_edges += 1;
                                        let sp = s.node_span[*ev_nid as usize];
                                        lock_edge_loc.insert(
                                            (prev_lock.clone(), ln.clone()),
                                            (file_uri.clone(), sp.start_byte, sp.len, *ev_nid),
                                        );
                                    }
                                }
                                cur_ls.insert(ln.clone());
                            }
                        }
                    }
                    if let Some(succs) = cfg_adj.get(&u) {
                        for &w in succs {
                            if let Some(existing) = cfg_held.get_mut(&w) {
                                let prev_len = existing.len();
                                existing.retain(|k| cur_ls.contains(k));
                                if existing.len() < prev_len {
                                    wl.push_back(w);
                                }
                            } else {
                                cfg_held.insert(w, cur_ls.clone());
                                wl.push_back(w);
                            }
                        }
                    }
                }
            } else {
                // Fallback when no CFG edges exist for `fn_id`: sequential lock stack
                let mut held: Vec<String> = Vec::new();
                for ev in &evs {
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
                                let sp = s.node_span[ev.node_id as usize];
                                lock_edge_loc.insert(
                                    (prev_lock.clone(), lock_name.clone()),
                                    (file_uri.clone(), sp.start_byte, sp.len, ev.node_id),
                                );
                            }
                        }
                        held.push(lock_name);
                    } else if let Some(pos) = held.iter().rposition(|x| x == &lock_name) {
                        held.remove(pos);
                    }
                }
            }

            // Cross-function lock-order edges + interprocedural held-lock propagation at each call site
            if let Some(callees) = calls_by_fn.get(&fn_id) {
                for &(call_nid, ref callee) in callees {
                    let held_at_call: FxHashSet<String> = if has_cfg {
                        cfg_held
                            .get(&lift_to_cfg(call_nid))
                            .cloned()
                            .unwrap_or_default()
                    } else {
                        fn_held_locks.get(&fn_name).cloned().unwrap_or_default()
                    };
                    if held_at_call.is_empty() {
                        unlocked_callees.insert(callee.to_string());
                    } else {
                        callee_caller_locks
                            .entry(callee.to_string())
                            .or_default()
                            .push(held_at_call.clone());
                    }
                    // Condition-variable wait/signal/broadcast do not create nested mutex acquisition orders
                    let lower_callee = callee.to_ascii_lowercase();
                    let is_cond_api = lower_callee.contains("cond_wait")
                        || lower_callee.contains("cond_timedwait")
                        || lower_callee.contains("cond_signal")
                        || lower_callee.contains("cond_broadcast");
                    if !is_cond_api {
                    if let Some(clocks) = summaries.acquired_locks.get(callee.split("@tu").next().unwrap_or(callee.as_str())) {
                        for a in &held_at_call {
                            for b in clocks {
                                if a != b && !is_non_lock_context_sym(a) && !is_non_lock_context_sym(b)
                                    && lock_order
                                        .entry(a.clone())
                                        .or_default()
                                        .insert(b.clone())
                                {
                                    report.lock_edges += 1;
                                    let sp = s.node_span[call_nid as usize];
                                    lock_edge_loc.insert(
                                        (a.clone(), b.clone()),
                                        (file_uri.clone(), sp.start_byte, sp.len, call_nid),
                                    );
                                }
                            }
                        }
                    }
                    }
                }
            }

            if let Some(acc_nodes) = globals_by_fn.get(&fn_id) {
                for &acc_nid in acc_nodes {
                    let cfg_n = lift_to_cfg(acc_nid);
                    if let Some(ls) = cfg_held.get(&cfg_n) {
                        access_held_locks.insert((tu_idx, acc_nid), ls.clone());
                    }
                }
            }
        }
    }

    report.concurrent_entry_fns = concurrent_tasks.len();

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
                    let (furi, boff, blen, nid) = lock_edge_loc
                        .get(&(a.clone(), b.clone()))
                        .or_else(|| lock_edge_loc.get(&(b.clone(), a.clone())))
                        .cloned()
                        .unwrap_or_else(|| ("lock_order_graph".to_string(), 0, 0, 0));
                    let mut trace = Vec::new();
                    if let Some(l1) = lock_edge_loc.get(&(a.clone(), b.clone())) {
                        trace.push(TraceStep {
                            file_uri: l1.0.clone(),
                            byte_offset: l1.1,
                            byte_length: l1.2,
                            message: format!("Acquires `{}` while holding `{}`", b, a),
                            node_id: NodeId(l1.3),
                        });
                    }
                    if let Some(l2) = lock_edge_loc.get(&(b.clone(), a.clone())) {
                        trace.push(TraceStep {
                            file_uri: l2.0.clone(),
                            byte_offset: l2.1,
                            byte_length: l2.2,
                            message: format!("Acquires `{}` while holding `{}`", a, b),
                            node_id: NodeId(l2.3),
                        });
                    }
                    report.findings.push(
                        Finding::new(
                            "CWE-833-DEADLOCK",
                            format!(
                                "Lock-order inversion (potential AB-BA deadlock) between `{}` and `{}`",
                                a, b
                            ),
                            furi,
                            boff,
                            blen,
                            NodeId(nid),
                        )
                        .with_confidence(Confidence::May)
                        .with_code_flow(trace),
                    );
                }
            }
        }
    }

    // 3. True Call-Graph MHP Reachability: map each function name -> set of concurrent task instances that can reach it
    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let g_flags = graph.node_flags();
    let n = graph.num_nodes();

    let mut owner_fn = vec![u32::MAX; n];
    let mut fn_name_by_gid: FxHashMap<u32, String> = FxHashMap::default();
    let mut fn_name_to_ids: FxHashMap<String, Vec<u32>> = FxHashMap::default();
    for (tu_idx, s) in shards.iter().enumerate() {
        let base = node_bases[tu_idx];
        for nid in 0..s.node_span.len() {
            let gnid = (base as usize) + nid;
            if gnid < n
                && (kinds[gnid] == NodeKind::FunctionDecl.as_u8()
                    || kinds[gnid] == NodeKind::MethodDecl.as_u8())
            {
                let raw = graph.symbol_str(syms[gnid]);
                if !raw.is_empty() {
                    let is_static_fn = (g_flags[gnid] & NodeFlags::IS_STATIC) != 0;
                    let name = if raw.eq_ignore_ascii_case("main") {
                        format!("main@tu{}", tu_idx)
                    } else if is_static_fn {
                        format!("{}@tu{}", raw, tu_idx)
                    } else {
                        raw.to_string()
                    };
                    fn_name_by_gid.insert(gnid as u32, name.clone());
                    fn_name_to_ids.entry(name).or_default().push(gnid as u32);
                }
            }
        }
    }
    if let Some(ast) = graph.edge_layer(EdgeLayer::Ast) {
        let mut stack: Vec<(u32, u32)> = (0..n)
            .filter(|&i| {
                kinds[i] == NodeKind::FunctionDecl.as_u8()
                    || kinds[i] == NodeKind::MethodDecl.as_u8()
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

    // Map global function NodeId -> earliest thread-spawn byte offset (for happens-before startup-phase separation).
    // Propagate 2 levels upward (e.g., main() -> init_workers() -> pthread_create()) so pre-spawn calls in main()
    // are recognized as strictly happening-before any spawned worker thread!
    let mut spawner_fn_names: FxHashSet<String> = FxHashSet::default();
    let mut first_spawn_gid: FxHashMap<u32, u32> = FxHashMap::default();
    for (&(tu_idx, local_fn), &sp_byte) in &first_spawn_byte {
        let gfn = node_bases[tu_idx] + local_fn;
        first_spawn_gid.entry(gfn).and_modify(|e| *e = (*e).min(sp_byte)).or_insert(sp_byte);
        if let Some(fname) = fn_name_by_gid.get(&gfn) {
            spawner_fn_names.insert(fname.clone());
        }
    }
    let g_spans = graph.node_spans();
    if let Some(call_csr) = graph.edge_layer(EdgeLayer::Call) {
        for _ in 0..10 {
            let mut newly_added: Vec<(u32, u32, String)> = Vec::new();
            for u in 0..n {
                let cf = owner_fn[u];
                if cf == u32::MAX { continue; }
                for &v in call_csr.neighbors(NodeId(u as u32)) {
                    let tf = if owner_fn[v.0 as usize] != u32::MAX { owner_fn[v.0 as usize] } else { v.0 };
                    if let Some(tname) = fn_name_by_gid.get(&tf) {
                        if spawner_fn_names.contains(tname) {
                            let call_byte = g_spans[u].start_byte;
                            if let Some(cname) = fn_name_by_gid.get(&cf) {
                                newly_added.push((cf, call_byte, cname.clone()));
                            }
                        }
                    }
                }
            }
            if newly_added.is_empty() { break; }
            let prev_sp = spawner_fn_names.len();
            for (cf, cbyte, cname) in newly_added {
                first_spawn_gid.entry(cf).and_modify(|e| *e = (*e).min(cbyte)).or_insert(cbyte);
                spawner_fn_names.insert(cname);
            }
            if spawner_fn_names.len() == prev_sp { break; }
        }
    }

    let mut fn_call_adj: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut fn_callers: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    for layer in [EdgeLayer::Call, EdgeLayer::IndirectCall, EdgeLayer::MsgFlow] {
        if let Some(csr) = graph.edge_layer(layer) {
            for u in 0..n {
                let cf = owner_fn[u];
                if cf == u32::MAX {
                    continue;
                }
                let Some(caller_name) = fn_name_by_gid.get(&cf) else {
                    continue;
                };
                let nbrs = csr.neighbors(NodeId(u as u32));
                if layer == EdgeLayer::IndirectCall && nbrs.len() > 2 {
                    continue;
                }
                let is_pre_spawn = first_spawn_gid
                    .get(&cf)
                    .is_some_and(|&sp_byte| g_spans[u].start_byte < sp_byte);
                for &v in nbrs {
                    let target_fn = if owner_fn[v.0 as usize] != u32::MAX {
                        owner_fn[v.0 as usize]
                    } else {
                        v.0
                    };
                    let callee_name = fn_name_by_gid
                        .get(&target_fn)
                        .cloned()
                        .unwrap_or_else(|| graph.symbol_str(syms[target_fn as usize]).to_string());
                    if !callee_name.is_empty() {
                        if layer == EdgeLayer::Call || layer == EdgeLayer::IndirectCall {
                            fn_callers
                                .entry(callee_name.clone())
                                .or_default()
                                .insert(caller_name.clone());
                        }
                        // Happens-Before Startup-Phase Separation: calls strictly before the earliest thread spawn
                        // in a spawning function (e.g. main() initialization before pthread_create) cannot run in parallel with workers.
                        if !is_pre_spawn {
                            fn_call_adj
                                .entry(caller_name.clone())
                                .or_default()
                                .insert(callee_name);
                        }
                    }
                }
            }
        }
    }

    // Multi-Binary Entrypoint Isolation: compute which `main@tu<k>` executables can reach each task's spawn site.
    // Tasks owned by disjoint `main()` executables (e.g. `redis-server` vs `redis-benchmark`) NEVER MHP!
    let mut task_mains: FxHashMap<String, FxHashSet<usize>> = FxHashMap::default();
    for (task_label, _) in &concurrent_tasks {
        if let Some(rest) = task_label.strip_prefix("main@tu") {
            if let Ok(tidx) = rest.parse::<usize>() {
                task_mains.entry(task_label.clone()).or_default().insert(tidx);
            }
        } else if let Some(spawners) = task_spawners.get(task_label) {
            let mut visited: FxHashSet<String> = FxHashSet::default();
            let mut q: VecDeque<(String, usize)> = VecDeque::new();
            for sp in spawners {
                if visited.insert(sp.clone()) {
                    q.push_back((sp.clone(), 0));
                }
            }
            while let Some((cur, depth)) = q.pop_front() {
                if let Some(rest) = cur.strip_prefix("main@tu") {
                    if let Ok(tidx) = rest.parse::<usize>() {
                        task_mains.entry(task_label.clone()).or_default().insert(tidx);
                    }
                }
                if depth < 16 && visited.len() < 256 {
                    if let Some(callers) = fn_callers.get(&cur) {
                        for c in callers {
                            if visited.insert(c.clone()) {
                                q.push_back((c.clone(), depth + 1));
                            }
                        }
                    }
                }
            }
        }
    }

    // Interprocedural held-lock propagation (must-lock intersection across callers)
    let mut interproc_fn_locks: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    for (callee, lock_sets) in &callee_caller_locks {
        if unlocked_callees.contains(callee) {
            continue;
        }
        if let Some(first) = lock_sets.first() {
            let mut common = first.clone();
            for ls in lock_sets.iter().skip(1) {
                common.retain(|l| ls.contains(l));
            }
            if !common.is_empty() {
                interproc_fn_locks.insert(callee.clone(), common);
            }
        }
    }
    // Propagate interprocedural locks 4 hops down the call graph
    for _ in 0..4 {
        let snapshot = interproc_fn_locks.clone();
        let mut changed = false;
        for (caller, held) in &snapshot {
            if let Some(callees) = fn_call_adj.get(caller) {
                for callee in callees {
                    let entry = interproc_fn_locks.entry(callee.clone()).or_default();
                    let prev = entry.len();
                    for l in held {
                        entry.insert(l.clone());
                    }
                    if entry.len() > prev {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // For each concurrent task instance, BFS forward over `fn_call_adj` to compute `fn_tasks[fn]`
    const MAX_TASK_CALL_DEPTH: usize = 6;
    let mut fn_tasks: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    for (task_label, entry_fn) in &concurrent_tasks {
        if !fn_name_to_ids.contains_key(entry_fn.as_str()) {
            continue;
        }
        let mut visited: FxHashSet<String> = FxHashSet::default();
        let mut queue: std::collections::VecDeque<(String, usize)> = std::collections::VecDeque::new();
        queue.push_back((entry_fn.clone(), 0));
        while let Some((cur, depth)) = queue.pop_front() {
            if visited.insert(cur.clone()) {
                fn_tasks
                    .entry(cur.clone())
                    .or_default()
                    .insert(task_label.clone());
                if depth < MAX_TASK_CALL_DEPTH {
                    if let Some(nbrs) = fn_call_adj.get(&cur) {
                        for next in nbrs {
                            if !visited.contains(next) {
                                queue.push_back((next.clone(), depth + 1));
                            }
                        }
                    }
                }
            }
        }
    }

    // 4. Only report MHP Data Races when >= 2 distinct concurrent tasks can reach the variable with disjoint locksets!
    if concurrent_tasks.len() < 2 {
        return report;
    }

    let mut var_accesses: FxHashMap<String, Vec<(String, bool, String, u32, u32, usize, u32)>> =
        FxHashMap::default();
    for (tu_idx, s) in shards.iter().enumerate() {
        let file_uri = tu_files
            .get(tu_idx)
            .cloned()
            .unwrap_or_else(|| s.tu_name.clone());
        let base = node_bases[tu_idx];
        let n_nodes = s.node_span.len();
        let mut local_fn_names: FxHashMap<u32, String> = FxHashMap::default();
        for nid in 0..n_nodes {
            let gnid = (base as usize) + nid;
            if gnid < g_kinds.len() {
                let k = g_kinds[gnid];
                if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                    let raw = graph.symbol_str(g_syms[gnid]);
                    let is_static_fn = (g_flags[gnid] & NodeFlags::IS_STATIC) != 0;
                    let name = if raw.eq_ignore_ascii_case("main") {
                        format!("main@tu{}", tu_idx)
                    } else if is_static_fn {
                        format!("{}@tu{}", raw, tu_idx)
                    } else {
                        raw.to_string()
                    };
                    local_fn_names.insert(nid as u32, name);
                }
            }
        }
        for &g in &s.global_accesses {
            if g.is_global == 1 && g.enclosing_fn != u32::MAX {
                let v = s.symbol_str(g.var_sym).to_string();
                let fn_name = local_fn_names
                    .get(&g.enclosing_fn)
                    .cloned()
                    .unwrap_or_default();
                if v.is_empty() || fn_name.is_empty() {
                    continue;
                }
                // Skip C11/C++11 atomic & TLS variables (per-TU or cross-TU extern)
                if atomic_vars.contains(&(tu_idx, v.clone()))
                    || (!static_globals.contains(&(tu_idx, v.clone())) && global_atomic_vars.contains(&v))
                {
                    continue;
                }
                let sp = s.node_span[g.access_node as usize];
                // Skip pre-spawn initialization accesses in thread-spawning functions (including propagated spawners like main())
                let gfn_id = base + g.enclosing_fn;
                if let Some(&spawn_byte) = first_spawn_gid.get(&gfn_id).or_else(|| first_spawn_byte.get(&(tu_idx, g.enclosing_fn))) {
                    if sp.start_byte < spawn_byte {
                        continue;
                    }
                }
                // File-static globals (`static int x`) are TU-local; key by TU so separate files never collide
                let var_key = if static_globals.contains(&(tu_idx, v.clone())) {
                    format!("{}::{}", file_uri, v)
                } else {
                    v
                };
                var_accesses.entry(var_key).or_default().push((
                    fn_name,
                    g.is_write == 1,
                    file_uri.clone(),
                    sp.start_byte,
                    sp.len,
                    tu_idx,
                    g.access_node,
                ));
            }
        }
    }

    let target_dir_of = |tu_idx: usize| -> &str {
        let u = tu_files.get(tu_idx).map(|x| x.as_str()).unwrap_or("");
        match u.rfind('/') {
            Some(pos) => &u[..pos],
            None => "",
        }
    };
    let tasks_can_mhp = |t1: &str, t2: &str| -> bool {
        if t1 == t2 {
            return false;
        }
        // Two distinct `main@tu<k>` entrypoints are separate programs and NEVER run concurrently.
        if t1.starts_with("main@tu") && t2.starts_with("main@tu") {
            return false;
        }
        if main_tu_count <= 1 {
            return true;
        }
        let m1 = task_mains.get(t1).filter(|s| !s.is_empty());
        let m2 = task_mains.get(t2).filter(|s| !s.is_empty());
        match (m1, m2) {
            (Some(s1), Some(s2)) => !s1.is_disjoint(s2),
            _ => {
                // If one side is an explicit `main@tu<k>` and the other has unknown owning main,
                // require the task to be defined/spawned in TU `k` so unrelated executables in the same dir don't collide.
                if let Some(rest) = t1.strip_prefix("main@tu") {
                    return rest
                        .parse::<usize>()
                        .ok()
                        .is_some_and(|k| task_tus.get(t2).is_some_and(|tus| tus.contains(&k)));
                }
                if let Some(rest) = t2.strip_prefix("main@tu") {
                    return rest
                        .parse::<usize>()
                        .ok()
                        .is_some_and(|k| task_tus.get(t1).is_some_and(|tus| tus.contains(&k)));
                }
                // Both are non-main library/ISR tasks with unknown `main`: require same target directory.
                let dirs_of = |t: &str| -> FxHashSet<&str> {
                    task_tus
                        .get(t)
                        .map(|tus| tus.iter().map(|&tu| target_dir_of(tu)).collect())
                        .unwrap_or_default()
                };
                let d1 = dirs_of(t1);
                let d2 = dirs_of(t2);
                d1.is_empty() || d2.is_empty() || !d1.is_disjoint(&d2)
            }
        }
    };

    for (var, accs) in &var_accesses {
        // ISO C/C++ MHP Happens-Before: only accesses reachable from concurrent tasks can race.
        // Single-threaded pre-spawn startup writes (not in `fn_tasks`) Happen-Before worker threads!
        let concurrent_accs: Vec<&(String, bool, String, u32, u32, usize, u32)> = accs
            .iter()
            .filter(|a| fn_tasks.contains_key(&a.0))
            .collect();
        if concurrent_accs.is_empty() {
            continue;
        }
        let mut accessing_tasks: FxHashSet<&str> = FxHashSet::default();
        let mut writing_tasks: FxHashSet<&str> = FxHashSet::default();
        let mut non_main_tasks: FxHashSet<&str> = FxHashSet::default();
        for &&(ref fn_name, is_write, _, _, _, _, _) in &concurrent_accs {
            if let Some(tasks) = fn_tasks.get(fn_name) {
                for t in tasks {
                    if !t.starts_with("main@tu") {
                        non_main_tasks.insert(t.as_str());
                    }
                    accessing_tasks.insert(t.as_str());
                    if is_write {
                        writing_tasks.insert(t.as_str());
                    }
                }
            }
        }
        // Multiple `main()` functions in different TUs are separate programs and NEVER run concurrently.
        if non_main_tasks.is_empty() {
            continue;
        }
        // A data race requires >= 1 WRITE in a concurrent task and >= 1 access in a DISTINCT MHP task (never Read-Read!).
        let mut valid_racing_tasks: FxHashSet<&str> = FxHashSet::default();
        for &tw in &writing_tasks {
            for &ta in &accessing_tasks {
                if tasks_can_mhp(tw, ta) {
                    valid_racing_tasks.insert(tw);
                    valid_racing_tasks.insert(ta);
                }
            }
        }
        if valid_racing_tasks.len() < 2 {
            continue;
        }
        if main_tu_count > 1 && var.contains("::") {
            let acc_tus: FxHashSet<usize> = accs.iter().map(|a| a.5).collect();
            if acc_tus.len() == 1 {
                let only_tu = *acc_tus.iter().next().unwrap();
                let tu_has_task = valid_racing_tasks.iter().any(|&t| {
                    !t.starts_with("main@tu")
                        && task_tus.get(t).is_some_and(|tus| tus.contains(&only_tu))
                });
                if !tu_has_task {
                    continue;
                }
            }
        }

        // Restrict lockset & trace to accesses belonging to tasks that actually participate in an MHP racing pair!
        let racing_accs: Vec<&(String, bool, String, u32, u32, usize, u32)> = concurrent_accs
            .iter()
            .copied()
            .filter(|a| {
                fn_tasks
                    .get(&a.0)
                    .is_some_and(|ts| ts.iter().any(|t| valid_racing_tasks.contains(t.as_str())))
            })
            .collect();
        if racing_accs.is_empty() {
            continue;
        }

        let mut common_locks: Option<FxHashSet<String>> = None;
        for &(fn_name, _, _, _, _, tu_idx, acc_nid) in &racing_accs {
            let mut ls = access_held_locks
                .get(&(*tu_idx, *acc_nid))
                .cloned()
                .or_else(|| fn_held_locks.get(fn_name).cloned())
                .unwrap_or_default();
            if let Some(ip_locks) = interproc_fn_locks.get(fn_name) {
                ls.extend(ip_locks.iter().cloned());
            }
            common_locks = match common_locks {
                None => Some(ls),
                Some(prev) => Some(prev.intersection(&ls).cloned().collect()),
            };
        }
        if common_locks.map_or(true, |c| c.is_empty()) {
            let first = racing_accs[0];
            let trace: Vec<TraceStep> = racing_accs
                .iter()
                .take(4)
                .map(|a| TraceStep {
                    file_uri: a.2.clone(),
                    byte_offset: a.3,
                    byte_length: a.4,
                    message: format!(
                        "{} of `{}` in `{}`",
                        if a.1 { "Write" } else { "Read" },
                        var,
                        a.0
                    ),
                    node_id: NodeId(a.6),
                })
                .collect();
            let mut task_labels: Vec<String> = valid_racing_tasks
                .iter()
                .map(|&t| if t.starts_with("main@tu") { "main".to_string() } else { t.to_string() })
                .collect();
            task_labels.sort();
            task_labels.dedup();
            report.mhp_races_detected += 1;
            report.findings.push(
                Finding::new(
                    "CWE-362-DATA-RACE",
                    format!(
                        "MHP data race on shared mutable global `{}` across {} concurrent task(s) [{}] with disjoint locksets",
                        var,
                        task_labels.len(),
                        task_labels.into_iter().take(4).collect::<Vec<_>>().join(", ")
                    ),
                    first.2.clone(),
                    first.3,
                    first.4,
                    NodeId(first.6),
                )
                .with_confidence(Confidence::May)
                .with_code_flow(trace),
            );
        }
    }

    report
}

#[inline]
fn is_non_lock_context_sym(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    l == "tsdn" || l == "tsd" || l.ends_with("->tsdn") || l.ends_with(".tsdn") || l.contains("tsd_tsdn")
}
