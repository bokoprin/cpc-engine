//! Bottom-up Interprocedural Function Summary Engine.
//! Computes per-function summaries across all TUs so UAF, Double-Free, NULL-Deref, and Deadlock
//! analyses propagate seamlessly across wrapper functions:
//! - `frees_param[fn_name]`: parameter indices (`0..=2`) that `fn_name` frees (directly or transitively)
//! - `returns_heap[fn_name]`: `fn_name` returns a freshly heap-allocated (potentially NULL) pointer
//! - `acquired_locks[fn_name]`: ordered sequence of locks acquired inside `fn_name` (for cross-function AB-BA deadlocks!)

use crate::lib_models::LibraryModelDb;
use cpg_builder::TuShard;
use cpg_core::{EdgeLayer, NodeKind};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Debug, Clone, Default)]
pub struct FunctionSummaries {
    /// Function name -> set of parameter indices freed by this function (supports arbitrary arg index).
    pub frees_param: FxHashMap<String, FxHashSet<usize>>,
    /// Functions that return heap-allocated / nullable pointers (e.g. `malloc`, `calloc`, custom alloc wrappers).
    pub returns_heap: FxHashSet<String>,
    /// Function name -> set of out-pointer parameter indices allocated by this function (`alloc(&p)`).
    pub out_param_heap: FxHashMap<String, FxHashSet<usize>>,
    /// Function name -> ordered list of lock names acquired inside it.
    pub acquired_locks: FxHashMap<String, Vec<String>>,
    /// Functions whose return values are guaranteed non-null (e.g. `xmalloc`-style check-or-abort or `&local`).
    pub nonnull_returns: FxHashSet<String>,
    /// Function name -> parameter indices unconditionally dereferenced inside the function.
    pub deref_params: FxHashMap<String, FxHashSet<usize>>,
}

pub fn compute_function_summaries(shards: &[TuShard]) -> FunctionSummaries {
    compute_function_summaries_with_db(shards, &LibraryModelDb::builtin())
}

pub fn compute_function_summaries_with_db(
    shards: &[TuShard],
    lib_db: &LibraryModelDb,
) -> FunctionSummaries {
    let mut sum = FunctionSummaries::default();
    for (name, am) in &lib_db.allocs {
        if am.out_arg.is_none() {
            sum.returns_heap.insert(name.clone());
        } else if let Some(oi) = am.out_arg {
            sum.out_param_heap.entry(name.clone()).or_default().insert(oi);
        }
    }
    for (name, fm) in &lib_db.frees {
        if !fm.conditional {
            sum.frees_param.entry(name.clone()).or_default().insert(fm.ptr_arg);
        }
    }

    // Collect per-function param names, calls, frees, locks, and return expressions
    struct FnInfo {
        name: String,
        params: Vec<String>,
        calls: Vec<(String, Vec<String>)>,
        freed_vars: FxHashSet<String>,
        returned_vars: FxHashSet<String>,
        heap_vars: FxHashSet<String>,
        deref_vars: FxHashSet<String>,
        guarded_vars: FxHashSet<String>,
        locks: Vec<String>,
    }

    let mut all_fns: Vec<FnInfo> = Vec::new();

    for s in shards {
        let n = s.num_nodes();
        let mut fn_idx_map: FxHashMap<u32, usize> = FxHashMap::default();
        let mut fn_ast_children: FxHashMap<u32, Vec<u32>> = FxHashMap::default();

        if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l) {
            for &(src, dst) in &s.edges[pos].1 {
                fn_ast_children.entry(src).or_default().push(dst);
            }
        }

        for nid in 0..n {
            let k = s.node_kind[nid];
            if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                let name = s.symbol_str(s.node_sym[nid].0).to_string();
                if name.is_empty() {
                    continue;
                }
                let mut params = Vec::new();
                if let Some(children) = fn_ast_children.get(&(nid as u32)) {
                    for &c in children {
                        if s.node_kind[c as usize] == NodeKind::ParamDecl.as_u8() {
                            params.push(s.symbol_str(s.node_sym[c as usize].0).to_string());
                        }
                    }
                }
                let idx = all_fns.len();
                fn_idx_map.insert(nid as u32, idx);
                all_fns.push(FnInfo {
                    name,
                    params,
                    calls: Vec::new(),
                    freed_vars: FxHashSet::default(),
                    returned_vars: FxHashSet::default(),
                    heap_vars: FxHashSet::default(),
                    deref_vars: FxHashSet::default(),
                    guarded_vars: FxHashSet::default(),
                    locks: Vec::new(),
                });
            }
        }

        let mut call_args_by_call: FxHashMap<u32, Vec<(u16, &str)>> = FxHashMap::default();
        for ca in &s.call_args {
            call_args_by_call
                .entry(ca.call_node)
                .or_default()
                .push((ca.arg_index, s.symbol_str(ca.arg_sym)));
        }

        for &cs in &s.call_sites {
            if let Some(&fidx) = fn_idx_map.get(&cs.enclosing_fn) {
                let callee = s.symbol_str(cs.callee_sym).to_string();
                let args = if let Some(cargs) = call_args_by_call.get(&cs.call_node) {
                    let max_i = cargs.iter().map(|a| a.0 as usize).max().unwrap_or(0);
                    let mut v = vec![String::new(); max_i + 1];
                    for &(idx, sym) in cargs {
                        v[idx as usize] = sym.to_string();
                    }
                    v
                } else {
                    vec![
                        s.symbol_str(cs.arg0_sym).to_string(),
                        s.symbol_str(cs.arg1_sym).to_string(),
                        s.symbol_str(cs.arg2_sym).to_string(),
                    ]
                };
                all_fns[fidx].calls.push((callee, args));
            }
        }

        for &gm in &s.guard_metas {
            if let Some(&fidx) = fn_idx_map.get(&gm.enclosing_fn) {
                let v = s.symbol_str(gm.var_sym).to_string();
                if v.is_empty() {
                    continue;
                }
                match gm.kind {
                    4 => {
                        all_fns[fidx].freed_vars.insert(v);
                    }
                    2 => {
                        if gm.is_guarded == 0 {
                            all_fns[fidx].deref_vars.insert(v);
                        } else {
                            all_fns[fidx].guarded_vars.insert(v);
                        }
                    }
                    0 => {
                        all_fns[fidx].guarded_vars.insert(v);
                    }
                    _ => {}
                }
            }
        }

        for &pc in &s.ptr_constraints {
            if pc.kind == 4 && s.symbol_str(pc.rhs_sym).starts_with("heap@") {
                if let Some(&fidx) = fn_idx_map.get(&pc.enclosing_fn) {
                    let v = s.symbol_str(pc.lhs_sym).to_string();
                    if !v.is_empty() {
                        all_fns[fidx].heap_vars.insert(v);
                    }
                }
            }
        }

        for &le in &s.lock_events {
            if le.is_unlock == 0 {
                if let Some(&fidx) = fn_idx_map.get(&le.enclosing_fn) {
                    let l = s.symbol_str(le.lock_sym).to_string();
                    if !l.is_empty() && !all_fns[fidx].locks.contains(&l) {
                        all_fns[fidx].locks.push(l);
                    }
                }
            }
        }

        // Capture returned identifiers/calls inside ReturnStmt via AST
        for (&fn_nid, &fidx) in &fn_idx_map {
            let mut stack = vec![fn_nid];
            while let Some(u) = stack.pop() {
                if s.node_kind[u as usize] == NodeKind::ReturnStmt.as_u8() {
                    let mut rstack = vec![u];
                    while let Some(ru) = rstack.pop() {
                        if let Some(rchildren) = fn_ast_children.get(&ru) {
                            for &rc in rchildren {
                                let sym = s.symbol_str(s.node_sym[rc as usize].0);
                                if !sym.is_empty() {
                                    all_fns[fidx].returned_vars.insert(sym.to_string());
                                }
                                rstack.push(rc);
                            }
                        }
                    }
                } else if let Some(ch) = fn_ast_children.get(&u) {
                    for &c in ch {
                        if s.node_kind[c as usize] != NodeKind::FunctionDecl.as_u8() {
                            stack.push(c);
                        }
                    }
                }
            }
        }
    }

    // Seed direct summaries
    for f in &all_fns {
        for (p_idx, pname) in f.params.iter().enumerate() {
            if f.freed_vars.contains(pname) {
                sum.frees_param
                    .entry(f.name.clone())
                    .or_default()
                    .insert(p_idx);
            }
            if f.deref_vars.contains(pname) && !f.guarded_vars.contains(pname) {
                sum.deref_params
                    .entry(f.name.clone())
                    .or_default()
                    .insert(p_idx);
            }
        }
        // Check-or-abort allocator wrappers (e.g. xmalloc): allocates heap, guards it, and calls abort/exit
        let calls_abort = f
            .calls
            .iter()
            .any(|(c, _)| matches!(c.as_str(), "abort" | "exit" | "_exit" | "uv_fatal_error"));
        if calls_abort
            && !f.returned_vars.is_empty()
            && f.returned_vars.iter().all(|rv| f.guarded_vars.contains(rv))
        {
            sum.nonnull_returns.insert(f.name.clone());
        }
        if f.returned_vars
            .iter()
            .any(|rv| f.heap_vars.contains(rv) || sum.returns_heap.contains(rv))
        {
            sum.returns_heap.insert(f.name.clone());
        }
        if !f.locks.is_empty() {
            sum.acquired_locks.insert(f.name.clone(), f.locks.clone());
        }
    }

    // Fixed-point bottom-up propagation across call chains (up to 8 levels deep)
    for _ in 0..8 {
        let mut changed = false;
        for f in &all_fns {
            for (callee, args) in &f.calls {
                // Propagate `frees_param`
                if let Some(callee_freed) = sum.frees_param.get(callee).cloned() {
                    for p_idx in callee_freed {
                        if let Some(arg_name) = args.get(p_idx) {
                            if let Some(caller_pidx) =
                                f.params.iter().position(|p| p == arg_name)
                            {
                                if sum
                                    .frees_param
                                    .entry(f.name.clone())
                                    .or_default()
                                    .insert(caller_pidx)
                                {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                // Propagate `returns_heap`
                if sum.returns_heap.contains(callee) && f.returned_vars.contains(callee) {
                    if sum.returns_heap.insert(f.name.clone()) {
                        changed = true;
                    }
                }
                // Propagate `acquired_locks` for cross-function lock-order deadlock detection
                if let Some(clocks) = sum.acquired_locks.get(callee).cloned() {
                    let entry = sum.acquired_locks.entry(f.name.clone()).or_default();
                    for l in clocks {
                        if !entry.contains(&l) {
                            entry.push(l);
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    sum
}
