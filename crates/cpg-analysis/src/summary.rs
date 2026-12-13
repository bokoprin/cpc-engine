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
    /// Possible writes through a formal pointer, not proof of initialization
    /// or a non-null postcondition. Includes direct forwarding wrappers.
    pub written_params: FxHashMap<String, FxHashSet<usize>>,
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
    /// Functions whose return values are statically proven non-zero (e.g. non-zero constants / guarded returns).
    pub returns_nonzero: FxHashSet<String>,
    /// Function name -> parameter indices where every observed call site in the project passes a statically non-zero value.
    pub nonzero_params: FxHashMap<String, FxHashSet<usize>>,
    /// Bi-abduction Precondition: Function name -> parameter indices used as an unguarded divisor inside the function.
    pub div_params: FxHashMap<String, FxHashSet<usize>>,
    /// Bi-abduction Postcondition: Functions that explicitly return `NULL`/`nullptr` on an error path alongside non-null returns.
    pub nullable_returns: FxHashSet<String>,
    /// Bi-abduction Postcondition: Function name -> out-pointer parameter indices initialized (`*param = ...`) by the function.
    pub out_param_inits: FxHashMap<String, FxHashSet<usize>>,
    /// Allocation family returned by a function: `0 = malloc/calloc`, `1 = new`, `2 = new[]`.
    pub returns_alloc_kind: FxHashMap<String, u8>,
    /// Deallocation family performed on `(fn_name, param_idx)`: `0 = free`, `1 = delete`, `2 = delete[]`.
    pub frees_param_kind: FxHashMap<(String, usize), u8>,
    /// Allocation family written to an out-pointer `(fn_name, param_idx)`: `0 = malloc/calloc`, `1 = new`, `2 = new[]`.
    pub out_param_alloc_kind: FxHashMap<(String, usize), u8>,
    /// Cross-TU CHA+RTA virtual dispatch table: `Base::method` -> concrete instantiated `Derived::method` overrides.
    pub vtable_overrides: FxHashMap<String, Vec<String>>,
    /// Guarded Bi-Abduction: `(ret == 0) => (*out_param != NULL)` (POSIX/OpenSSL/leveldb style).
    pub out_param_on_zero_ret: FxHashMap<String, FxHashSet<usize>>,
    /// Guarded Bi-Abduction: `(ret != 0) => (*out_param != NULL)` (boolean `true`/`1` success style).
    pub out_param_on_nonzero_ret: FxHashMap<String, FxHashSet<usize>>,
    /// Functions that never return to their caller (zero `return` statements + unconditional abort/exit/error-throw).
    pub noreturn_fns: FxHashSet<String>,
    /// Guarded Bi-Abduction: Function name -> parameter indices validated non-zero when function returns success.
    pub validates_nonzero_param: FxHashMap<String, FxHashSet<usize>>,
    /// Whole-Program Struct/Class Field & Global Variable Non-Zero Invariants (`Record::field` or `global::var`).
    /// Present iff >= 1 provably non-zero write exists and 0 potentially-zero writes exist across the entire program.
    pub nonzero_invariants: FxHashSet<String>,
    /// Struct fields / globals with an observed unguarded or zero write (must NOT be suppressed by heuristics).
    pub zeroable_invariants: FxHashSet<String>,
    /// Whole-Program Struct/Class Pointer Field Non-Null Invariants (`Record::field`).
    pub nonnull_field_invariants: FxHashSet<String>,
    /// Phase B: Automatically inferred custom lock-acquire functions (`fn_name -> lock_param_idx`).
    pub inferred_lock_fns: FxHashMap<String, usize>,
    /// Phase B: Automatically inferred custom lock-release functions (`fn_name -> lock_param_idx`).
    pub inferred_unlock_fns: FxHashMap<String, usize>,
    /// Phase B: Automatically inferred C++ RAII scoped lock guard class names.
    pub inferred_raii_lock_types: FxHashSet<String>,
}

/// Strips balanced C++ template argument lists `<...>` from a function or qualified method name
/// (e.g., `destroy<Node>` -> `destroy`, `ns::Box<int>::reset` -> `ns::Box::reset`).
pub fn strip_template_args(name: &str) -> String {
    if !name.contains('<') {
        return name.to_string();
    }
    let mut out = String::with_capacity(name.len());
    let mut depth = 0usize;
    for ch in name.chars() {
        match ch {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out
}

pub fn compute_function_summaries(shards: &[TuShard]) -> FunctionSummaries {
    compute_function_summaries_with_db(shards, &LibraryModelDb::builtin())
}

pub fn compute_function_summaries_with_db(
    shards: &[TuShard],
    lib_db: &LibraryModelDb,
) -> FunctionSummaries {
    let mut sum = FunctionSummaries::default();
    for inf in [
        "xmalloc", "xcalloc", "xrealloc", "xstrdup", "xstrndup",
        "xmemdupz", "xmemdup", "xasprintf", "xstrfmt",
        "g_malloc", "g_malloc0", "g_malloc_n", "g_malloc0_n",
        "g_new", "g_new0", "g_strdup", "g_strndup",
        "zmalloc", "zcalloc", "zrealloc", "zstrdup",
        "emalloc", "ecalloc", "erealloc", "estrdup", "estrndup",
        "palloc", "palloc0", "repalloc", "pstrdup",
    ] {
        sum.nonnull_returns.insert(inf.to_string());
    }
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

    fn is_free_like_fn_name(name: &str) -> bool {
        let low = name.to_ascii_lowercase();
        [
            "free", "destroy", "delete", "release", "dealloc", "cleanup", "close", "dispose",
            "unref", "drop",
        ]
        .iter()
        .any(|kw| low.contains(kw))
    }

    // Collect per-function param names, calls, frees, locks, and return expressions
    struct FnInfo {
        name: String,
        params: Vec<String>,
        calls: Vec<(String, Vec<String>, bool)>,
        freed_vars: FxHashSet<String>,
        returned_vars: FxHashSet<String>,
        heap_vars: FxHashSet<String>,
        deref_vars: FxHashSet<String>,
        guarded_vars: FxHashSet<String>,
        locks: Vec<String>,
        return_count: usize,
        nonzero_return_count: usize,
        returned_callees: Vec<String>,
        div_vars: FxHashSet<String>,
        has_null_return: bool,
        has_nonnull_return: bool,
        out_init_vars: FxHashSet<String>,
        freed_var_kinds: FxHashMap<String, u8>,
        heap_var_kinds: FxHashMap<String, u8>,
        out_heap_vars: FxHashMap<String, u8>,
        has_zero_ret: bool,
        has_neg_ret: bool,
        has_pos_ret: bool,
    }

    let mut all_fns: Vec<FnInfo> = Vec::new();
    let mut raw_vtable: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut instantiated_classes: FxHashSet<String> = FxHashSet::default();

    for s in shards {
        let n = s.num_nodes();
        let mut fn_idx_map: FxHashMap<u32, usize> = FxHashMap::default();
        let mut fn_ast_children: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut ast_parent = vec![u32::MAX; n];
        let mut cdg_targets: FxHashSet<u32> = FxHashSet::default();

        if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Ast.as_u32(), |(l, _)| *l) {
            for &(src, dst) in &s.edges[pos].1 {
                fn_ast_children.entry(src).or_default().push(dst);
                if (dst as usize) < n {
                    ast_parent[dst as usize] = src;
                }
            }
        }
        if let Ok(pos) = s.edges.binary_search_by_key(&EdgeLayer::Cdg.as_u32(), |(l, _)| *l) {
            for &(_, dst) in &s.edges[pos].1 {
                cdg_targets.insert(dst);
            }
        }

        let is_conditionally_executed = |start_nid: u32| -> bool {
            let mut cur = start_nid;
            for _ in 0..32 {
                if cur == u32::MAX || (cur as usize) >= n {
                    break;
                }
                let k = s.node_kind[cur as usize];
                if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                    break;
                }
                if cdg_targets.contains(&cur)
                    || k == NodeKind::IfStmt.as_u8()
                    || k == NodeKind::SwitchStmt.as_u8()
                    || k == NodeKind::CaseStmt.as_u8()
                    || k == NodeKind::LoopStmt.as_u8()
                {
                    return true;
                }
                cur = ast_parent[cur as usize];
            }
            false
        };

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
                    return_count: 0,
                    nonzero_return_count: 0,
                    returned_callees: Vec::new(),
                    div_vars: FxHashSet::default(),
                    has_null_return: false,
                    has_nonnull_return: false,
                    out_init_vars: FxHashSet::default(),
                    freed_var_kinds: FxHashMap::default(),
                    heap_var_kinds: FxHashMap::default(),
                    out_heap_vars: FxHashMap::default(),
                    has_zero_ret: false,
                    has_neg_ret: false,
                    has_pos_ret: false,
                });
            }
        }

        // Flow-insensitive may-write only. Follow pointer copies within the
        // same function. Address-of and loads change indirection levels.
        let mut copies: FxHashMap<(u32, &str), Vec<&str>> = FxHashMap::default();
        for pc in &s.ptr_constraints {
            if pc.kind == 1 {
                let (dst, src) = (s.symbol_str(pc.lhs_sym), s.symbol_str(pc.rhs_sym));
                if !dst.is_empty() && !src.is_empty() {
                    copies.entry((pc.enclosing_fn, dst)).or_default().push(src);
                }
            }
        }
        // Scalar stores (*dst = value) need not generate points-to constraints.
        // Match the LHS only, never a dereference on the right hand side.
        for (&op, children) in &fn_ast_children {
            let kind = |id: u32| s.node_kind[id as usize];
            let sym = |id: u32| s.symbol_str(s.node_sym[id as usize].0);
            if kind(op) != NodeKind::BinaryOp.as_u8() || sym(op) != "=" || children.len() != 2 {
                continue;
            }
            let lhs = children[0];
            if kind(lhs) != NodeKind::UnaryOp.as_u8() || sym(lhs) != "*" {
                continue;
            }
            let Some(&[base]) = fn_ast_children.get(&lhs).map(Vec::as_slice) else { continue };
            if kind(base) != NodeKind::Identifier.as_u8() || sym(base).is_empty() {
                continue;
            }
            let mut owner = ast_parent[op as usize];
            for _ in 0..n {
                if let Some(&idx) = fn_idx_map.get(&owner) {
                    let f = &all_fns[idx];
                    let mut pending = vec![sym(base)];
                    let mut seen = FxHashSet::default();
                    while let Some(name) = pending.pop() {
                        if !seen.insert(name) {
                            continue;
                        }
                        if let Some(pos) = f.params.iter().position(|param| param == name) {
                            sum.written_params.entry(f.name.clone()).or_default().insert(pos);
                        }
                        if let Some(sources) = copies.get(&(owner, name)) {
                            pending.extend(sources.iter().copied());
                        }
                    }
                    break;
                }
                let Some(&parent) = ast_parent.get(owner as usize) else { break };
                owner = parent;
            }
        }

        let mut call_args_by_call: FxHashMap<u32, Vec<(u16, &str, i64)>> = FxHashMap::default();
        for ca in &s.call_args {
            call_args_by_call
                .entry(ca.call_node)
                .or_default()
                .push((ca.arg_index, s.symbol_str(ca.arg_sym), ca.arg_int));
        }

        for &cs in &s.call_sites {
            if let Some(&fidx) = fn_idx_map.get(&cs.enclosing_fn) {
                let callee = s.symbol_str(cs.callee_sym).to_string();
                let fmt_arg = |sym: &str, iv: i64| -> String {
                    if !sym.is_empty() {
                        sym.to_string()
                    } else if iv != cpg_builder::NO_INT_VAL {
                        iv.to_string()
                    } else {
                        String::new()
                    }
                };
                let args = if let Some(cargs) = call_args_by_call.get(&cs.call_node) {
                    let max_i = cargs.iter().map(|a| a.0 as usize).max().unwrap_or(0);
                    let mut v = vec![String::new(); max_i + 1];
                    for &(idx, sym, iv) in cargs {
                        v[idx as usize] = fmt_arg(sym, iv);
                    }
                    v
                } else {
                    vec![
                        fmt_arg(s.symbol_str(cs.arg0_sym), cs.arg0_int),
                        fmt_arg(s.symbol_str(cs.arg1_sym), cs.arg1_int),
                        fmt_arg(s.symbol_str(cs.arg2_sym), cs.arg2_int),
                    ]
                };
                let is_uncond = !is_conditionally_executed(cs.call_node);
                all_fns[fidx].calls.push((callee, args, is_uncond));
            }
        }

        // Cross-TU CHA vtable overrides from InitBinding (both Fuzzy & Clang frontends)
        for ib in &s.init_bindings {
            if ib.is_func_ptr != 0 {
                let base_k = s.symbol_str(ib.table_sym);
                let impl_k = s.symbol_str(ib.val_sym);
                if base_k.contains("::") && impl_k.contains("::") && base_k != impl_k {
                    raw_vtable
                        .entry(strip_template_args(base_k))
                        .or_default()
                        .insert(strip_template_args(impl_k));
                }
            }
        }
        // RTA concrete class instantiation discovery (stack/value objects, new T, make_unique<T>)
        for nid in 0..n {
            let k = s.node_kind[nid];
            if k == NodeKind::VarDecl.as_u8() {
                let ty = s.symbol_str(s.node_type[nid].0).trim();
                if !ty.is_empty() && !ty.contains('*') && !ty.contains('&') {
                    let clean = ty
                        .trim_start_matches("const ")
                        .trim_start_matches("struct ")
                        .trim_start_matches("class ")
                        .trim();
                    let base_cls = strip_template_args(clean);
                    if !base_cls.is_empty() && !matches!(base_cls.as_str(), "int"|"char"|"void"|"bool"|"size_t"|"long"|"short"|"float"|"double"|"auto") {
                        instantiated_classes.insert(base_cls);
                    }
                }
            } else if k == NodeKind::CallExpr.as_u8() {
                let sym = s.symbol_str(s.node_sym[nid].0);
                for pat in ["make_unique<", "make_shared<", "new "] {
                    if let Some((_, rest)) = sym.split_once(pat) {
                        let cls = rest.split(|c: char| matches!(c, '>' | '(' | '[' | ' ' | '{' | ','))
                            .next()
                            .unwrap_or("")
                            .trim();
                        if !cls.is_empty() {
                            instantiated_classes.insert(strip_template_args(cls));
                        }
                    }
                }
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
                        if gm.const_val != 2
                            && (!is_conditionally_executed(gm.node_id)
                                || is_free_like_fn_name(&all_fns[fidx].name))
                        {
                            let aux = if gm.aux_sym != u32::MAX {
                                s.symbol_str(gm.aux_sym)
                            } else {
                                ""
                            };
                            let dk: Option<u8> = if gm.const_val == 1 || aux == "delete[]" {
                                Some(2)
                            } else if aux == "delete" {
                                Some(1)
                            } else if aux == "free" {
                                Some(0)
                            } else {
                                None
                            };
                            if let Some(k) = dk {
                                all_fns[fidx].freed_var_kinds.insert(v.clone(), k);
                            }
                            all_fns[fidx].freed_vars.insert(v);
                        }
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
                    3 => {
                        if gm.is_guarded == 0 && !is_conditionally_executed(gm.node_id) {
                            all_fns[fidx].div_vars.insert(v);
                        }
                    }
                    7 => {
                        if let Some(deref) = v.strip_prefix('*') {
                            let base = deref.trim();
                            if !base.is_empty() {
                                all_fns[fidx].out_init_vars.insert(base.to_string());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        for &pc in &s.ptr_constraints {
            if let Some(&fidx) = fn_idx_map.get(&pc.enclosing_fn) {
                let v = s.symbol_str(pc.lhs_sym).to_string();
                if v.is_empty() {
                    continue;
                }
                let rsym = s.symbol_str(pc.rhs_sym);
                if pc.kind == 4 {
                    let ak: Option<u8> = if rsym.starts_with("heap_arr@") || rsym.starts_with("heap_arr_null@") {
                        Some(2)
                    } else if rsym.starts_with("heap_new@") {
                        Some(1)
                    } else if rsym.starts_with("heap@") {
                        Some(0)
                    } else {
                        None
                    };
                    if let Some(k) = ak {
                        if rsym.starts_with("heap@") || rsym.starts_with("heap_arr_null@") {
                            all_fns[fidx].heap_vars.insert(v.clone());
                        }
                        if let Some(deref) = v.strip_prefix('*') {
                            let base = deref.trim();
                            if !base.is_empty() {
                                all_fns[fidx].out_heap_vars.insert(base.to_string(), k);
                                all_fns[fidx].out_init_vars.insert(base.to_string());
                            }
                        } else {
                            all_fns[fidx].heap_var_kinds.insert(v.clone(), k);
                        }
                    }
                    // RTA: record concrete dynamic class name from `heap_new@ClassName:file:node`
                    if let Some(rest) = rsym.strip_prefix("heap_new@") {
                        if let Some(cls) = rest.split(':').next() {
                            if !cls.is_empty() && cls.bytes().next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_') {
                                instantiated_classes.insert(strip_template_args(cls));
                            }
                        }
                    }
                } else if pc.kind == 3 {
                    all_fns[fidx].out_init_vars.insert(v);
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

        fn is_static_nonzero_sym(sym: &str) -> bool {
            let t = sym.trim().trim_matches(|c| c == '(' || c == ')').trim();
            if t.is_empty() {
                return false;
            }
            if t.starts_with("sizeof") {
                return true;
            }
            let num = t.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L' | 'f' | 'F'));
            if let Some(hex) = num.strip_prefix("0x").or_else(|| num.strip_prefix("0X")) {
                if let Ok(v) = u64::from_str_radix(hex, 16) {
                    return v != 0;
                }
            } else if num.bytes().next().is_some_and(|b| b.is_ascii_digit()) {
                if let Ok(v) = num.parse::<f64>() {
                    return v != 0.0 && v.is_finite();
                }
            }
            if t.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_') {
                let ups = t.chars().filter(|c| c.is_ascii_uppercase()).count();
                if ups >= 3 || (ups >= 2 && t.contains('_')) {
                    return true;
                }
            }
            false
        }

        // Capture returned identifiers/calls inside ReturnStmt via AST
        for (&fn_nid, &fidx) in &fn_idx_map {
            let mut stack = vec![fn_nid];
            while let Some(u) = stack.pop() {
                if s.node_kind[u as usize] == NodeKind::ReturnStmt.as_u8() {
                    let rs = s.symbol_str(s.node_sym[u as usize].0);
                    // Skip synthetic break/continue/goto ReturnStmt nodes
                    if matches!(rs, "break" | "continue" | "goto") {
                        continue;
                    }
                    all_fns[fidx].return_count += 1;
                    let mut this_ret_nonzero = false;
                    let mut direct_ret_syms: Vec<String> = Vec::new();
                    let mut rstack = vec![u];
                    while let Some(ru) = rstack.pop() {
                        if let Some(rchildren) = fn_ast_children.get(&ru) {
                            for &rc in rchildren {
                                let sym = s.symbol_str(s.node_sym[rc as usize].0);
                                let rk = s.node_kind[rc as usize];
                                if !sym.is_empty() {
                                    all_fns[fidx].returned_vars.insert(sym.to_string());
                                    if ru == u {
                                        direct_ret_syms.push(sym.to_string());
                                        if rk == NodeKind::Literal.as_u8() && is_static_nonzero_sym(sym) {
                                            this_ret_nonzero = true;
                                        } else if rk == NodeKind::CallExpr.as_u8() {
                                            all_fns[fidx].returned_callees.push(sym.to_string());
                                        }
                                    }
                                }
                                rstack.push(rc);
                            }
                        }
                    }
                    if !this_ret_nonzero
                        && direct_ret_syms.len() == 1
                        && (is_static_nonzero_sym(&direct_ret_syms[0])
                            || all_fns[fidx].guarded_vars.contains(&direct_ret_syms[0]))
                    {
                        this_ret_nonzero = true;
                    }
                    if this_ret_nonzero {
                        all_fns[fidx].nonzero_return_count += 1;
                    }
                    if !direct_ret_syms.is_empty() {
                        let ds = direct_ret_syms[0].as_str();
                        if matches!(ds, "0" | "false") && direct_ret_syms.len() == 1 {
                            all_fns[fidx].has_zero_ret = true;
                        } else if ds == "-" || ds == "unary" || ds.starts_with('-') || matches!(ds, "EINVAL" | "ENOMEM" | "EIO") {
                            all_fns[fidx].has_neg_ret = true;
                        } else if matches!(ds, "1" | "true") {
                            all_fns[fidx].has_pos_ret = true;
                        }
                    }
                    if direct_ret_syms.len() == 1 && matches!(direct_ret_syms[0].as_str(), "NULL" | "nullptr") {
                        all_fns[fidx].has_null_return = true;
                    } else if !direct_ret_syms.is_empty()
                        && !direct_ret_syms.iter().all(|ds| matches!(ds.as_str(), "NULL" | "nullptr" | "0"))
                    {
                        all_fns[fidx].has_nonnull_return = true;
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

    // Seed function-pointer struct fields bound to standard allocators / deallocators
    // (e.g., hiredis `hiredisAllocFns = { .mallocFn = malloc, .freeFn = free }`)
    for s in shards {
        for ib in &s.init_bindings {
            let target = s.symbol_str(ib.val_sym);
            let table = s.symbol_str(ib.table_sym);
            let field = s.symbol_str(ib.field_sym);
            if field.is_empty() {
                continue;
            }
            let is_alloc = matches!(
                target,
                "malloc" | "calloc" | "realloc" | "strdup" | "strndup" | "aligned_alloc" | "valloc" | "memalign"
            );
            let is_free = matches!(target, "free" | "cfree");
            if is_alloc {
                for key in [
                    field.to_string(),
                    if !table.is_empty() { format!("{table}.{field}") } else { String::new() },
                    if !table.is_empty() { format!("{table}::{field}") } else { String::new() },
                    if table.contains("::") { table.to_string() } else { String::new() },
                ] {
                    if !key.is_empty() {
                        sum.returns_heap.insert(key.clone());
                        sum.returns_alloc_kind.insert(key, 0u8);
                    }
                }
            }
            if is_free {
                for key in [
                    field.to_string(),
                    if !table.is_empty() { format!("{table}.{field}") } else { String::new() },
                    if !table.is_empty() { format!("{table}::{field}") } else { String::new() },
                    if table.contains("::") { table.to_string() } else { String::new() },
                ] {
                    if !key.is_empty() {
                        sum.frees_param.entry(key.clone()).or_default().insert(0);
                        sum.frees_param_kind.insert((key, 0), 0u8);
                    }
                }
            }
        }
    }

    // Seed direct summaries
    let defined_fn_names: FxHashSet<&str> = all_fns.iter().map(|f| f.name.as_str()).collect();
    for f in &all_fns {
        for (p_idx, pname) in f.params.iter().enumerate() {
            if f.freed_vars.contains(pname) {
                sum.frees_param
                    .entry(f.name.clone())
                    .or_default()
                    .insert(p_idx);
                if let Some(&dk) = f.freed_var_kinds.get(pname) {
                    sum.frees_param_kind.insert((f.name.clone(), p_idx), dk);
                }
            }
            if let Some(&oak) = f.out_heap_vars.get(pname) {
                sum.out_param_heap
                    .entry(f.name.clone())
                    .or_default()
                    .insert(p_idx);
                sum.out_param_alloc_kind.insert((f.name.clone(), p_idx), oak);
                if f.has_zero_ret && f.has_neg_ret {
                    sum.out_param_on_zero_ret
                        .entry(f.name.clone())
                        .or_default()
                        .insert(p_idx);
                } else if f.has_zero_ret && f.has_pos_ret {
                    sum.out_param_on_nonzero_ret
                        .entry(f.name.clone())
                        .or_default()
                        .insert(p_idx);
                }
            }
            if f.deref_vars.contains(pname) && !f.guarded_vars.contains(pname) {
                sum.deref_params
                    .entry(f.name.clone())
                    .or_default()
                    .insert(p_idx);
            }
            if f.div_vars.contains(pname) && !f.guarded_vars.contains(pname) {
                sum.div_params
                    .entry(f.name.clone())
                    .or_default()
                    .insert(p_idx);
            }
            if f.out_init_vars.contains(pname) {
                sum.out_param_inits
                    .entry(f.name.clone())
                    .or_default()
                    .insert(p_idx);
            }
        }
        // Check-or-abort allocator wrappers (e.g. xmalloc, zmalloc): allocates heap, guards it, and calls abort/exit/oom
        let calls_abort_or_assert = f.calls.iter().any(|(c, _, _)| {
            let low = c.to_ascii_lowercase();
            matches!(
                c.as_str(),
                "abort" | "exit" | "_exit" | "uv_fatal_error" | "longjmp" | "siglongjmp"
                    | "err" | "errx" | "ereport" | "elog" | "assert" | "Assert"
            )
                || low.contains("oom")
                || low.contains("fatal")
                || low.contains("panic")
                || low.ends_with("_assert")
                || low.ends_with("_assert0")
                || low.ends_with("_assert1")
                || c.starts_with("CHECK")
                || c.starts_with("DCHECK")
                || c.starts_with("ABSL_CHECK")
                || c.starts_with("ABSL_DCHECK")
        });
        if calls_abort_or_assert
            && !f.has_null_return
            && !f.returned_vars.is_empty()
            && f.returned_vars.iter().all(|rv| f.guarded_vars.contains(rv))
        {
            sum.nonnull_returns.insert(f.name.clone());
        }
        // Interprocedural noreturn detection: zero `return` statements + calls abort/exit/longjmp/error-thrower.
        // Never suffix-guess a defined project function as noreturn (its actual body is analyzed by fixpoint propagation);
        // also avoid `*_abort` suffix guessing since library operations like `LZ4F_mt_abort` / `tx_abort` return normally.
        let calls_hard_noreturn = f.calls.iter().any(|(c, args, _)| {
            let low = c.to_ascii_lowercase();
            if matches!(c.as_str(), "ereport" | "elog" | "ereport_domain") {
                return args.first().is_some_and(|a| matches!(a.trim(), "ERROR" | "FATAL" | "PANIC"));
            }
            let is_std_nr = matches!(
                c.as_str(),
                "abort" | "exit" | "_exit" | "_Exit" | "quick_exit" | "longjmp" | "siglongjmp"
                    | "err" | "errx" | "verr" | "verrx" | "uv_fatal_error"
            );
            let is_ext_suffix_nr = !defined_fn_names.contains(c.as_str())
                && (low.ends_with("_fatal") || low.ends_with("_panic") || low.ends_with("_die"));
            is_std_nr || is_ext_suffix_nr
        });
        let has_uncond_hard_noreturn = f.calls.iter().any(|(c, args, is_uncond)| {
            if !*is_uncond { return false; }
            let low = c.to_ascii_lowercase();
            if matches!(c.as_str(), "ereport" | "elog" | "ereport_domain") {
                return args.first().is_some_and(|a| matches!(a.trim(), "ERROR" | "FATAL" | "PANIC"));
            }
            let is_std_nr = matches!(
                c.as_str(),
                "abort" | "exit" | "_exit" | "_Exit" | "quick_exit" | "thrd_exit"
                    | "longjmp" | "_longjmp" | "siglongjmp"
                    | "err" | "errx" | "verr" | "verrx" | "uv_fatal_error"
            );
            let is_ext_suffix_nr = !defined_fn_names.contains(c.as_str())
                && (low.ends_with("_fatal") || low.ends_with("_panic") || low.ends_with("_die"));
            is_std_nr || is_ext_suffix_nr
        });
        if (f.return_count == 0 && calls_hard_noreturn) || has_uncond_hard_noreturn {
            sum.noreturn_fns.insert(f.name.clone());
        }
        if f.return_count >= 2 && !f.params.is_empty() {
            for (p_idx, pname) in f.params.iter().enumerate() {
                if f.guarded_vars.contains(pname) {
                    sum.validates_nonzero_param
                        .entry(f.name.clone())
                        .or_default()
                        .insert(p_idx);
                }
            }
        }
        if f.returned_vars
            .iter()
            .any(|rv| f.heap_vars.contains(rv) || sum.returns_heap.contains(rv))
        {
            sum.returns_heap.insert(f.name.clone());
        }
        for rv in &f.returned_vars {
            if let Some(&ak) = f.heap_var_kinds.get(rv) {
                sum.returns_alloc_kind.entry(f.name.clone()).or_insert(ak);
            }
        }
        if !f.locks.is_empty() {
            sum.acquired_locks.insert(f.name.clone(), f.locks.clone());
        }
        if f.return_count > 0 && f.nonzero_return_count == f.return_count {
            sum.returns_nonzero.insert(f.name.clone());
        }
        let is_param_null_propagator = !f.params.is_empty()
            && f.params.iter().any(|p| f.guarded_vars.contains(p));
        if f.has_null_return
            && f.has_nonnull_return
            && f.return_count >= 2
            && !is_param_null_propagator
            && !sum.nonnull_returns.contains(&f.name)
        {
            sum.nullable_returns.insert(f.name.clone());
        }
    }

    // Collect call-site argument observations for `nonzero_params`:
    // A parameter (fn_name, idx) is nonzero if >= 1 call site passes a statically nonzero value
    // and ZERO call sites pass 0 or an unconstrained/unknown argument.
    let mut param_arg_stats: FxHashMap<(String, usize), (usize, usize)> = FxHashMap::default(); // (total_calls, nonzero_calls)
    let is_const_nz_arg = |arg: &str, caller: &FnInfo| -> bool {
        let t = arg.trim().trim_matches(|c| c == '(' || c == ')').trim();
        if t.is_empty() {
            return false;
        }
        if t.starts_with("sizeof") || t == "getpagesize()" || t == "sysconf(_SC_CLK_TCK)" {
            return true;
        }
        let num = t.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L' | 'f' | 'F'));
        if let Some(hex) = num.strip_prefix("0x").or_else(|| num.strip_prefix("0X")) {
            if let Ok(v) = u64::from_str_radix(hex, 16) {
                return v != 0;
            }
        } else if num.bytes().next().is_some_and(|b| b.is_ascii_digit()) {
            if let Ok(v) = num.parse::<f64>() {
                return v != 0.0 && v.is_finite();
            }
        }
        if t.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_') {
            let ups = t.chars().filter(|c| c.is_ascii_uppercase()).count();
            if ups >= 3 || (ups >= 2 && t.contains('_')) {
                return true;
            }
        }
        let _ = caller;
        false
    };
    for f in &all_fns {
        for (callee, args, _) in &f.calls {
            for (i, arg) in args.iter().enumerate() {
                if arg.is_empty() {
                    continue;
                }
                let entry = param_arg_stats.entry((callee.clone(), i)).or_insert((0, 0));
                entry.0 += 1;
                if is_const_nz_arg(arg, f) {
                    entry.1 += 1;
                }
            }
        }
    }
    for ((callee, pidx), (total, nz)) in param_arg_stats {
        if total >= 1 && total == nz {
            sum.nonzero_params.entry(callee).or_default().insert(pidx);
        }
    }

    // Finalize Cross-TU CHA + RTA virtual override table
    for (base_k, impls) in raw_vtable {
        let mut all_impls: Vec<String> = impls.into_iter().collect();
        all_impls.sort();
        let rta_filtered: Vec<String> = all_impls
            .iter()
            .filter(|imp| {
                imp.rsplit_once("::")
                    .is_some_and(|(cls, _)| instantiated_classes.contains(cls))
            })
            .cloned()
            .collect();
        let final_impls = if !rta_filtered.is_empty() {
            rta_filtered
        } else {
            all_impls
        };
        if !final_impls.is_empty() {
            sum.vtable_overrides.insert(base_k, final_impls);
        }
    }

    // Fixed-point bottom-up propagation across call chains, templates, and CHA/RTA virtual dispatch
    for _ in 0..8 {
        let mut changed_vt = false;
        // Propagate summaries from concrete RTA overrides up to virtual Base::method
        for (base_m, overrides) in sum.vtable_overrides.clone() {
            if overrides.is_empty() {
                continue;
            }
            // frees_param: if ALL concrete RTA overrides free param i, Base::method frees param i
            if let Some(first_freed) = sum.frees_param.get(&overrides[0]).cloned() {
                for p_idx in first_freed {
                    if overrides.iter().all(|ov| sum.frees_param.get(ov).is_some_and(|s| s.contains(&p_idx))) {
                        if sum.frees_param.entry(base_m.clone()).or_default().insert(p_idx) {
                            changed_vt = true;
                        }
                        if let Some(&dk) = sum.frees_param_kind.get(&(overrides[0].clone(), p_idx)) {
                            if overrides.iter().all(|ov| sum.frees_param_kind.get(&(ov.clone(), p_idx)) == Some(&dk)) {
                                sum.frees_param_kind.insert((base_m.clone(), p_idx), dk);
                            }
                        }
                    }
                }
            }
            // deref_params: if ALL concrete RTA overrides unconditionally deref param i, Base::method does
            if let Some(first_deref) = sum.deref_params.get(&overrides[0]).cloned() {
                for p_idx in first_deref {
                    if overrides.iter().all(|ov| sum.deref_params.get(ov).is_some_and(|s| s.contains(&p_idx))) {
                        if sum.deref_params.entry(base_m.clone()).or_default().insert(p_idx) {
                            changed_vt = true;
                        }
                    }
                }
            }
            // returns_alloc_kind: if ALL concrete RTA overrides return same alloc kind
            if let Some(&ak) = sum.returns_alloc_kind.get(&overrides[0]) {
                if overrides.iter().all(|ov| sum.returns_alloc_kind.get(ov) == Some(&ak)) {
                    if sum.returns_alloc_kind.insert(base_m.clone(), ak).is_none() {
                        changed_vt = true;
                    }
                }
            }
            // acquired_locks: union across overrides for deadlock detection
            for ov in &overrides {
                if let Some(clocks) = sum.acquired_locks.get(ov).cloned() {
                    let entry = sum.acquired_locks.entry(base_m.clone()).or_default();
                    for l in clocks {
                        if !entry.contains(&l) {
                            entry.push(l);
                            changed_vt = true;
                        }
                    }
                }
            }
        }
        let mut changed = false;
        for f in &all_fns {
            let allow_free_prop = f.calls.len() <= 20 || is_free_like_fn_name(&f.name);
            for (raw_callee, args, is_uncond) in &f.calls {
                let norm_callee = strip_template_args(raw_callee);
                let field_tail = raw_callee.rsplit(['.', '>', ':']).next().unwrap_or(raw_callee);
                let callee_owned: String;
                let callee = if sum.frees_param.contains_key(raw_callee)
                    || sum.deref_params.contains_key(raw_callee)
                    || sum.div_params.contains_key(raw_callee)
                    || sum.returns_heap.contains(raw_callee)
                    || sum.returns_alloc_kind.contains_key(raw_callee)
                    || sum.acquired_locks.contains_key(raw_callee)
                {
                    raw_callee
                } else if sum.frees_param.contains_key(field_tail)
                    || sum.returns_heap.contains(field_tail)
                    || sum.returns_alloc_kind.contains_key(field_tail)
                {
                    callee_owned = field_tail.to_string();
                    &callee_owned
                } else {
                    &norm_callee
                };
                if let Some(writes) = sum.written_params.get(callee).cloned() {
                    for pos in writes {
                        let Some(arg) = args.get(pos).filter(|a| !a.is_empty()) else { continue };
                        if let Some(i) = f.params.iter().position(|p| p == arg) {
                            changed |= sum.written_params.entry(f.name.clone()).or_default().insert(i);
                        }
                    }
                }
                // Propagate `frees_param` only on unconditional call sites in wrapper/free-like functions
                if *is_uncond && allow_free_prop {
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
                                    if let Some(&dk) = sum.frees_param_kind.get(&(callee.clone(), p_idx)) {
                                        sum.frees_param_kind.insert((f.name.clone(), caller_pidx), dk);
                                    }
                                }
                            }
                        }
                    }
                }
                // Propagate `div_params` on unconditional call sites
                if *is_uncond {
                    if let Some(callee_divs) = sum.div_params.get(callee).cloned() {
                        for p_idx in callee_divs {
                            if let Some(arg_name) = args.get(p_idx) {
                                if let Some(caller_pidx) =
                                    f.params.iter().position(|p| p == arg_name)
                                {
                                    if !f.guarded_vars.contains(arg_name)
                                        && sum
                                            .div_params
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
                    if let Some(callee_oh) = sum.out_param_heap.get(callee).cloned() {
                        for p_idx in callee_oh {
                            if let Some(arg_name) = args.get(p_idx) {
                                if let Some(caller_pidx) =
                                    f.params.iter().position(|p| p == arg_name)
                                {
                                    if sum
                                        .out_param_heap
                                        .entry(f.name.clone())
                                        .or_default()
                                        .insert(caller_pidx)
                                    {
                                        changed = true;
                                    }
                                    if let Some(&oak) = sum.out_param_alloc_kind.get(&(callee.clone(), p_idx)) {
                                        sum.out_param_alloc_kind.insert((f.name.clone(), caller_pidx), oak);
                                    }
                                    if f.returned_callees.iter().any(|rc| rc == callee) {
                                        if sum.out_param_on_zero_ret.get(callee).is_some_and(|set| set.contains(&p_idx))
                                            && sum.out_param_on_zero_ret.entry(f.name.clone()).or_default().insert(caller_pidx)
                                        {
                                            changed = true;
                                        }
                                        if sum.out_param_on_nonzero_ret.get(callee).is_some_and(|set| set.contains(&p_idx))
                                            && sum.out_param_on_nonzero_ret.entry(f.name.clone()).or_default().insert(caller_pidx)
                                        {
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if let Some(callee_outs) = sum.out_param_inits.get(callee).cloned() {
                        for p_idx in callee_outs {
                            if let Some(arg_name) = args.get(p_idx) {
                                if let Some(caller_pidx) =
                                    f.params.iter().position(|p| p == arg_name)
                                {
                                    if sum
                                        .out_param_inits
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
                }
                // Propagate `noreturn_fns` transitively (zero returns OR unconditional call to a noreturn callee)
                if (f.return_count == 0 || *is_uncond) && sum.noreturn_fns.contains(callee) {
                    if sum.noreturn_fns.insert(f.name.clone()) {
                        changed = true;
                    }
                }
                // Bi-Abduction: if function guards all returned vars and calls a `noreturn_fns` error handler (and never returns NULL),
                // its return value is guaranteed NonNull!
                if !f.has_null_return
                    && !f.returned_vars.is_empty()
                    && f.returned_vars.iter().all(|rv| f.guarded_vars.contains(rv))
                    && sum.noreturn_fns.contains(callee)
                {
                    if sum.nonnull_returns.insert(f.name.clone()) {
                        sum.returns_heap.remove(&f.name);
                        sum.nullable_returns.remove(&f.name);
                        changed = true;
                    }
                }
                // Propagate `nonnull_returns` through pure non-null wrapper functions
                if !f.has_null_return
                    && !f.returned_callees.is_empty()
                    && f.returned_callees.iter().all(|rc| sum.nonnull_returns.contains(rc))
                {
                    if sum.nonnull_returns.insert(f.name.clone()) {
                        sum.returns_heap.remove(&f.name);
                        sum.nullable_returns.remove(&f.name);
                        changed = true;
                    }
                }
                // Propagate `returns_heap` and `returns_alloc_kind` (skip if guaranteed nonnull)
                if sum.returns_heap.contains(callee)
                    && !sum.nonnull_returns.contains(callee)
                    && !sum.nonnull_returns.contains(&f.name)
                    && (f.returned_vars.contains(raw_callee)
                        || f.returned_vars.contains(callee)
                        || f.returned_callees.iter().any(|rc| rc == raw_callee || rc == callee))
                {
                    if sum.returns_heap.insert(f.name.clone()) {
                        changed = true;
                    }
                }
                if let Some(&ak) = sum.returns_alloc_kind.get(callee) {
                    if f.returned_vars.contains(raw_callee) || f.returned_vars.contains(callee) {
                        if sum.returns_alloc_kind.insert(f.name.clone(), ak).is_none() {
                            changed = true;
                        }
                    }
                }
                // Propagate `returns_nonzero` when all returns are either direct non-zero or call a `returns_nonzero` callee
                if f.return_count > 0
                    && !f.returned_callees.is_empty()
                    && f.nonzero_return_count + f.returned_callees.len() >= f.return_count
                    && f.returned_callees.iter().all(|rc| sum.returns_nonzero.contains(rc))
                {
                    if sum.returns_nonzero.insert(f.name.clone()) {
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
        if !changed && !changed_vt {
            break;
        }
    }

    // Phase A: Whole-Program Struct/Class Field & Global Variable Invariant Inference (`GuardMeta.kind == 16`)
    // Uses Sound Co-Inductive Greatest Fixed Point (GFP) + Base-Case Non-Zero Reachability:
    // - Self-copies (`a->f = b->f` of same canonical `Record::field`) preserve the invariant.
    // - Cross-field copies (`a->f = b->g`) hold iff `b->g` is also in `nonzero_invariants`.
    // - Interprocedural writes (`s->f = param` / `s->f = nz_fn()`) hold if `param in nonzero_params` or `nz_fn in returns_nonzero`.
    // - Any unguarded or zero write immediately kills the invariant (zero over-suppression).
    let mut fn_meta_by_id: FxHashMap<(usize, u32), (String, Vec<String>)> = FxHashMap::default();
    for (tu_idx, s) in shards.iter().enumerate() {
        let mut ast_children: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        if let Some((_, ast_edges)) = s.edges.iter().find(|(l, _)| *l == EdgeLayer::Ast as u32) {
            for &(p, c) in ast_edges {
                ast_children.entry(p).or_default().push(c);
            }
        }
        for nid in 0..s.node_kind.len() {
            let k = s.node_kind[nid];
            if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                let fname = s.symbol_str(s.node_sym[nid].0).to_string();
                let mut params = Vec::new();
                if let Some(ch) = ast_children.get(&(nid as u32)) {
                    for &c in ch {
                        if s.node_kind[c as usize] == NodeKind::ParamDecl.as_u8() {
                            params.push(s.symbol_str(s.node_sym[c as usize].0).to_string());
                        }
                    }
                }
                fn_meta_by_id.insert((tu_idx, nid as u32), (fname, params));
            }
        }
    }
    let mut base_nz_keys: FxHashSet<String> = FxHashSet::default();
    let mut killed_keys: FxHashSet<String> = FxHashSet::default();
    let mut copy_deps: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut all_int_keys: FxHashSet<String> = FxHashSet::default();
    let mut ptr_has_nn: FxHashSet<String> = FxHashSet::default();
    let mut ptr_has_null: FxHashSet<String> = FxHashSet::default();
    for (tu_idx, s) in shards.iter().enumerate() {
        for gm in &s.guard_metas {
            if gm.kind != 16 {
                continue;
            }
            let key = s.symbol_str(gm.var_sym);
            if key.is_empty() {
                continue;
            }
            let aux = if gm.aux_sym != u32::MAX {
                s.symbol_str(gm.aux_sym)
            } else {
                ""
            };
            match gm.const_val {
                1 => {
                    all_int_keys.insert(key.to_string());
                    base_nz_keys.insert(key.to_string());
                }
                0 => {
                    all_int_keys.insert(key.to_string());
                    let upgraded = !aux.is_empty()
                        && (sum.returns_nonzero.contains(aux.split('(').next().unwrap_or("").trim())
                            || fn_meta_by_id.get(&(tu_idx, gm.enclosing_fn)).is_some_and(
                                |(fname, params)| {
                                    sum.nonzero_params.get(fname).is_some_and(|nz_pidxs| {
                                        params
                                            .iter()
                                            .enumerate()
                                            .any(|(i, p)| p == aux && nz_pidxs.contains(&i))
                                    })
                                },
                            ));
                    if upgraded {
                        base_nz_keys.insert(key.to_string());
                    } else if aux == key {
                        // Inductive self-copy `a->f = b->f` preserves invariant
                    } else if aux.contains("::") {
                        copy_deps
                            .entry(key.to_string())
                            .or_default()
                            .insert(aux.to_string());
                    } else {
                        killed_keys.insert(key.to_string());
                    }
                }
                2 => {
                    ptr_has_nn.insert(key.to_string());
                }
                3 => {
                    if !aux.is_empty()
                        && sum
                            .nonnull_returns
                            .contains(aux.split('(').next().unwrap_or("").trim())
                    {
                        ptr_has_nn.insert(key.to_string());
                    } else {
                        ptr_has_null.insert(key.to_string());
                    }
                }
                _ => {}
            }
        }
    }
    // GFP elimination: remove any key whose copy dependency is not in `surviving`
    let mut surviving: FxHashSet<String> = all_int_keys
        .into_iter()
        .filter(|k| !killed_keys.contains(k))
        .collect();
    for _ in 0..8 {
        let mut to_remove = Vec::new();
        for k in &surviving {
            if let Some(deps) = copy_deps.get(k) {
                if deps.iter().any(|d| !surviving.contains(d)) {
                    to_remove.push(k.clone());
                }
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for k in to_remove {
            surviving.remove(&k);
        }
    }
    // Base-case reachability: only keep surviving keys grounded in >= 1 direct non-zero write
    let mut grounded: FxHashSet<String> = surviving
        .iter()
        .filter(|k| base_nz_keys.contains(*k))
        .cloned()
        .collect();
    for _ in 0..8 {
        let mut added = Vec::new();
        for k in &surviving {
            if !grounded.contains(k) {
                if let Some(deps) = copy_deps.get(k) {
                    if deps.iter().any(|d| grounded.contains(d)) {
                        added.push(k.clone());
                    }
                }
            }
        }
        if added.is_empty() {
            break;
        }
        for k in added {
            grounded.insert(k);
        }
    }
    sum.nonzero_invariants = grounded;
    sum.zeroable_invariants = killed_keys;
    sum.nonnull_field_invariants = ptr_has_nn
        .into_iter()
        .filter(|k| !ptr_has_null.contains(k))
        .collect();

    // Phase B: Automatic Custom Lock Wrapper, Atomic Spinlock & C++ RAII Lock Guard Identification
    let mut lock_fns: FxHashMap<String, usize> = FxHashMap::default();
    let mut unlock_fns: FxHashMap<String, usize> = FxHashMap::default();
    for lf in [
        "pthread_mutex_lock", "pthread_mutex_trylock", "pthread_rwlock_wrlock", "pthread_rwlock_rdlock",
        "pthread_spin_lock", "mtx_lock", "sem_wait", "sem_trywait", "EnterCriticalSection",
        "AcquireSRWLockExclusive", "AcquireSRWLockShared", "os_unfair_lock_lock",
        "mutex_lock", "spin_lock", "raw_spin_lock", "down_read", "down_write", "xSemaphoreTake",
    ] {
        lock_fns.insert(lf.to_string(), 0);
    }
    for uf in [
        "pthread_mutex_unlock", "pthread_rwlock_unlock", "pthread_spin_unlock", "mtx_unlock",
        "sem_post", "LeaveCriticalSection", "ReleaseSRWLockExclusive", "ReleaseSRWLockShared",
        "os_unfair_lock_unlock", "mutex_unlock", "spin_unlock", "raw_spin_unlock",
        "up_read", "up_write", "xSemaphoreGive",
    ] {
        unlock_fns.insert(uf.to_string(), 0);
    }

    let mut fn_has_direct_lock: FxHashMap<String, usize> = FxHashMap::default();
    let mut fn_has_direct_unlock: FxHashMap<String, usize> = FxHashMap::default();
    let mut fn_atomic_acq: FxHashMap<String, usize> = FxHashMap::default();
    let mut fn_atomic_rel: FxHashMap<String, usize> = FxHashMap::default();
    let mut fn_calls_detail: FxHashMap<String, Vec<(String, Vec<String>)>> = FxHashMap::default();
    let mut fn_params_by_name: FxHashMap<String, Vec<String>> = FxHashMap::default();
    let mut fn_node_count: FxHashMap<String, usize> = FxHashMap::default();

    for ((_, _), (fname, params)) in &fn_meta_by_id {
        if !fname.is_empty() {
            fn_params_by_name.entry(fname.clone()).or_insert_with(|| params.clone());
        }
    }
    for (tu_idx, s) in shards.iter().enumerate() {
        for ev in &s.lock_events {
            if let Some((fname, params)) = fn_meta_by_id.get(&(tu_idx, ev.enclosing_fn)) {
                let lsym = s.symbol_str(ev.lock_sym);
                let pidx = params.iter().position(|p| lsym == p || lsym.starts_with(&format!("{}->", p)) || lsym.starts_with(&format!("{}.", p))).unwrap_or(0);
                if ev.is_unlock == 0 {
                    fn_has_direct_lock.entry(fname.clone()).or_insert(pidx);
                } else {
                    fn_has_direct_unlock.entry(fname.clone()).or_insert(pidx);
                }
            }
        }
        for gm in &s.guard_metas {
            if gm.kind == 17 {
                if let Some((fname, params)) = fn_meta_by_id.get(&(tu_idx, gm.enclosing_fn)) {
                    let vs = s.symbol_str(gm.var_sym);
                    let pidx = params.iter().position(|p| vs == p || vs.starts_with(&format!("{}->", p)) || vs.starts_with(&format!("{}.", p))).unwrap_or(0);
                    if gm.const_val == 1 {
                        fn_atomic_acq.entry(fname.clone()).or_insert(pidx);
                    } else if gm.const_val == 2 {
                        fn_atomic_rel.entry(fname.clone()).or_insert(pidx);
                    }
                }
            }
        }
        for cs in &s.call_sites {
            if let Some((fname, _)) = fn_meta_by_id.get(&(tu_idx, cs.enclosing_fn)) {
                *fn_node_count.entry(fname.clone()).or_insert(0) += 1;
                let cname = s.symbol_str(cs.callee_sym).to_string();
                let mut args = Vec::with_capacity(3);
                for asym in [cs.arg0_sym, cs.arg1_sym, cs.arg2_sym] {
                    if asym != u32::MAX {
                        args.push(s.symbol_str(asym).to_string());
                    } else {
                        args.push(String::new());
                    }
                }
                fn_calls_detail.entry(fname.clone()).or_default().push((cname, args));
            }
        }
    }

    for (fname, &pidx) in &fn_has_direct_lock {
        if !fn_has_direct_unlock.contains_key(fname) && !fn_atomic_rel.contains_key(fname) {
            lock_fns.entry(fname.clone()).or_insert(pidx);
        }
    }
    for (fname, &pidx) in &fn_has_direct_unlock {
        if !fn_has_direct_lock.contains_key(fname) && !fn_atomic_acq.contains_key(fname) {
            unlock_fns.entry(fname.clone()).or_insert(pidx);
        }
    }
    for (fname, &pidx) in &fn_atomic_acq {
        let low = fname.to_ascii_lowercase();
        let is_small = fn_node_count.get(fname).copied().unwrap_or(0) <= 25;
        if is_small && !fn_atomic_rel.contains_key(fname) && !fn_has_direct_unlock.contains_key(fname)
            && !low.contains("unlock") && !low.contains("release")
        {
            lock_fns.entry(fname.clone()).or_insert(pidx);
        }
    }
    for (fname, &pidx) in &fn_atomic_rel {
        let low = fname.to_ascii_lowercase();
        let is_small = fn_node_count.get(fname).copied().unwrap_or(0) <= 10;
        if is_small && !fn_atomic_acq.contains_key(fname) && !fn_has_direct_lock.contains_key(fname)
            && (low.contains("unlock") || low.contains("release") || low.contains("unspin") || low.contains("lock_rel"))
        {
            unlock_fns.entry(fname.clone()).or_insert(pidx);
        }
    }

    for _hop in 0..8 {
        let mut changed = false;
        for (fname, calls) in &fn_calls_detail {
            let calls_lock = calls.iter().find_map(|(cn, args)| {
                lock_fns.get(cn).map(|&g_idx| (cn, args, g_idx))
            });
            let calls_unlock = calls.iter().find_map(|(cn, args)| {
                unlock_fns.get(cn).map(|&g_idx| (cn, args, g_idx))
            });
            if let (Some((_, args, g_idx)), None) = (calls_lock, calls_unlock) {
                if !lock_fns.contains_key(fname) && !fn_has_direct_unlock.contains_key(fname) {
                    let arg_s = args.get(g_idx).map(|x| x.as_str()).unwrap_or("");
                    let pidx = fn_params_by_name
                        .get(fname)
                        .and_then(|ps| {
                            ps.iter().position(|p| {
                                !p.is_empty()
                                    && (arg_s == p
                                        || arg_s.starts_with(&format!("{}->", p))
                                        || arg_s.starts_with(&format!("{}.", p)))
                            })
                        })
                        .unwrap_or(0);
                    lock_fns.insert(fname.clone(), pidx);
                    changed = true;
                }
            } else if let (None, Some((_, args, g_idx))) = (calls_lock, calls_unlock) {
                if !unlock_fns.contains_key(fname) && !fn_has_direct_lock.contains_key(fname) {
                    let arg_s = args.get(g_idx).map(|x| x.as_str()).unwrap_or("");
                    let pidx = fn_params_by_name
                        .get(fname)
                        .and_then(|ps| {
                            ps.iter().position(|p| {
                                !p.is_empty()
                                    && (arg_s == p
                                        || arg_s.starts_with(&format!("{}->", p))
                                        || arg_s.starts_with(&format!("{}.", p)))
                            })
                        })
                        .unwrap_or(0);
                    unlock_fns.insert(fname.clone(), pidx);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut raii_types: FxHashSet<String> = FxHashSet::default();
    for fname in lock_fns.keys() {
        if let Some((cls, meth)) = fname.rsplit_once("::") {
            let short_cls = cls.rsplit("::").next().unwrap_or(cls);
            if meth == short_cls {
                let dtor_name = format!("{}::~{}", cls, short_cls);
                if unlock_fns.contains_key(&dtor_name) || unlock_fns.contains_key(&format!("~{}", short_cls)) {
                    raii_types.insert(cls.to_string());
                    raii_types.insert(short_cls.to_string());
                }
            }
        } else if unlock_fns.contains_key(&format!("~{}", fname)) {
            raii_types.insert(fname.to_string());
        }
    }
    sum.inferred_lock_fns = lock_fns;
    sum.inferred_unlock_fns = unlock_fns;
    sum.inferred_raii_lock_types = raii_types;
    sum
}

#[cfg(test)]
mod tests {
    use super::*;
    use cpg_builder::{GuardMeta, TuShardBuilder};
    use cpg_core::{EdgeLayer, NodeFlags, NodeKind, Span, SymbolId};

    #[test]
    fn conditional_free_is_not_promoted_to_frees_param_but_unconditional_wrapper_is() {
        let mut b = TuShardBuilder::with_capacity("summary_test.c", 16, 16);
        let sp = Span { file_id: 0, start_byte: 0, len: 10 };
        let tu = b.add_node(NodeKind::TranslationUnit, NodeFlags::IS_DEFINITION, SymbolId::NONE, SymbolId::NONE, sp);

        // 1. `process_client(client *c)` with `if (err) free(c);` -> must NOT be in frees_param
        let fn1_sym = b.intern("process_client");
        let p1_sym = b.intern("c");
        let free_sym = b.intern("free");
        let fn1 = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, fn1_sym, SymbolId::NONE, sp);
        let p1 = b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, p1_sym, SymbolId::NONE, sp);
        let if_n = b.add_node(NodeKind::IfStmt, NodeFlags::NONE, SymbolId::NONE, SymbolId::NONE, sp);
        let free1 = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, free_sym, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, fn1);
        b.add_edge(EdgeLayer::Ast, fn1, p1);
        b.add_edge(EdgeLayer::Ast, fn1, if_n);
        b.add_edge(EdgeLayer::Ast, if_n, free1);
        b.add_edge(EdgeLayer::Cdg, if_n, free1);
        b.add_guard_meta(GuardMeta {
            const_val: 0,
            node_id: free1.0,
            enclosing_fn: fn1.0,
            var_sym: p1_sym.0,
            aux_sym: u32::MAX,
            kind: 4,
            is_guarded: 0,
            _pad: [0; 6],
        });

        // 2. `my_free_wrapper(void *p)` with unconditional `free(p);` -> MUST be in frees_param
        let fn2_sym = b.intern("my_free_wrapper");
        let p2_sym = b.intern("p");
        let fn2 = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, fn2_sym, SymbolId::NONE, sp);
        let p2 = b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, p2_sym, SymbolId::NONE, sp);
        let free2 = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, free_sym, SymbolId::NONE, sp);
        b.add_edge(EdgeLayer::Ast, tu, fn2);
        b.add_edge(EdgeLayer::Ast, fn2, p2);
        b.add_edge(EdgeLayer::Ast, fn2, free2);
        b.add_guard_meta(GuardMeta {
            const_val: 0,
            node_id: free2.0,
            enclosing_fn: fn2.0,
            var_sym: p2_sym.0,
            aux_sym: u32::MAX,
            kind: 4,
            is_guarded: 0,
            _pad: [0; 6],
        });

        let shards = vec![b.finish()];
        let db = LibraryModelDb::builtin();
        let sum = compute_function_summaries_with_db(&shards, &db);
        assert!(
            !sum.frees_param.contains_key("process_client"),
            "conditional free inside process_client must not seed frees_param"
        );
        assert!(
            sum.frees_param.get("my_free_wrapper").is_some_and(|s| s.contains(&0)),
            "unconditional wrapper must seed frees_param[0]"
        );
    }
}
