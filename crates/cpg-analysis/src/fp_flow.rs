//! Flow-sensitive function-pointer and callback state tracking.
//!
//! Tracks definite strong updates (reassignments, setter helpers, NULL resets)
//! and sound weak updates / CFG joins across branches and aliased pointers.

use crate::AndersenResult;
use cpg_builder::TuShard;
use cpg_core::{NodeFlags, NodeKind};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Debug, Clone)]
enum RhsSpec {
    Param(usize),
    ConstFn(u32),
    Null,
}

#[derive(Debug, Clone)]
enum TargetSpec {
    Global(String),
    ParamField { obj_param: usize, field: String },
}

#[derive(Debug, Clone)]
struct FpEffect {
    target: TargetSpec,
    rhs: RhsSpec,
    strong: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ValState {
    /// Definitely tracked set of function GIDs (empty set = explicitly reset to NULL).
    Known(FxHashSet<u32>),
    /// Unknown / polluted value — fall back to flow-insensitive resolution.
    Unknown,
}

fn norm_fp_key(raw: &str) -> String {
    let mut s = raw.trim();
    loop {
        if let Some(inner) = s.strip_prefix('(').and_then(|x| x.strip_suffix(')')) {
            s = inner.trim();
        } else if let Some(inner) = s.strip_prefix('*') {
            s = inner.trim();
        } else if let Some(inner) = s.strip_prefix('&') {
            s = inner.trim();
        } else {
            break;
        }
    }
    s.replace("->", ".")
}

fn is_null_token(raw: &str) -> bool {
    let t = raw.trim();
    t == "__null" || t == "0" || t == "NULL" || t == "nullptr" || t == "(void*)0" || t == "(void *)0"
}

fn join_state(a: &ValState, b: &ValState) -> ValState {
    match (a, b) {
        (ValState::Unknown, _) | (_, ValState::Unknown) => ValState::Unknown,
        (ValState::Known(sa), ValState::Known(sb)) => {
            let mut out = sa.clone();
            out.extend(sb.iter().copied());
            ValState::Known(out)
        }
    }
}

type Environment = FxHashMap<String, ValState>;

/// A reached predecessor with no information is not an unreached block.
/// A missing key on either incoming path widens to Unknown, independent of order.
fn join_env(dst: &mut Environment, src: &Environment) -> bool {
    let mut changed = false;
    for (key, value) in dst.iter_mut() {
        if let ValState::Known(set) = value {
            if let Some(ValState::Known(incoming)) = src.get(key) {
                let old_size = set.len();
                set.extend(incoming);
                changed |= old_size != set.len();
            } else {
                *value = ValState::Unknown;
                changed = true;
            }
        }
    }
    for key in src.keys() {
        if !dst.contains_key(key) {
            dst.insert(key.clone(), ValState::Unknown);
            changed = true;
        }
    }
    changed
}

/// A setter's local pointer must not become a write to a same-named global.
fn local_variables(s: &TuShard) -> FxHashSet<(u32, &str)> {
    let mut locals = FxHashSet::default();
    let Ok(pos) = s.edges.binary_search_by_key(&cpg_core::EdgeLayer::Ast.as_u32(), |(l, _)| *l)
    else { return locals };
    let mut parent = vec![u32::MAX; s.node_kind.len()];
    for &(u, v) in &s.edges[pos].1 {
        if let Some(slot) = parent.get_mut(v as usize) {
            *slot = u;
        }
    }
    for (idx, &kind) in s.node_kind.iter().enumerate() {
        if kind != NodeKind::VarDecl.as_u8() { continue; }
        let mut ancestor = parent[idx];
        for _ in 0..64 {
            let Some(&k) = s.node_kind.get(ancestor as usize) else { break };
            if k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8() {
                locals.insert((ancestor, s.symbol_str(s.node_sym[idx].0)));
                break;
            }
            ancestor = parent[ancestor as usize];
        }
    }
    locals
}

fn update_env(
    env: &mut FxHashMap<String, ValState>,
    key: &str,
    val: ValState,
    strong: bool,
) {
    if strong {
        env.insert(key.to_string(), val);
    } else {
        match env.get(key) {
            Some(existing) => {
                let merged = join_state(existing, &val);
                env.insert(key.to_string(), merged);
            }
            None => {
                env.insert(key.to_string(), val);
            }
        }
    }
}

/// A local initialized from a function and referenced exactly once can be
/// forwarded into a setter summary. Reject other uses (including address
/// escapes), complex initializers and ambiguous names within the TU.
fn single_use_initializers(s: &TuShard) -> FxHashMap<(u32, u32), u32> {
    let mut candidates = FxHashMap::default();
    for pc in &s.ptr_constraints {
        let i = pc.node_id as usize;
        if pc.kind != 1 || pc.enclosing_fn == u32::MAX
            || s.node_kind.get(i) != Some(&NodeKind::VarDecl.as_u8())
            || s.node_flags[i] & (NodeFlags::IS_GLOBAL | NodeFlags::IS_STATIC) != 0
            || s.node_sym[i].0 != pc.lhs_sym
        {
            continue;
        }
        candidates.entry(pc.lhs_sym).and_modify(|entry| *entry = None)
            .or_insert(Some((pc.node_id, pc.rhs_sym)));
    }
    let mut result = FxHashMap::default();
    if candidates.is_empty() {
        return result;
    }
    let Ok(ast) = s.edges.binary_search_by_key(&cpg_core::EdgeLayer::Ast.as_u32(), |(l, _)| *l)
    else { return result };
    let mut init = FxHashSet::default();
    let mut uses = FxHashMap::default();
    for &(parent, child) in &s.edges[ast].1 {
        let child_id = s.node_sym[child as usize].0;
        let identifier = s.node_kind[child as usize] == NodeKind::Identifier.as_u8();
        if identifier && s.node_kind[parent as usize] == NodeKind::VarDecl.as_u8() {
            if let Some(Some((decl, rhs))) = candidates.get(&s.node_sym[parent as usize].0) {
                if parent == *decl && child_id == *rhs {
                    init.insert(parent);
                }
            }
        }
        if identifier && candidates.contains_key(&child_id) {
            uses.entry(child_id).and_modify(|entry| *entry = None).or_insert(Some(parent));
        }
    }
    for (sym, candidate) in candidates {
        if let (Some((decl, rhs)), Some(Some(parent))) = (candidate, uses.get(&sym)) {
            if init.contains(&decl) {
                result.insert((*parent, sym), rhs);
            }
        }
    }
    result
}

/// Compute flow-sensitive indirect-call target sets keyed by `(tu_idx, local_call_node)`.
/// Only call sites whose callee expression has a definite tracked flow-sensitive state
/// (including explicit NULL reset) are inserted into the returned map.
pub fn compute_flow_sensitive_fp_targets<F>(
    shards: &[TuShard],
    node_bases: &[u32],
    fn_param_names: &FxHashMap<u32, Vec<String>>,
    fn_id_to_name: &FxHashMap<u32, String>,
    andersen: &AndersenResult,
    resolve_fn: F,
) -> FxHashMap<(usize, u32), FxHashSet<u32>>
where
    F: Fn(usize, &str, Option<usize>) -> Option<u32> + Sync,
{
    // 1. Collect static/global function-pointer initializers (`global_init_fp`)
    //    and track which variables are local to a function vs global.
    let mut global_init_fp: FxHashMap<String, FxHashSet<u32>> = FxHashMap::default();
    let mut static_init: FxHashMap<usize, FxHashMap<String, FxHashSet<u32>>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        for &b in &s.init_bindings {
            if b.row_idx != -1 || b.is_func_ptr != 1 {
                continue;
            }
            let tname = s.symbol_str(b.table_sym);
            let fname = s.symbol_str(b.field_sym);
            let vname = s.symbol_str(b.val_sym);
            if tname.is_empty() || vname.is_empty() || tname.contains("::") {
                continue;
            }
            if let Some(fgid) = resolve_fn(t, vname, None) {
                let key = if fname.is_empty() {
                    norm_fp_key(tname)
                } else {
                    format!("{}.{}", norm_fp_key(tname), fname.trim())
                };
                let idx = b.node_id as usize;
                let vars = if s.node_kind.get(idx) == Some(&NodeKind::VarDecl.as_u8()) {
                    let flags = s.node_flags[idx];
                    if flags & NodeFlags::IS_GLOBAL == 0 {
                        continue;
                    }
                    if flags & NodeFlags::IS_STATIC != 0 {
                        static_init.entry(t).or_default()
                    } else {
                        &mut global_init_fp
                    }
                } else {
                    &mut global_init_fp
                };
                vars.entry(key).or_default().insert(fgid);
            }
        }
    }

    // 2. Summarize setter/registration/reset helper functions (`fn_fp_effects`)
    let mut fn_fp_effects: FxHashMap<u32, Vec<FpEffect>> = FxHashMap::default();
    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];
        let locals = local_variables(s);
        let initializers = single_use_initializers(s);
        // Identify which functions have conditional branches via ssa_edges
        let mut fn_has_branch: FxHashSet<u32> = FxHashSet::default();
        for e in &s.ssa_edges {
            if e.edge_kind != 0 {
                fn_has_branch.insert(e.enclosing_fn);
            }
        }
        // Group ptr_constraints by enclosing_fn
        let mut pcs_by_fn: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
        for (idx, pc) in s.ptr_constraints.iter().enumerate() {
            if pc.enclosing_fn != u32::MAX {
                pcs_by_fn.entry(pc.enclosing_fn).or_default().push(idx);
            }
        }
        for (local_fn, pc_indices) in pcs_by_fn {
            let fn_gid = base + local_fn;
            let params = fn_param_names.get(&fn_gid).cloned().unwrap_or_default();
            let strong = !fn_has_branch.contains(&local_fn);
            let mut effects = Vec::new();
            for pc_idx in pc_indices {
                let pc = &s.ptr_constraints[pc_idx];
                let lhs_raw = s.symbol_str(pc.lhs_sym);
                let rhs_raw = s.symbol_str(pc.rhs_sym);
                let fld_raw = s.symbol_str(pc.field_sym);
                if lhs_raw.is_empty() || rhs_raw.is_empty() {
                    continue;
                }
                let forwarded = if strong && pc.kind == 1 && locals.contains(&(local_fn, rhs_raw)) {
                    initializers.get(&(pc.node_id, pc.rhs_sym))
                        .and_then(|&sym| resolve_fn(t, s.symbol_str(sym), None))
                } else {
                    None
                };
                let rhs_spec = if let Some(target) = forwarded {
                    Some(RhsSpec::ConstFn(target))
                } else if is_null_token(rhs_raw) {
                    Some(RhsSpec::Null)
                } else if let Some(pidx) = params.iter().position(|p| p == rhs_raw) {
                    Some(RhsSpec::Param(pidx))
                } else if let Some(fgid) = resolve_fn(t, rhs_raw, None) {
                    Some(RhsSpec::ConstFn(fgid))
                } else {
                    None
                };
                let Some(rhs_spec) = rhs_spec else { continue };

                if pc.kind == 6 && !fld_raw.is_empty() {
                    // FieldStore: `lhs.field = rhs`
                    let base_norm = norm_fp_key(lhs_raw);
                    if let Some(obj_pidx) = params.iter().position(|p| p == &base_norm) {
                        effects.push(FpEffect {
                            target: TargetSpec::ParamField {
                                obj_param: obj_pidx,
                                field: fld_raw.trim().to_string(),
                            },
                            rhs: rhs_spec,
                            strong,
                        });
                    } else if !base_norm.contains("::") && !locals.contains(&(local_fn, base_norm.as_str())) {
                        effects.push(FpEffect {
                            target: TargetSpec::Global(format!("{}.{}", base_norm, fld_raw.trim())),
                            rhs: rhs_spec,
                            strong,
                        });
                    }
                } else if pc.kind == 0 || pc.kind == 1 {
                    let lhs_norm = norm_fp_key(lhs_raw);
                    if lhs_norm.contains("::") {
                        // Type-qualified key like `Struct::field` is already handled by kind=6 if field store
                        continue;
                    }
                    if let Some((base_part, field_part)) = lhs_norm.split_once('.') {
                        if let Some(obj_pidx) = params.iter().position(|p| p == base_part) {
                            effects.push(FpEffect {
                                target: TargetSpec::ParamField {
                                    obj_param: obj_pidx,
                                    field: field_part.to_string(),
                                },
                                rhs: rhs_spec,
                                strong,
                            });
                            continue;
                        }
                    }
                    let root = lhs_norm.split('.').next().unwrap_or_default();
                    if locals.contains(&(local_fn, root)) {
                        continue;
                    }
                    // Ignore assignments to local parameters themselves
                    if !params.iter().any(|p| p == &lhs_norm) {
                        effects.push(FpEffect {
                            target: TargetSpec::Global(lhs_norm),
                            rhs: rhs_spec,
                            strong,
                        });
                    }
                }
            }
            if !effects.is_empty() {
                fn_fp_effects.insert(fn_gid, effects);
            }
        }
    }

    // 3. Intraprocedural flow-sensitive forward dataflow per function containing indirect calls.
    let mut result: FxHashMap<(usize, u32), FxHashSet<u32>> = FxHashMap::default();

    for (t, s) in shards.iter().enumerate() {
        let base = node_bases[t];

        // Group indirect calls by enclosing_fn
        let mut indirect_fns: FxHashSet<u32> = FxHashSet::default();
        for &cs in &s.call_sites {
            if cs.is_indirect != 0 && cs.enclosing_fn != u32::MAX {
                indirect_fns.insert(cs.enclosing_fn);
            }
        }
        if indirect_fns.is_empty() {
            continue;
        }

        // Pre-index call_args per call_node
        let mut call_args_by_node: FxHashMap<u32, Vec<(usize, String)>> = FxHashMap::default();
        for ca in &s.call_args {
            let asym = s.symbol_str(ca.arg_sym).trim().to_string();
            call_args_by_node
                .entry(ca.call_node)
                .or_default()
                .push((ca.arg_index as usize, asym));
        }

        // Intra-TU call targets for resolving direct calls to setters
        let mut intra_call: FxHashMap<u32, u32> = FxHashMap::default();
        if let Ok(pos) = s
            .edges
            .binary_search_by_key(&cpg_core::EdgeLayer::Call.as_u32(), |(l, _)| *l)
        {
            for &(u, v) in &s.edges[pos].1 {
                intra_call.entry(u).or_insert(base + v);
            }
        }

        for &local_fn in &indirect_fns {
            let fn_gid = base + local_fn;
            let fn_name = fn_id_to_name
                .get(&fn_gid)
                .map(|x| x.as_str())
                .unwrap_or("");
            let is_entry_main = fn_name == "main";

            // Collect CFG blocks and edges for this function
            let mut block_ids: Vec<u32> = Vec::new();
            let mut entry_block: Option<u32> = None;
            for blk in &s.ssa_blocks {
                if blk.enclosing_fn == local_fn {
                    block_ids.push(blk.block_id);
                    if blk.is_entry != 0 {
                        entry_block = Some(blk.block_id);
                    }
                }
            }

            let mut succs: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
            for e in &s.ssa_edges {
                if e.enclosing_fn == local_fn {
                    succs.entry(e.src_block).or_default().push(e.dst_block);
                }
            }

            // Map cpg_node -> (block_id, inst_order)
            let mut node_to_blk: FxHashMap<u32, (u32, usize)> = FxHashMap::default();
            for (ord, inst) in s.ssa_insts.iter().enumerate() {
                if inst.enclosing_fn == local_fn && inst.cpg_node != u32::MAX {
                    node_to_blk.entry(inst.cpg_node).or_insert((inst.block_id, ord));
                }
            }

            // Fallback single-block CFG when SSA blocks are unavailable
            let synthetic_single = block_ids.is_empty();
            let entry_blk = if synthetic_single {
                block_ids.push(0);
                0
            } else {
                entry_block.unwrap_or(block_ids[0])
            };

            // Helper to map a local node to its block + ordering key `(ord, start_byte)`
            let node_block_order = |nid: u32| -> (u32, usize, u32) {
                let start = if (nid as usize) < s.node_span.len() {
                    s.node_span[nid as usize].start_byte
                } else {
                    0
                };
                if synthetic_single {
                    return (0, 0, start);
                }
                if let Some(&(bid, ord)) = node_to_blk.get(&nid) {
                    return (bid, ord, start);
                }
                // Find the SSA instruction in this function with the closest span containing/preceding `start`
                let mut best: Option<(u32, usize, u32)> = None;
                for (ord, inst) in s.ssa_insts.iter().enumerate() {
                    if inst.enclosing_fn != local_fn || inst.cpg_node == u32::MAX {
                        continue;
                    }
                    let idx = inst.cpg_node as usize;
                    if idx >= s.node_span.len() {
                        continue;
                    }
                    let sp = s.node_span[idx];
                    if sp.start_byte <= start {
                        let dist = start - sp.start_byte;
                        if best.map_or(true, |b| dist < b.2) {
                            best = Some((inst.block_id, ord, dist));
                        }
                    }
                }
                if let Some((bid, ord, _)) = best {
                    (bid, ord, start)
                } else {
                    (entry_blk, usize::MAX / 2, start)
                }
            };

            #[derive(Clone)]
            enum Event {
                PtrAssign(usize),
                DirectCall(usize),
                IndirectCall(usize),
            }

            let mut blk_events: FxHashMap<u32, Vec<(usize, u32, u8, Event)>> = FxHashMap::default();
            let mut has_any_write = false;

            for (idx, pc) in s.ptr_constraints.iter().enumerate() {
                if pc.enclosing_fn == local_fn {
                    let (bid, ord, sb) = node_block_order(pc.node_id);
                    blk_events
                        .entry(bid)
                        .or_default()
                        .push((ord, sb, 0, Event::PtrAssign(idx)));
                    has_any_write = true;
                }
            }
            for (idx, cs) in s.call_sites.iter().enumerate() {
                if cs.enclosing_fn != local_fn {
                    continue;
                }
                let (bid, ord, sb) = node_block_order(cs.call_node);
                if cs.is_indirect == 0 {
                    blk_events
                        .entry(bid)
                        .or_default()
                        .push((ord, sb, 1, Event::DirectCall(idx)));
                    // Check if callee has FP effects
                    let callee_gid = intra_call.get(&cs.call_node).copied().or_else(|| {
                        resolve_fn(t, s.symbol_str(cs.callee_sym), None)
                    });
                    if callee_gid.is_some_and(|g| fn_fp_effects.contains_key(&g)) {
                        has_any_write = true;
                    }
                } else {
                    blk_events
                        .entry(bid)
                        .or_default()
                        .push((ord, sb, 2, Event::IndirectCall(idx)));
                }
            }

            if !has_any_write && !is_entry_main {
                continue;
            }

            for evs in blk_events.values_mut() {
                evs.sort_by_key(|&(ord, sb, prio, _)| (sb, ord, prio));
            }

            // Initialize entry environment
            let mut init_env: FxHashMap<String, ValState> = FxHashMap::default();
            if is_entry_main {
                for (k, v) in global_init_fp.iter().chain(static_init.get(&t).into_iter().flatten()) {
                    init_env.insert(k.clone(), ValState::Known(v.clone()));
                }
            }

            // Local pointer alias map (for `Callback *p = &a.cb; *p = f;` or `Obj *p = &a; p->cb = f;`)
            let mut local_ptr_targets: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
            for pc in &s.ptr_constraints {
                if pc.enclosing_fn == local_fn && pc.kind == 0 {
                    let l = norm_fp_key(s.symbol_str(pc.lhs_sym));
                    let r = norm_fp_key(s.symbol_str(pc.rhs_sym));
                    if !l.is_empty() && !r.is_empty() && resolve_fn(t, &r, None).is_none() {
                        local_ptr_targets.entry(l).or_default().insert(r);
                    }
                }
            }

            // Worklist forward dataflow over CFG blocks
            let mut in_state: FxHashMap<u32, FxHashMap<String, ValState>> = FxHashMap::default();
            let mut out_state: FxHashMap<u32, FxHashMap<String, ValState>> = FxHashMap::default();
            in_state.insert(entry_blk, init_env);

            let mut worklist: Vec<u32> = vec![entry_blk];
            let mut visit_count: FxHashMap<u32, usize> = FxHashMap::default();
            let mut call_site_states: FxHashMap<u32, ValState> = FxHashMap::default();

            let mut converged = true;
            while let Some(bid) = worklist.pop() {
                let cnt = visit_count.entry(bid).or_insert(0);
                if *cnt >= 16 {
                    // Do not let a partial fixpoint exclude reachable callees.
                    converged = false;
                    break;
                }
                *cnt += 1;

                let mut env = in_state.get(&bid).cloned().unwrap_or_default();

                if let Some(evs) = blk_events.get(&bid) {
                    for (_, _, _, ev) in evs {
                        match ev {
                            Event::PtrAssign(pc_idx) => {
                                let pc = &s.ptr_constraints[*pc_idx];
                                let lhs_raw = s.symbol_str(pc.lhs_sym);
                                let rhs_raw = s.symbol_str(pc.rhs_sym);
                                let fld_raw = s.symbol_str(pc.field_sym);
                                // An opaque callback write invalidates strong updates.
                                // Leave possible targets to the flow-insensitive fallback.
                                if pc.kind == 7 {
                                    let key = norm_fp_key(lhs_raw);
                                    if fld_raw.is_empty() {
                                        env.insert(key, ValState::Unknown);
                                    } else if let Some(objects) = local_ptr_targets.get(&key) {
                                        for obj in objects {
                                            env.insert(format!("{obj}.{fld_raw}"), ValState::Unknown);
                                        }
                                    } else {
                                        env.insert(format!("{key}.{fld_raw}"), ValState::Unknown);
                                    }
                                    continue;
                                }
                                if lhs_raw.is_empty() || rhs_raw.is_empty() {
                                    continue;
                                }
                                let rhs_val = if is_null_token(rhs_raw) {
                                    Some(ValState::Known(FxHashSet::default()))
                                } else if let Some(fgid) = resolve_fn(t, rhs_raw, None) {
                                    let mut set = FxHashSet::default();
                                    set.insert(fgid);
                                    Some(ValState::Known(set))
                                } else {
                                    let rn = norm_fp_key(rhs_raw);
                                    env.get(&rn).cloned()
                                };

                                match pc.kind {
                                    6 if !fld_raw.is_empty() => {
                                        let base_k = norm_fp_key(lhs_raw);
                                        let fld = fld_raw.trim();
                                        let Some(rval) = rhs_val else { continue };
                                        if let Some(targets) = local_ptr_targets.get(&base_k) {
                                            let strong = targets.len() == 1;
                                            for tobj in targets {
                                                let fk = format!("{}.{}", tobj, fld);
                                                update_env(&mut env, &fk, rval.clone(), strong);
                                            }
                                        } else {
                                            let fk = format!("{}.{}", base_k, fld);
                                            update_env(&mut env, &fk, rval, true);
                                        }
                                    }
                                    3 => {
                                        // Indirect store `*lhs = rhs`
                                        let ptr_k = norm_fp_key(lhs_raw);
                                        let Some(rval) = rhs_val else { continue };
                                        let mut targets: Vec<String> = local_ptr_targets
                                            .get(&ptr_k)
                                            .map(|s| s.iter().cloned().collect())
                                            .unwrap_or_default();
                                        if targets.is_empty() {
                                            if let Some(apts) = andersen.pts.get(&ptr_k) {
                                                targets = apts.iter().map(|x| norm_fp_key(x)).collect();
                                            }
                                        }
                                        let strong = targets.len() == 1;
                                        for tk in targets {
                                            update_env(&mut env, &tk, rval.clone(), strong);
                                        }
                                    }
                                    0 | 1 => {
                                        let lk = norm_fp_key(lhs_raw);
                                        if lk.contains("::") {
                                            continue;
                                        }
                                        if let Some(rval) = rhs_val {
                                            update_env(&mut env, &lk, rval, true);
                                        } else if env.contains_key(&lk) {
                                            // Overwritten with an unknown non-function-constant expression
                                            if !local_ptr_targets.contains_key(&lk) {
                                                env.insert(lk, ValState::Unknown);
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            Event::DirectCall(cs_idx) => {
                                let cs = &s.call_sites[*cs_idx];
                                let callee_gid = intra_call.get(&cs.call_node).copied().or_else(|| {
                                    resolve_fn(t, s.symbol_str(cs.callee_sym), None)
                                });
                                let Some(cgid) = callee_gid else { continue };
                                let Some(effects) = fn_fp_effects.get(&cgid) else { continue };
                                let args = call_args_by_node.get(&cs.call_node);
                                for eff in effects {
                                    let rval = match &eff.rhs {
                                        RhsSpec::Null => Some(ValState::Known(FxHashSet::default())),
                                        RhsSpec::ConstFn(fgid) => {
                                            let mut set = FxHashSet::default();
                                            set.insert(*fgid);
                                            Some(ValState::Known(set))
                                        }
                                        RhsSpec::Param(pidx) => {
                                            args.and_then(|al| {
                                                al.iter().find(|(i, _)| i == pidx).map(|(_, a)| a.as_str())
                                            })
                                            .and_then(|arg_s| {
                                                if is_null_token(arg_s) {
                                                    Some(ValState::Known(FxHashSet::default()))
                                                } else if let Some(fgid) = resolve_fn(t, arg_s, None) {
                                                    let mut set = FxHashSet::default();
                                                    set.insert(fgid);
                                                    Some(ValState::Known(set))
                                                } else {
                                                    let an = norm_fp_key(arg_s);
                                                    env.get(&an).cloned()
                                                }
                                            })
                                        }
                                    };
                                    let Some(rval) = rval else { continue };
                                    match &eff.target {
                                        TargetSpec::Global(gkey) => {
                                            update_env(&mut env, gkey, rval, eff.strong);
                                        }
                                        TargetSpec::ParamField { obj_param, field } => {
                                            if let Some(obj_arg) = args.and_then(|al| {
                                                al.iter()
                                                    .find(|(i, _)| i == obj_param)
                                                    .map(|(_, a)| a.as_str())
                                            }) {
                                                let base_k = norm_fp_key(obj_arg);
                                                if !base_k.is_empty() {
                                                    if let Some(targets) = local_ptr_targets.get(&base_k) {
                                                        let strong = eff.strong && targets.len() == 1;
                                                        for tobj in targets {
                                                            let fk = format!("{}.{}", tobj, field);
                                                            update_env(&mut env, &fk, rval.clone(), strong);
                                                        }
                                                    } else {
                                                        let fk = format!("{}.{}", base_k, field);
                                                        update_env(&mut env, &fk, rval, eff.strong);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            Event::IndirectCall(cs_idx) => {
                                let cs = &s.call_sites[*cs_idx];
                                let callee_raw = s.symbol_str(cs.callee_sym);
                                let key = norm_fp_key(callee_raw);
                                // Also check AST child MemberExpr if callee_raw was normalized to `Struct::field`
                                let state_opt = env.get(&key).cloned().or_else(|| {
                                    if key.contains("::") {
                                        // Try matching `obj.field` from AST child of call_node
                                        if let Ok(pos) = s.edges.binary_search_by_key(
                                            &cpg_core::EdgeLayer::Ast.as_u32(),
                                            |(l, _)| *l,
                                        ) {
                                            for &(u, v) in &s.edges[pos].1 {
                                                if u == cs.call_node {
                                                    let vi = v as usize;
                                                    if vi < s.node_kind.len()
                                                        && (s.node_kind[vi] == NodeKind::MemberExpr.as_u8()
                                                            || s.node_kind[vi] == NodeKind::Identifier.as_u8())
                                                    {
                                                        let mk = norm_fp_key(s.symbol_str(s.node_sym[vi].0));
                                                        if let Some(st) = env.get(&mk) {
                                                            return Some(st.clone());
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        None
                                    } else {
                                        None
                                    }
                                });
                                if let Some(st) = state_opt {
                                    call_site_states
                                        .entry(cs.call_node)
                                        .and_modify(|prev| *prev = join_state(prev, &st))
                                        .or_insert(st);
                                }
                            }
                        }
                    }
                }

                let changed_out = out_state.get(&bid) != Some(&env);
                if changed_out {
                    out_state.insert(bid, env.clone());
                    if let Some(sb_list) = succs.get(&bid) {
                        for &sb in sb_list {
                            if let Some(entry) = in_state.get_mut(&sb) {
                                if join_env(entry, &env) {
                                    worklist.push(sb);
                                }
                            } else {
                                in_state.insert(sb, env.clone());
                                worklist.push(sb);
                            }
                        }
                    }
                }
            }

            if !converged { continue; }
            for (call_node, st) in call_site_states {
                if let ValState::Known(set) = st {
                    result.insert((t, call_node), set);
                }
            }
        }
    }

    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_callback_on_one_path_is_unknown_in_both_orders() {
        let mut known = Environment::default();
        known.insert("fn".into(), ValState::Known([1].into_iter().collect()));
        let mut left = known.clone();
        let mut right = Environment::default();
        assert!(join_env(&mut left, &Environment::default()));
        assert!(join_env(&mut right, &known));
        assert_eq!(left, right);
        assert_eq!(left["fn"], ValState::Unknown);
        assert!(!join_env(&mut right, &known));
    }
}
