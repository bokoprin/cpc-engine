//! High-Speed Field-Sensitive Andersen Points-To Solver with:
//! - Chunked SparseBitSet (`Vec<(u32, u64)>` word-level bitwise OR, O(1) bit count)
//! - Tarjan SCC Cycle Elimination on the Copy constraint graph
//! - Delta-Propagation Worklist (zero per-pop cloning, O(1) copy-edge dedup)
//! - Scope-qualified variable keys (`SymbolUsrMeta`) & true field-depth k-limiting

use cpg_builder::TuShard;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

#[derive(Debug, Clone, Default)]
pub struct AndersenResult {
    /// Variable / canonical `StructType::field` / scoped symbol -> set of abstract memory targets.
    pub pts: FxHashMap<String, FxHashSet<String>>,
    pub total_constraints: usize,
    pub heap_alloc_sites: usize,
    pub resolved_alias_vars: usize,
    pub scc_collapsed: usize,
    pub iterations: usize,
    pub truncated: bool,
    /// Only rejected additions and unfinished work count as truncation.
    pub coverage: PointsCoverage,
}

#[derive(Debug, Clone, Default, serde::Serialize)]
pub struct PointsCoverage {
    pub iteration_limit_hit: bool,
    pub rejected_updates: usize,
    pub redundant_at_capacity: usize,
    pub field_capacity_hits: usize,
}

impl PointsCoverage {
    fn truncated(&self) -> bool {
        self.iteration_limit_hit || self.rejected_updates > 0 || self.field_capacity_hits > 0
    }

    fn at_capacity(&mut self, redundant: bool) {
        if redundant {
            self.redundant_at_capacity += 1;
        } else {
            self.rejected_updates += 1;
        }
    }
}

impl AndersenResult {
    /// Returns true if two pointer expressions may alias (share at least one abstract target).
    pub fn may_alias(&self, a: &str, b: &str) -> bool {
        let Some(pa) = self.pts.get(a) else {
            return false;
        };
        if pa.is_empty() {
            return false;
        }
        if a == b {
            return true;
        }
        let Some(pb) = self.pts.get(b) else {
            return false;
        };
        if pa.len() <= pb.len() {
            pa.iter().any(|t| pb.contains(t))
        } else {
            pb.iter().any(|t| pa.contains(t))
        }
    }

    pub fn points_to(&self, var: &str) -> Option<&FxHashSet<String>> {
        self.pts.get(var)
    }

    /// Returns all known aliases of `var` (excluding `var` itself) sharing a points-to target.
    pub fn aliases_of(&self, var: &str) -> Vec<&str> {
        let Some(pa) = self.pts.get(var) else {
            return Vec::new();
        };
        if pa.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (k, pb) in &self.pts {
            if k != var && pa.iter().any(|t| pb.contains(t)) {
                out.push(k.as_str());
            }
        }
        out
    }
}

/// Chunked 64-bit word SparseBitSet for cache-friendly O(1) word-OR set union and O(1) cardinality.
#[derive(Clone, Default)]
struct SparseBitSet {
    blocks: Vec<(u32, u64)>,
    bit_count: usize,
}

impl SparseBitSet {
    #[inline]
    fn insert(&mut self, bit: u32) -> bool {
        let blk = bit >> 6;
        let mask = 1u64 << (bit & 63);
        match self.blocks.binary_search_by_key(&blk, |&(b, _)| b) {
            Ok(i) => {
                let prev = self.blocks[i].1;
                if (prev & mask) != 0 {
                    false
                } else {
                    self.blocks[i].1 = prev | mask;
                    self.bit_count += 1;
                    true
                }
            }
            Err(pos) => {
                self.blocks.insert(pos, (blk, mask));
                self.bit_count += 1;
                true
            }
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.bit_count == 0
    }

    #[inline]
    fn len_bits(&self) -> usize {
        self.bit_count
    }

    fn covers_word(&self, block: u32, mask: u64) -> bool {
        self.blocks
            .binary_search_by_key(&block, |&(b, _)| b)
            .is_ok_and(|i| mask & !self.blocks[i].1 == 0)
    }

    /// Unions `src` into `self` and appends newly added bit indices into `delta_out`.
    /// The threshold applies between atomic deltas, not inside one delta.
    /// At capacity an already covered source is still a successful no-op.
    fn union_with_delta(
        &mut self,
        src: &SparseBitSet,
        max_bits: usize,
        delta_out: &mut Vec<u32>,
        coverage: &mut PointsCoverage,
    ) {
        if src.blocks.is_empty() {
            return;
        }
        if self.len_bits() >= max_bits {
            let redundant = src.len_bits() <= self.len_bits()
                && src.blocks.iter().all(|&(b, m)| self.covers_word(b, m));
            coverage.at_capacity(redundant);
            return;
        }
        let mut i = 0usize;
        let mut j = 0usize;
        let mut merged = Vec::with_capacity(self.blocks.len() + src.blocks.len());
        let mut new_count = self.bit_count;
        while i < self.blocks.len() && j < src.blocks.len() {
            let (ba, ma) = self.blocks[i];
            let (bb, mb) = src.blocks[j];
            if ba < bb {
                merged.push((ba, ma));
                i += 1;
            } else if bb < ba {
                merged.push((bb, mb));
                new_count += mb.count_ones() as usize;
                push_set_bits(bb, mb, delta_out);
                j += 1;
            } else {
                let diff = mb & !ma;
                if diff != 0 {
                    new_count += diff.count_ones() as usize;
                    push_set_bits(ba, diff, delta_out);
                }
                merged.push((ba, ma | mb));
                i += 1;
                j += 1;
            }
        }
        while i < self.blocks.len() {
            merged.push(self.blocks[i]);
            i += 1;
        }
        while j < src.blocks.len() {
            let (bb, mb) = src.blocks[j];
            merged.push((bb, mb));
            new_count += mb.count_ones() as usize;
            push_set_bits(bb, mb, delta_out);
            j += 1;
        }
        self.blocks = merged;
        self.bit_count = new_count;
    }

    fn iter_bits(&self) -> impl Iterator<Item = u32> + '_ {
        self.blocks.iter().flat_map(|&(blk, mut mask)| {
            std::iter::from_fn(move || {
                if mask == 0 {
                    None
                } else {
                    let tz = mask.trailing_zeros();
                    mask &= mask - 1;
                    Some((blk << 6) | tz)
                }
            })
        })
    }
}

#[inline]
fn push_set_bits(blk: u32, mut mask: u64, out: &mut Vec<u32>) {
    while mask != 0 {
        let tz = mask.trailing_zeros();
        mask &= mask - 1;
        out.push((blk << 6) | tz);
    }
}

/// Unions `pts[src]` into `pts[dst]` without cloning `pts[src]`.
#[inline]
fn union_pts_pair(
    pts: &mut [SparseBitSet],
    src: usize,
    dst: usize,
    max_bits: usize,
    delta_out: &mut Vec<u32>,
    coverage: &mut PointsCoverage,
) {
    if src == dst {
        return;
    }
    if src < dst {
        let (left, right) = pts.split_at_mut(dst);
        right[0].union_with_delta(&left[src], max_bits, delta_out, coverage)
    } else {
        let (left, right) = pts.split_at_mut(src);
        left[dst].union_with_delta(&right[0], max_bits, delta_out, coverage)
    }
}

pub fn solve_andersen_points_to(shards: &[TuShard]) -> AndersenResult {
    solve_with_limits(shards, 250_000, 65_536)
}

fn solve_with_limits(shards: &[TuShard], max_iterations: usize, field_capacity: usize) -> AndersenResult {
    let mut str_to_id: FxHashMap<String, u32> = FxHashMap::default();
    let mut id_to_str: Vec<String> = Vec::new();
    let mut intern = |s: &str| -> u32 {
        if let Some(&id) = str_to_id.get(s) {
            id
        } else {
            let id = id_to_str.len() as u32;
            str_to_id.insert(s.to_string(), id);
            id_to_str.push(s.to_string());
            id
        }
    };

    let mut addr_of: Vec<(u32, u32)> = Vec::new();
    let mut copy_edges_raw: Vec<(u32, u32)> = Vec::new();
    let mut loads_raw: Vec<(u32, u32)> = Vec::new();
    let mut stores_raw: Vec<(u32, u32)> = Vec::new();
    let mut fields_raw: Vec<(u32, u32, u32)> = Vec::new(); // (lhs, rhs, field_id)
    let mut field_stores_raw: Vec<(u32, u32, u32)> = Vec::new(); // (lhs_base, rhs_val, field_id)
    let mut total_constraints = 0usize;
    let mut heap_alloc_sites = 0usize;
    let mut alloc_fn_fields: FxHashSet<String> = FxHashSet::default();
    let mut alloc_wrappers: FxHashSet<String> = FxHashSet::default();
    for s in shards {
        for ib in &s.init_bindings {
            let target = s.symbol_str(ib.val_sym);
            let field = s.symbol_str(ib.field_sym);
            if !field.is_empty()
                && matches!(target, "malloc" | "calloc" | "realloc" | "strdup" | "strndup" | "aligned_alloc")
            {
                alloc_fn_fields.insert(field.to_string());
            }
        }
    }
    for s in shards {
        let mut fn_names: FxHashMap<u32, &str> = FxHashMap::default();
        for (nid, &k) in s.node_kind.iter().enumerate() {
            if k == cpg_core::NodeKind::FunctionDecl.as_u8() || k == cpg_core::NodeKind::MethodDecl.as_u8() {
                let nm = s.symbol_str(s.node_sym[nid].0);
                if !nm.is_empty() {
                    fn_names.insert(nid as u32, nm);
                }
            }
        }
        for cs in &s.call_sites {
            let Some(&caller) = fn_names.get(&cs.enclosing_fn) else { continue };
            let callee = s.symbol_str(cs.callee_sym);
            let tail = callee.rsplit(['.', '>', ':']).next().unwrap_or(callee);
            if alloc_fn_fields.contains(tail)
                || matches!(callee, "malloc" | "calloc" | "realloc" | "strdup" | "strndup")
            {
                let cl = caller.to_ascii_lowercase();
                if cl.contains("alloc") || cl.contains("strdup") || cl.contains("new") || cl.contains("create") {
                    alloc_wrappers.insert(caller.to_string());
                }
            }
        }
    }
    for s in shards {
        for cs in &s.call_sites {
            let callee = s.symbol_str(cs.callee_sym);
            if alloc_wrappers.contains(callee) {
                heap_alloc_sites += 1;
            }
        }
    }

    for s in shards {
        // Map (enclosing_fn, raw_sym) -> scoped_sym from SymbolUsrMeta
        let mut scoped_by_fn_var: FxHashMap<(u32, &str), &str> = FxHashMap::default();
        let mut ast_parent_local = vec![u32::MAX; s.num_nodes()];
        if let Ok(pos) = s
            .edges
            .binary_search_by_key(&cpg_core::EdgeLayer::Ast.as_u32(), |(l, _)| *l)
        {
            for &(u, v) in &s.edges[pos].1 {
                if (v as usize) < ast_parent_local.len() {
                    ast_parent_local[v as usize] = u;
                }
            }
        }
        let find_enclosing_fn = |mut u: u32| -> u32 {
            let mut steps = 0;
            while (u as usize) < s.num_nodes() && steps < 32 {
                let k = s.node_kind[u as usize];
                if k == cpg_core::NodeKind::FunctionDecl.as_u8()
                    || k == cpg_core::NodeKind::MethodDecl.as_u8()
                {
                    return u;
                }
                let p = ast_parent_local[u as usize];
                if p == u32::MAX {
                    break;
                }
                u = p;
                steps += 1;
            }
            u32::MAX
        };
        for um in &s.symbol_usrs {
            let nid = um.node_id as usize;
            if nid < s.num_nodes() {
                let raw = s.symbol_str(s.node_sym[nid].0);
                let scoped = s.symbol_str(um.scoped_sym);
                if !raw.is_empty() && !scoped.is_empty() {
                    let efn = find_enclosing_fn(um.node_id);
                    if efn != u32::MAX {
                        scoped_by_fn_var.insert((efn, raw), scoped);
                    }
                }
            }
        }

        for &b in &s.init_bindings {
            if b.is_func_ptr == 1 {
                let tbl = s.symbol_str(b.table_sym);
                let fld = s.symbol_str(b.field_sym);
                let val = s.symbol_str(b.val_sym);
                if !val.is_empty() {
                    let vid = intern(val);
                    if !tbl.is_empty() {
                        addr_of.push((intern(tbl), vid));
                    }
                    if !fld.is_empty() {
                        addr_of.push((intern(fld), vid));
                    }
                }
            }
        }

        for &pc in &s.ptr_constraints {
            total_constraints += 1;
            let lhs_raw = s.symbol_str(pc.lhs_sym);
            let rhs_raw = s.symbol_str(pc.rhs_sym);
            if lhs_raw.is_empty() || rhs_raw.is_empty() {
                continue;
            }
            let lhs = scoped_by_fn_var
                .get(&(pc.enclosing_fn, lhs_raw))
                .copied()
                .unwrap_or(lhs_raw);
            let rhs = scoped_by_fn_var
                .get(&(pc.enclosing_fn, rhs_raw))
                .copied()
                .unwrap_or(rhs_raw);
            let lid = intern(lhs);
            let rid = intern(rhs);
            match pc.kind {
                0 => addr_of.push((lid, rid)),
                4 => {
                    heap_alloc_sites += 1;
                    addr_of.push((lid, rid));
                }
                1 => copy_edges_raw.push((rid, lid)), // rhs -> lhs
                2 => loads_raw.push((lid, rid)),      // lhs = *rhs
                3 => stores_raw.push((lid, rid)),     // *lhs = rhs
                5 => {
                    let fld = s.symbol_str(pc.field_sym);
                    if !fld.is_empty() {
                        let fid = intern(fld);
                        fields_raw.push((lid, rid, fid));
                    } else {
                        copy_edges_raw.push((rid, lid));
                    }
                }
                6 => {
                    // FieldStore: `lhs.field = rhs`
                    let fld = s.symbol_str(pc.field_sym);
                    if !fld.is_empty() {
                        let fid = intern(fld);
                        field_stores_raw.push((lid, rid, fid));
                    } else {
                        stores_raw.push((lid, rid));
                    }
                }
                _ => {}
            }
        }
    }

    let num_vars = id_to_str.len();
    if num_vars == 0 {
        return AndersenResult::default();
    }

    // Tarjan SCC Cycle Elimination on initial Copy graph
    let mut init_copy_adj: Vec<Vec<u32>> = vec![Vec::new(); num_vars];
    for &(src, dst) in &copy_edges_raw {
        init_copy_adj[src as usize].push(dst);
    }
    let (mut rep_of, scc_collapsed) = compute_scc_reps(num_vars, &init_copy_adj);

    let mut pts: Vec<SparseBitSet> = vec![SparseBitSet::default(); num_vars];
    let mut delta_pts: Vec<SparseBitSet> = vec![SparseBitSet::default(); num_vars];
    let mut copy_adj: Vec<Vec<u32>> = vec![Vec::new(); num_vars];
    let mut copy_adj_set: Vec<FxHashSet<u32>> = vec![FxHashSet::default(); num_vars];
    let mut loads_by_rhs: Vec<Vec<u32>> = vec![Vec::new(); num_vars];
    let mut stores_by_lhs: Vec<Vec<u32>> = vec![Vec::new(); num_vars];
    let mut fields_by_rhs: Vec<Vec<(u32, u32)>> = vec![Vec::new(); num_vars];
    let mut field_stores_by_lhs: Vec<Vec<(u32, u32)>> = vec![Vec::new(); num_vars];
    // Track actual field-derivation depth (independent of scope `::` qualifiers).
    let mut field_depth: Vec<u8> = vec![0u8; num_vars];
    let mut last_field_id: Vec<Option<u32>> = vec![None; num_vars];

    for (src, dst) in copy_edges_raw {
        let rs = rep_of[src as usize];
        let rd = rep_of[dst as usize];
        if rs != rd && copy_adj_set[rs as usize].insert(rd) {
            copy_adj[rs as usize].push(rd);
        }
    }
    for (lhs, rhs) in loads_raw {
        loads_by_rhs[rep_of[rhs as usize] as usize].push(rep_of[lhs as usize]);
    }
    for (lhs, rhs) in stores_raw {
        stores_by_lhs[rep_of[lhs as usize] as usize].push(rep_of[rhs as usize]);
    }
    for (lhs, rhs, fid) in fields_raw {
        fields_by_rhs[rep_of[rhs as usize] as usize].push((rep_of[lhs as usize], fid));
    }
    for (lhs_base, rhs_val, fid) in field_stores_raw {
        field_stores_by_lhs[rep_of[lhs_base as usize] as usize].push((rep_of[rhs_val as usize], fid));
    }

    let mut worklist: VecDeque<u32> = VecDeque::new();
    let mut in_wl = vec![false; num_vars];

    for (lhs, tgt) in addr_of {
        let rl = rep_of[lhs as usize];
        let rt = rep_of[tgt as usize];
        if pts[rl as usize].insert(rt) {
            delta_pts[rl as usize].insert(rt);
            if !in_wl[rl as usize] {
                in_wl[rl as usize] = true;
                worklist.push_back(rl);
            }
        }
    }

    let mut iterations = 0usize;
    let mut coverage = PointsCoverage::default();
    const MAX_PTS_PER_VAR: usize = 256;
    const MAX_FIELD_DEPTH: u8 = 2;
    let mut new_bits_buf: Vec<u32> = Vec::with_capacity(64);
    let mut field_cache: FxHashMap<(u32, u32), u32> = FxHashMap::default();
    let max_total_vars = num_vars.saturating_add(field_capacity);

    while let Some(v) = worklist.pop_front() {
        in_wl[v as usize] = false;
        if iterations == max_iterations {
            coverage.iteration_limit_hit = true;
            break;
        }
        iterations += 1;

        let delta = std::mem::take(&mut delta_pts[v as usize]);
        if delta.is_empty() {
            continue;
        }

        // Load: `lhs = *v` => add copy edge `o -> lhs` for each newly added `o` in delta
        let n_loads = loads_by_rhs[v as usize].len();
        if n_loads > 0 {
            for o in delta.iter_bits() {
                let ro = rep_of[o as usize];
                for li in 0..n_loads {
                    let lhs = loads_by_rhs[v as usize][li];
                    if ro != lhs && copy_adj_set[ro as usize].insert(lhs) {
                        copy_adj[ro as usize].push(lhs);
                        if !pts[ro as usize].is_empty() {
                            union_pts_pair(
                                &mut pts,
                                ro as usize,
                                lhs as usize,
                                MAX_PTS_PER_VAR,
                                &mut new_bits_buf,
                                &mut coverage,
                            );
                            if !new_bits_buf.is_empty() {
                                for &b in &new_bits_buf {
                                    delta_pts[lhs as usize].insert(b);
                                }
                                new_bits_buf.clear();
                                if !in_wl[lhs as usize] {
                                    in_wl[lhs as usize] = true;
                                    worklist.push_back(lhs);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Store: `*v = rhs` => add copy edge `rhs -> o`
        let n_stores = stores_by_lhs[v as usize].len();
        if n_stores > 0 {
            for o in delta.iter_bits() {
                let ro = rep_of[o as usize];
                for si in 0..n_stores {
                    let rhs = stores_by_lhs[v as usize][si];
                    if rhs != ro && copy_adj_set[rhs as usize].insert(ro) {
                        copy_adj[rhs as usize].push(ro);
                        if !pts[rhs as usize].is_empty() {
                            union_pts_pair(
                                &mut pts,
                                rhs as usize,
                                ro as usize,
                                MAX_PTS_PER_VAR,
                                &mut new_bits_buf,
                                &mut coverage,
                            );
                            if !new_bits_buf.is_empty() {
                                for &b in &new_bits_buf {
                                    delta_pts[ro as usize].insert(b);
                                }
                                new_bits_buf.clear();
                                if !in_wl[ro as usize] {
                                    in_wl[ro as usize] = true;
                                    worklist.push_back(ro);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Field: `lhs = v.field` => propagate field-sensitive object `(o::field)` with true field-depth k-limiting
        let n_fields = fields_by_rhs[v as usize].len();
        if n_fields > 0 {
            for o in delta.iter_bits() {
                for fi in 0..n_fields {
                    let (lhs, fid) = fields_by_rhs[v as usize][fi];
                    let depth = field_depth[o as usize];
                    let k_limited = depth >= MAX_FIELD_DEPTH
                        || last_field_id[o as usize] == Some(fid);
                    let fld_obj = if k_limited {
                        o
                    } else if let Some(&existing) = field_cache.get(&(o, fid)) {
                        existing
                    } else if id_to_str.len() >= max_total_vars {
                        coverage.field_capacity_hits += 1;
                        o
                    } else {
                        let key = format!("{}::{}", id_to_str[o as usize], id_to_str[fid as usize]);
                        let id = id_to_str.len() as u32;
                        id_to_str.push(key);
                        field_cache.insert((o, fid), id);
                        pts.push(SparseBitSet::default());
                        delta_pts.push(SparseBitSet::default());
                        copy_adj.push(Vec::new());
                        copy_adj_set.push(FxHashSet::default());
                        loads_by_rhs.push(Vec::new());
                        stores_by_lhs.push(Vec::new());
                        fields_by_rhs.push(Vec::new());
                        field_stores_by_lhs.push(Vec::new());
                        in_wl.push(false);
                        rep_of.push(id);
                        field_depth.push(depth + 1);
                        last_field_id.push(Some(fid));
                        id
                    };
                    if pts[lhs as usize].len_bits() >= MAX_PTS_PER_VAR {
                        let known = pts[lhs as usize].covers_word(fld_obj >> 6, 1 << (fld_obj & 63));
                        coverage.at_capacity(known);
                    } else if pts[lhs as usize].insert(fld_obj) {
                        delta_pts[lhs as usize].insert(fld_obj);
                        if !in_wl[lhs as usize] {
                            in_wl[lhs as usize] = true;
                            worklist.push_back(lhs);
                        }
                    }
                }
            }
        }

        // FieldStore: `v.field = rhs` => for each `o` in delta(v), add copy edge `rhs -> (o::field)`
        let n_fstores = field_stores_by_lhs[v as usize].len();
        if n_fstores > 0 {
            for o in delta.iter_bits() {
                for fsi in 0..n_fstores {
                    let (rhs, fid) = field_stores_by_lhs[v as usize][fsi];
                    let depth = field_depth[o as usize];
                    let k_limited = depth >= MAX_FIELD_DEPTH
                        || last_field_id[o as usize] == Some(fid);
                    let fld_obj = if k_limited {
                        o
                    } else if let Some(&existing) = field_cache.get(&(o, fid)) {
                        existing
                    } else if id_to_str.len() >= max_total_vars {
                        coverage.field_capacity_hits += 1;
                        o
                    } else {
                        let key = format!("{}::{}", id_to_str[o as usize], id_to_str[fid as usize]);
                        let id = id_to_str.len() as u32;
                        id_to_str.push(key);
                        field_cache.insert((o, fid), id);
                        pts.push(SparseBitSet::default());
                        delta_pts.push(SparseBitSet::default());
                        copy_adj.push(Vec::new());
                        copy_adj_set.push(FxHashSet::default());
                        loads_by_rhs.push(Vec::new());
                        stores_by_lhs.push(Vec::new());
                        fields_by_rhs.push(Vec::new());
                        field_stores_by_lhs.push(Vec::new());
                        in_wl.push(false);
                        rep_of.push(id);
                        field_depth.push(depth + 1);
                        last_field_id.push(Some(fid));
                        id
                    };
                    if rhs != fld_obj && copy_adj_set[rhs as usize].insert(fld_obj) {
                        copy_adj[rhs as usize].push(fld_obj);
                        if !pts[rhs as usize].is_empty() {
                            union_pts_pair(
                                &mut pts,
                                rhs as usize,
                                fld_obj as usize,
                                MAX_PTS_PER_VAR,
                                &mut new_bits_buf,
                                &mut coverage,
                            );
                            if !new_bits_buf.is_empty() {
                                for &b in &new_bits_buf {
                                    delta_pts[fld_obj as usize].insert(b);
                                }
                                new_bits_buf.clear();
                                if !in_wl[fld_obj as usize] {
                                    in_wl[fld_obj as usize] = true;
                                    worklist.push_back(fld_obj);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Delta propagation along copy edges `v -> dst` (index-based, zero cloning)
        let n_dsts = copy_adj[v as usize].len();
        for di in 0..n_dsts {
            let dst = copy_adj[v as usize][di];
            pts[dst as usize].union_with_delta(
                &delta, MAX_PTS_PER_VAR, &mut new_bits_buf, &mut coverage,
            );
            if !new_bits_buf.is_empty() {
                for &b in &new_bits_buf {
                    delta_pts[dst as usize].insert(b);
                }
                new_bits_buf.clear();
                if !in_wl[dst as usize] {
                    in_wl[dst as usize] = true;
                    worklist.push_back(dst);
                }
            }
        }
    }

    let mut out_pts: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut resolved_alias_vars = 0usize;
    for vid in 0..num_vars {
        let rep = rep_of[vid] as usize;
        if !pts[rep].is_empty() {
            resolved_alias_vars += 1;
            let set: FxHashSet<String> = pts[rep]
                .iter_bits()
                .filter_map(|t| id_to_str.get(t as usize).cloned())
                .collect();
            out_pts.insert(id_to_str[vid].clone(), set);
        }
    }

    AndersenResult {
        pts: out_pts,
        total_constraints,
        heap_alloc_sites,
        resolved_alias_vars,
        scc_collapsed,
        iterations,
        truncated: coverage.truncated(),
        coverage,
    }
}

/// Iterative Tarjan SCC on the initial Copy graph; returns `(rep_of, collapsed_count)`.
fn compute_scc_reps(n: usize, adj: &[Vec<u32>]) -> (Vec<u32>, usize) {
    let mut index_counter = 0u32;
    let mut indices = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut rep_of: Vec<u32> = (0..n as u32).collect();
    let mut collapsed = 0usize;

    struct Frame {
        v: usize,
        edge_idx: usize,
    }

    for start in 0..n {
        if indices[start] != u32::MAX || adj[start].is_empty() {
            continue;
        }
        let mut call_stack = vec![Frame { v: start, edge_idx: 0 }];
        indices[start] = index_counter;
        lowlink[start] = index_counter;
        index_counter += 1;
        stack.push(start);
        on_stack[start] = true;

        while let Some(top) = call_stack.last_mut() {
            let v = top.v;
            if top.edge_idx < adj[v].len() {
                let w = adj[v][top.edge_idx] as usize;
                top.edge_idx += 1;
                if indices[w] == u32::MAX {
                    indices[w] = index_counter;
                    lowlink[w] = index_counter;
                    index_counter += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call_stack.push(Frame { v: w, edge_idx: 0 });
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(indices[w]);
                }
            } else {
                let v_low = lowlink[v];
                let v_idx = indices[v];
                call_stack.pop();
                if let Some(parent) = call_stack.last() {
                    lowlink[parent.v] = lowlink[parent.v].min(v_low);
                }
                if v_low == v_idx {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    if comp.len() > 1 {
                        let rep = *comp.iter().min().unwrap() as u32;
                        for &m in &comp {
                            rep_of[m] = rep;
                        }
                        collapsed += comp.len() - 1;
                    }
                }
            }
        }
    }

    (rep_of, collapsed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use cpg_builder::{PtrConstraint, TuShardBuilder};

    #[test]
    fn capacity_distinguishes_subset_from_missing_word_or_bit() {
        let mut target = SparseBitSet::default();
        for x in [1, 63, 64, 191] {
            target.insert(x);
        }
        for (bits, rejected) in [
            (vec![], false),
            (vec![1, 64], false),
            (vec![1, 63, 64, 191], false),
            (vec![1, 65], true),
            (vec![192], true),
            (vec![1, 63, 64, 191, 192], true),
        ] {
            let mut src = SparseBitSet::default();
            for x in bits {
                src.insert(x);
            }
            let mut status = PointsCoverage::default();
            let mut delta = Vec::new();
            target.union_with_delta(&src, 4, &mut delta, &mut status);
            assert!(delta.is_empty());
            assert_eq!(status.truncated(), rejected);
            assert_eq!(status.rejected_updates, usize::from(rejected));
            assert_eq!(status.redundant_at_capacity, usize::from(!rejected && !src.is_empty()));
        }
    }

    #[test]
    fn large_initial_set_does_not_mask_a_real_drop() {
        for n in [256, 502] {
            for novel in [false, true] {
                let mut b = TuShardBuilder::with_capacity("large.c", n + 2, 0);
                let dst = b.intern("dst").0;
                let src = b.intern("src").0;
                for i in 0..n {
                    let rhs_sym = b.intern(&format!("object{i}")).0;
                    b.add_ptr_constraint(PtrConstraint { lhs_sym: dst, rhs_sym, ..Default::default() });
                }
                let rhs_sym = b.intern(if novel { "extra" } else { "object255" }).0;
                b.add_ptr_constraint(PtrConstraint { lhs_sym: src, rhs_sym, ..Default::default() });
                b.add_ptr_constraint(PtrConstraint { lhs_sym: dst, rhs_sym: src, kind: 1, ..Default::default() });
                let r = solve_andersen_points_to(&[b.finish()]);
                assert_eq!(r.pts["dst"].len(), n);
                assert_eq!(r.truncated, novel);
                assert_eq!(r.coverage.rejected_updates, usize::from(novel));
                assert_eq!(r.coverage.redundant_at_capacity, usize::from(!novel));
            }
        }
    }

    #[test]
    fn exact_worklist_and_field_boundaries() {
        let empty = solve_with_limits(&[], 0, 0);
        assert!(!empty.truncated);
        assert_eq!(empty.iterations, 0);
        let mut b = TuShardBuilder::with_capacity("limits.c", 4, 0);
        let p = b.intern("p").0;
        let rhs_sym = b.intern("obj").0;
        let lhs_sym = b.intern("out").0;
        let field_sym = b.intern("field").0;
        b.add_ptr_constraint(PtrConstraint { lhs_sym: p, rhs_sym, ..Default::default() });
        for _ in 0..2 {
            b.add_ptr_constraint(PtrConstraint { lhs_sym, rhs_sym: p, field_sym, kind: 5, ..Default::default() });
        }
        let input = [b.finish()];
        let complete = solve_with_limits(&input, 2, 1);
        assert_eq!(complete.iterations, 2);
        assert!(!complete.truncated);
        assert!(complete.pts["out"].contains("obj::field"));
        assert_eq!(complete.pts["out"].len(), 1);
        let cut = solve_with_limits(&input, 1, 1);
        assert!(cut.truncated && cut.coverage.iteration_limit_hit);
        assert_eq!(cut.iterations, 1);
        let cut = solve_with_limits(&input, 2, 0);
        assert!(cut.truncated && cut.coverage.field_capacity_hits > 0);
    }

    #[test]
    fn andersen_scc_cycle_field_sensitive_and_alias() {
        let mut b = TuShardBuilder::with_capacity("pts.c", 8, 8);
        let p = b.intern("p").0;
        let q = b.intern("q").0;
        let r = b.intern("r").0;
        let obj = b.intern("heap@1").0;
        let fld = b.intern("buf").0;
        let f_dst = b.intern("f_dst").0;

        b.add_ptr_constraint(PtrConstraint { node_id: 0, enclosing_fn: 0, lhs_sym: p, rhs_sym: obj, field_sym: u32::MAX, kind: 4, _pad: [0; 3] });
        // Cycle: p -> q -> r -> p
        b.add_ptr_constraint(PtrConstraint { node_id: 1, enclosing_fn: 0, lhs_sym: q, rhs_sym: p, field_sym: u32::MAX, kind: 1, _pad: [0; 3] });
        b.add_ptr_constraint(PtrConstraint { node_id: 2, enclosing_fn: 0, lhs_sym: r, rhs_sym: q, field_sym: u32::MAX, kind: 1, _pad: [0; 3] });
        b.add_ptr_constraint(PtrConstraint { node_id: 3, enclosing_fn: 0, lhs_sym: p, rhs_sym: r, field_sym: u32::MAX, kind: 1, _pad: [0; 3] });
        // Field constraint: f_dst = p.buf
        b.add_ptr_constraint(PtrConstraint { node_id: 4, enclosing_fn: 0, lhs_sym: f_dst, rhs_sym: p, field_sym: fld, kind: 5, _pad: [0; 3] });

        let shard = b.finish();
        let res = solve_andersen_points_to(&[shard]);
        assert!(res.scc_collapsed >= 2);
        assert!(res.may_alias("p", "r"));
        assert!(!res.may_alias("nonexistent", "nonexistent"));
        assert!(res.points_to("f_dst").is_some_and(|s| s.contains("heap@1::buf")));
    }

    #[test]
    fn andersen_k_limiting_terminates_on_recursive_linked_list() {
        let mut b = TuShardBuilder::with_capacity("ll.c", 4, 4);
        let p = b.intern("p").0;
        let head = b.intern("heap@head").0;
        let next = b.intern("next").0;
        b.add_ptr_constraint(PtrConstraint { node_id: 0, enclosing_fn: 0, lhs_sym: p, rhs_sym: head, field_sym: u32::MAX, kind: 4, _pad: [0; 3] });
        // p = p->next (recursive self-field traversal)
        b.add_ptr_constraint(PtrConstraint { node_id: 1, enclosing_fn: 0, lhs_sym: p, rhs_sym: p, field_sym: next, kind: 5, _pad: [0; 3] });
        let shard = b.finish();
        let res = solve_andersen_points_to(&[shard]);
        assert!(res.points_to("p").is_some_and(|s| s.contains("heap@head")));
        assert!(res.iterations < 100);
    }

    #[test]
    fn andersen_preserves_field_sensitivity_for_scoped_names() {
        let mut b = TuShardBuilder::with_capacity("scoped.c", 6, 6);
        let p = b.intern("tu0::func::p").0;
        let obj = b.intern("tu0::func::obj").0;
        let fld_a = b.intern("a").0;
        let fld_b = b.intern("b").0;
        let dst_a = b.intern("tu0::func::pa").0;
        let dst_b = b.intern("tu0::func::pb").0;

        b.add_ptr_constraint(PtrConstraint { node_id: 0, enclosing_fn: 0, lhs_sym: p, rhs_sym: obj, field_sym: u32::MAX, kind: 4, _pad: [0; 3] });
        b.add_ptr_constraint(PtrConstraint { node_id: 1, enclosing_fn: 0, lhs_sym: dst_a, rhs_sym: p, field_sym: fld_a, kind: 5, _pad: [0; 3] });
        b.add_ptr_constraint(PtrConstraint { node_id: 2, enclosing_fn: 0, lhs_sym: dst_b, rhs_sym: p, field_sym: fld_b, kind: 5, _pad: [0; 3] });

        let shard = b.finish();
        let res = solve_andersen_points_to(&[shard]);
        assert!(res.points_to("tu0::func::pa").is_some_and(|s| s.contains("tu0::func::obj::a")));
        assert!(res.points_to("tu0::func::pb").is_some_and(|s| s.contains("tu0::func::obj::b")));
        assert!(!res.may_alias("tu0::func::pa", "tu0::func::pb"));
    }

    #[test]
    fn andersen_field_store_propagates_to_field_object() {
        let mut b = TuShardBuilder::with_capacity("fstore.c", 6, 6);
        let s = b.intern("s").0;
        let x = b.intern("x").0;
        let obj_s = b.intern("heap@s").0;
        let obj_x = b.intern("heap@x").0;
        let fld = b.intern("buf").0;

        b.add_ptr_constraint(PtrConstraint { node_id: 0, enclosing_fn: 0, lhs_sym: s, rhs_sym: obj_s, field_sym: u32::MAX, kind: 4, _pad: [0; 3] });
        b.add_ptr_constraint(PtrConstraint { node_id: 1, enclosing_fn: 0, lhs_sym: x, rhs_sym: obj_x, field_sym: u32::MAX, kind: 4, _pad: [0; 3] });
        // FieldStore: `s->buf = x` (kind = 6)
        b.add_ptr_constraint(PtrConstraint { node_id: 2, enclosing_fn: 0, lhs_sym: s, rhs_sym: x, field_sym: fld, kind: 6, _pad: [0; 3] });
        let shard = b.finish();
        let res = solve_andersen_points_to(&[shard]);
        assert!(res.points_to("s").is_some_and(|st| st.contains("heap@s")));
        assert!(res.points_to("x").is_some_and(|st| st.contains("heap@x")));
        assert_eq!(res.total_constraints, 3);
    }
}
