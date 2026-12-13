//! Stage-1 Relational Abstract Interpretation:
//! - `Interval` (`[lo, hi]` with widening `∇`, narrowing `Δ`, and arithmetic)
//! - `ZoneDomain` (Difference-Bound Matrix / DBM: `v_i - v_j <= c` and `v_i <= c`, `-v_i <= c`)
//!   with Floyd-Warshall canonical closure, `join`, `widen`, `refine_cond`, and CFG forward propagation.

use crate::smt_z3::Interval;
use cpg_builder::{PathCondMeta, TuShard, NO_INT_VAL};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;

const INF: i64 = i64::MAX / 4;

impl Interval {
    pub fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.saturating_add(rhs.lo).max(i64::MIN / 2),
            hi: self.hi.saturating_add(rhs.hi).min(i64::MAX / 2),
        }
    }

    pub fn sub(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.saturating_sub(rhs.hi).max(i64::MIN / 2),
            hi: self.hi.saturating_sub(rhs.lo).min(i64::MAX / 2),
        }
    }

    pub fn join(self, rhs: Self) -> Self {
        if self.is_empty() {
            return rhs;
        }
        if rhs.is_empty() {
            return self;
        }
        Self {
            lo: self.lo.min(rhs.lo),
            hi: self.hi.max(rhs.hi),
        }
    }

    pub fn widen(self, next: Self) -> Self {
        if self.is_empty() {
            return next;
        }
        Self {
            lo: if next.lo < self.lo { i64::MIN / 2 } else { self.lo },
            hi: if next.hi > self.hi { i64::MAX / 2 } else { self.hi },
        }
    }

    pub fn narrow(self, next: Self) -> Self {
        Self {
            lo: if self.lo <= i64::MIN / 4 { next.lo } else { self.lo },
            hi: if self.hi >= i64::MAX / 4 { next.hi } else { self.hi },
        }
    }
}

/// Difference-Bound Matrix (Zone Abstract Domain).
/// Index 0 is the special zero reference variable `v_0 = 0`:
/// - `mat[i][0] <= c` means `v_i <= c`
/// - `mat[0][i] <= c` means `-v_i <= c` (i.e. `v_i >= -c`)
/// - `mat[i][j] <= c` means `v_i - v_j <= c`
#[derive(Clone, Debug)]
pub struct ZoneDomain {
    var_to_idx: FxHashMap<String, usize>,
    idx_to_var: Vec<String>,
    /// Row-major `(N x N)` matrix where `N = idx_to_var.len()`.
    mat: Vec<i64>,
    dim: usize,
    pub is_bottom: bool,
}

impl Default for ZoneDomain {
    fn default() -> Self {
        Self::new()
    }
}

impl ZoneDomain {
    pub fn new() -> Self {
        let mut z = Self {
            var_to_idx: FxHashMap::default(),
            idx_to_var: vec!["__ZERO__".to_string()],
            mat: vec![0],
            dim: 1,
            is_bottom: false,
        };
        z.var_to_idx.insert("__ZERO__".to_string(), 0);
        z
    }

    pub fn get_or_insert_var(&mut self, name: &str) -> usize {
        if let Some(&idx) = self.var_to_idx.get(name) {
            return idx;
        }
        if self.dim >= 48 {
            // Cap dimension per function for guaranteed sub-millisecond Floyd-Warshall closure
            return 0;
        }
        let new_idx = self.dim;
        let new_dim = self.dim + 1;
        let mut new_mat = vec![INF; new_dim * new_dim];
        for r in 0..self.dim {
            for c in 0..self.dim {
                new_mat[r * new_dim + c] = self.mat[r * self.dim + c];
            }
        }
        new_mat[new_idx * new_dim + new_idx] = 0;
        self.mat = new_mat;
        self.dim = new_dim;
        self.var_to_idx.insert(name.to_string(), new_idx);
        self.idx_to_var.push(name.to_string());
        new_idx
    }

    #[inline]
    fn get(&self, r: usize, c: usize) -> i64 {
        self.mat[r * self.dim + c]
    }

    #[inline]
    fn set_min(&mut self, r: usize, c: usize, val: i64) {
        let idx = r * self.dim + c;
        if val < self.mat[idx] {
            self.mat[idx] = val;
        }
    }

    /// Adds constraint `lhs - rhs <= bound` (use idx 0 for constant 0) and runs incremental closure.
    pub fn add_diff_constraint(&mut self, lhs: usize, rhs: usize, bound: i64) {
        if self.is_bottom || (lhs == 0 && rhs == 0) {
            if lhs == 0 && rhs == 0 && bound < 0 {
                self.is_bottom = true;
            }
            return;
        }
        self.set_min(lhs, rhs, bound);
        self.close();
    }

    /// Adds `var <= hi` and/or `var >= lo`.
    pub fn constrain_const(&mut self, var: &str, lo: Option<i64>, hi: Option<i64>) {
        let idx = self.get_or_insert_var(var);
        if idx == 0 {
            return;
        }
        if let Some(h) = hi {
            self.set_min(idx, 0, h);
        }
        if let Some(l) = lo {
            self.set_min(0, idx, l.saturating_neg());
        }
        self.close();
    }

    /// Floyd-Warshall canonical closure; detects negative cycles -> `is_bottom = true`.
    pub fn close(&mut self) {
        if self.is_bottom {
            return;
        }
        let n = self.dim;
        for k in 0..n {
            for i in 0..n {
                let ik = self.mat[i * n + k];
                if ik >= INF {
                    continue;
                }
                for j in 0..n {
                    let kj = self.mat[k * n + j];
                    if kj >= INF {
                        continue;
                    }
                    let sum = ik.saturating_add(kj);
                    let ij = &mut self.mat[i * n + j];
                    if sum < *ij {
                        *ij = sum;
                    }
                }
                if self.mat[i * n + i] < 0 {
                    self.is_bottom = true;
                    return;
                }
            }
        }
    }

    /// Refines this Zone state using a `PathCondMeta` branch condition.
    pub fn refine_cond(&mut self, lhs: &str, rhs: Option<&str>, const_val: i64, op: u8) {
        if self.is_bottom || lhs.is_empty() {
            return;
        }
        let li = self.get_or_insert_var(lhs);
        if li == 0 {
            return;
        }
        if op == 6 {
            // NonNull: `lhs != 0` (at least does not force 0)
            return;
        }
        if op == 7 {
            // IsNull: `lhs == 0`
            self.add_diff_constraint(li, 0, 0);
            self.add_diff_constraint(0, li, 0);
            return;
        }

        if let Some(r_name) = rhs {
            let ri = self.get_or_insert_var(r_name);
            if ri == 0 {
                return;
            }
            match op {
                0 => self.add_diff_constraint(li, ri, -1), // lhs < rhs  => lhs - rhs <= -1
                1 => self.add_diff_constraint(li, ri, 0),  // lhs <= rhs => lhs - rhs <= 0
                2 => self.add_diff_constraint(ri, li, -1), // lhs > rhs  => rhs - lhs <= -1
                3 => self.add_diff_constraint(ri, li, 0),  // lhs >= rhs => rhs - lhs <= 0
                4 => {
                    self.add_diff_constraint(li, ri, 0);
                    self.add_diff_constraint(ri, li, 0);
                }
                _ => {}
            }
        } else if const_val != NO_INT_VAL {
            match op {
                0 => self.add_diff_constraint(li, 0, const_val.saturating_sub(1)), // lhs < C
                1 => self.add_diff_constraint(li, 0, const_val),                   // lhs <= C
                2 => self.add_diff_constraint(0, li, const_val.saturating_add(1).saturating_neg()), // lhs > C
                3 => self.add_diff_constraint(0, li, const_val.saturating_neg()),  // lhs >= C
                4 => {
                    self.add_diff_constraint(li, 0, const_val);
                    self.add_diff_constraint(0, li, const_val.saturating_neg());
                }
                _ => {}
            }
        }
    }

    pub fn interval_of(&self, var: &str) -> Interval {
        if self.is_bottom {
            return Interval { lo: 1, hi: 0 };
        }
        let Some(&idx) = self.var_to_idx.get(var) else {
            return Interval::TOP;
        };
        let hi = self.get(idx, 0);
        let lo_neg = self.get(0, idx);
        let lo = if lo_neg >= INF { i64::MIN / 2 } else { lo_neg.saturating_neg() };
        let hi_clamped = if hi >= INF { i64::MAX / 2 } else { hi };
        Interval { lo, hi: hi_clamped }
    }

    /// Checks whether `lhs < rhs_const` is guaranteed (`Must`) or possible (`May`).
    pub fn check_lt_const(&self, var: &str, bound: i64) -> Option<bool> {
        let iv = self.interval_of(var);
        if iv.is_empty() {
            return Some(true);
        }
        if iv.hi < bound {
            Some(true) // Proven strictly less than bound
        } else if iv.lo >= bound {
            Some(false) // Proven >= bound (OOB!)
        } else {
            None // Unknown
        }
    }

    /// Checks whether `lhs - rhs <= c` is proven in the Zone DBM.
    pub fn proves_diff_le(&self, lhs: &str, rhs: &str, c: i64) -> bool {
        if self.is_bottom {
            return true;
        }
        let Some(&li) = self.var_to_idx.get(lhs) else {
            return false;
        };
        let Some(&ri) = self.var_to_idx.get(rhs) else {
            return false;
        };
        self.get(li, ri) <= c
    }

    pub fn join(&mut self, other: &Self) {
        if other.is_bottom {
            return;
        }
        if self.is_bottom {
            *self = other.clone();
            return;
        }
        for (v, &oidx) in &other.var_to_idx {
            if oidx == 0 {
                continue;
            }
            let sidx = self.get_or_insert_var(v);
            if sidx == 0 {
                continue;
            }
            for (v2, &oidx2) in &other.var_to_idx {
                let sidx2 = if v2 == "__ZERO__" {
                    0
                } else {
                    self.get_or_insert_var(v2)
                };
                if v2 != "__ZERO__" && sidx2 == 0 {
                    continue;
                }
                let a = self.get(sidx, sidx2);
                let b = other.get(oidx, oidx2);
                self.mat[sidx * self.dim + sidx2] = a.max(b);
            }
        }
    }

    pub fn widen(&mut self, next: &Self) {
        if next.is_bottom || self.is_bottom {
            return;
        }
        for (v, &nidx) in &next.var_to_idx {
            if nidx == 0 {
                continue;
            }
            let sidx = self.get_or_insert_var(v);
            if sidx == 0 {
                continue;
            }
            for (v2, &nidx2) in &next.var_to_idx {
                let sidx2 = if v2 == "__ZERO__" {
                    0
                } else {
                    self.get_or_insert_var(v2)
                };
                if v2 != "__ZERO__" && sidx2 == 0 {
                    continue;
                }
                let cur = self.get(sidx, sidx2);
                let nxt = next.get(nidx, nidx2);
                if nxt > cur {
                    self.mat[sidx * self.dim + sidx2] = INF;
                }
            }
        }
    }
}

/// Runs CFG forward relational abstract interpretation (`ZoneDomain` with widening)
/// for a single function, returning `in_state[cfg_node]` for path-sensitive queries.
pub fn run_zone_abstract_interp(
    fn_id: u32,
    cfg_adj: &FxHashMap<u32, Vec<u32>>,
    path_conds: &[&PathCondMeta],
    shard: &TuShard,
) -> FxHashMap<u32, ZoneDomain> {
    let mut cond_by_edge: FxHashMap<(u32, u32), Vec<&PathCondMeta>> = FxHashMap::default();
    let mut cond_by_branch: FxHashMap<u32, Vec<&PathCondMeta>> = FxHashMap::default();
    for &pc in path_conds {
        cond_by_edge.entry((pc.branch_node, pc.target_node)).or_default().push(pc);
        cond_by_branch.entry(pc.branch_node).or_default().push(pc);
    }

    let mut states: FxHashMap<u32, ZoneDomain> = FxHashMap::default();
    let mut visit_cnt: FxHashMap<u32, usize> = FxHashMap::default();
    // Acyclic predecessors should settle before a join is processed. Compute
    // postorder iteratively to keep very deep control flow off the call stack.
    let mut order = FxHashMap::default();
    let mut seen = FxHashSet::default();
    let mut stack = vec![(fn_id, false)];
    while let Some((node, exiting)) = stack.pop() {
        if exiting {
            order.insert(node, order.len());
        } else if seen.insert(node) {
            stack.push((node, true));
            if let Some(next) = cfg_adj.get(&node) {
                stack.extend(next.iter().rev().map(|&child| (child, false)));
            }
        }
    }
    // A pending key always sees the most recently joined state.
    let mut pending = BTreeSet::from([(order[&fn_id], fn_id)]);
    states.insert(fn_id, ZoneDomain::new());

    let mut steps = 0usize;
    while let Some((_, u)) = pending.pop_last() {
        steps += 1;
        if crate::budget::exceeded(crate::budget::Pass::Zone, steps, 10_000) {
            break;
        }
        let cur_state = states.get(&u).cloned().unwrap_or_default();
        if cur_state.is_bottom {
            continue;
        }
        if let Some(succs) = cfg_adj.get(&u) {
            for &w in succs {
                let mut next_state = cur_state.clone();
                if let Some(pcs) = cond_by_edge.get(&(u, w)).or_else(|| cond_by_branch.get(&u)) {
                    for pc in pcs {
                        if pc.target_node == w || pc.target_node == u {
                            let l = shard.symbol_str(pc.lhs_sym);
                            let r = if pc.rhs_sym == u32::MAX {
                                None
                            } else {
                                Some(shard.symbol_str(pc.rhs_sym))
                            };
                            next_state.refine_cond(l, r, pc.const_val, pc.op);
                        }
                    }
                }
                if next_state.is_bottom {
                    continue;
                }
                let cnt = visit_cnt.entry(w).or_default();
                *cnt += 1;
                if let Some(prev) = states.get_mut(&w) {
                    let mut joined = prev.clone();
                    if *cnt > 3 {
                        joined.widen(&next_state);
                    } else {
                        joined.join(&next_state);
                    }
                    if joined.dim == prev.dim && joined.mat == prev.mat {
                        continue;
                    }
                    *prev = joined;
                } else {
                    states.insert(w, next_state);
                }
                pending.insert((order[&w], w));
            }
        }
    }

    states
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zone_worklist_visits_chains_joins_and_exits_after_a_cycle() {
        let shard = cpg_builder::TuShardBuilder::with_capacity("work.c", 8, 8).finish();
        let mut graph = FxHashMap::default();
        graph.insert(0, vec![1, 2]);
        graph.insert(1, vec![3]);
        graph.insert(2, vec![3]);
        graph.insert(3, vec![4]);
        graph.insert(4, vec![1, 5]);
        graph.insert(6, vec![7]);
        let states = run_zone_abstract_interp(0, &graph, &[], &shard);
        assert_eq!(states.len(), 6);
        assert!((0..=5).all(|n| states.contains_key(&n)));
    }

    #[test]
    fn zone_domain_proves_relational_bounds() {
        let mut z = ZoneDomain::new();
        // i < len, len <= 16  =>  i <= 15 (proven < 16!)
        z.refine_cond("i", Some("len"), NO_INT_VAL, 0);
        z.refine_cond("len", None, 16, 1);
        assert_eq!(z.check_lt_const("i", 16), Some(true));
        assert!(z.proves_diff_le("i", "len", -1));

        // Contradiction: i < 8 && i >= 8 => bottom!
        let mut z2 = ZoneDomain::new();
        z2.refine_cond("i", None, 8, 0);
        z2.refine_cond("i", None, 8, 3);
        assert!(z2.is_bottom);
    }
}
