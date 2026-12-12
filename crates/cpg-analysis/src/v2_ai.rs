//! V2 Reduced-Product Abstract Interpretation Engine over Unified SSA IR.
//!
//! Combines in a single fixpoint over `clang::CFG::buildCFG`-lowered 3-address SSA IR:
//! 1. Numerical Interval domain `[lo, hi]` with widening/narrowing and signed/unsigned transfer functions
//! 2. Disjunctive Non-Zero exclusion (`[lo, hi] \ {0}`) for `x != 0`, `a | 1`, `n + 1`
//! 3. Lightweight Relational Difference Constraints (`x - y <= c`, `a > b => a - b >= 1`)
//! 4. Field-Sensitive Symbolic Heap (`Null` / `NonNull` / `MaybeNull` / `Top`)
//! 5. Bottom-up Relational Interprocedural Summaries (`ret == 0 => *out != NULL`, `return_interval`)
//! 6. Whole-program Co-Inductive GFP invariants (`nonzero_invariants`, `nonnull_field_invariants`)

use crate::smt_z3::Interval;
use crate::summary::FunctionSummaries;
use cpg_builder::{SsaBlockMeta, SsaEdgeMeta, SsaFlags, SsaInstMeta, SsaOp, TuShard, NO_INT_VAL};
use rustc_hash::{FxHashMap, FxHashSet};

const MIN_B: i64 = i64::MIN / 4;
const MAX_B: i64 = i64::MAX / 4;
const SYM_NONE: u32 = u32::MAX;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum V2Verdict {
    /// Mathematically proven safe on all reachable CFG paths.
    MustSafe,
    /// Mathematically proven buggy (divisor == 0 or pointer == NULL) on a reachable path.
    MustBug,
    /// Reachable path may be unsafe (neither proven safe nor proven always-buggy).
    MayBug,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum PtrNullness {
    Bottom,
    Null,
    NonNull,
    MaybeNull,
    Top,
}

impl PtrNullness {
    #[inline]
    pub fn join(self, other: Self) -> Self {
        use PtrNullness::*;
        match (self, other) {
            (Bottom, x) | (x, Bottom) => x,
            (Null, Null) => Null,
            (NonNull, NonNull) => NonNull,
            (Null, NonNull) | (NonNull, Null) | (MaybeNull, Null) | (Null, MaybeNull)
            | (MaybeNull, NonNull) | (NonNull, MaybeNull) | (MaybeNull, MaybeNull) => MaybeNull,
            (Top, _) | (_, Top) => Top,
        }
    }
}

/// V2 Symbolic Heap Ownership & Lifetime Lattice for UAF and Double-Free.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum HeapState {
    Bottom,
    Live,
    Freed,
    MaybeFreed,
}

impl HeapState {
    #[inline]
    pub fn join(self, other: Self) -> Self {
        use HeapState::*;
        match (self, other) {
            (Bottom, x) | (x, Bottom) => x,
            (Live, Live) => Live,
            (Freed, Freed) => Freed,
            (Live, Freed) | (Freed, Live) | (MaybeFreed, _) | (_, MaybeFreed) => MaybeFreed,
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct AbstractVal {
    pub iv: Interval,
    pub nonzero: bool,
    pub ptr: PtrNullness,
    pub lsb_one: bool,
    pub lsb_zero: bool,
}

impl AbstractVal {
    pub const TOP: Self = Self {
        iv: Interval { lo: MIN_B, hi: MAX_B },
        nonzero: false,
        ptr: PtrNullness::Top,
        lsb_one: false,
        lsb_zero: false,
    };

    pub const BOTTOM: Self = Self {
        iv: Interval { lo: 1, hi: 0 },
        nonzero: false,
        ptr: PtrNullness::Bottom,
        lsb_one: false,
        lsb_zero: false,
    };

    pub fn from_const(c: i64) -> Self {
        let clamped = c.clamp(MIN_B, MAX_B);
        let mut v = Self {
            iv: Interval { lo: clamped, hi: clamped },
            nonzero: c != 0,
            ptr: if c == 0 { PtrNullness::Null } else { PtrNullness::NonNull },
            lsb_one: (c & 1) != 0,
            lsb_zero: (c & 1) == 0,
        };
        v.reduce();
        v
    }

    pub fn from_interval(lo: i64, hi: i64) -> Self {
        let lo_c = lo.clamp(MIN_B, MAX_B);
        let hi_c = hi.clamp(MIN_B, MAX_B);
        let mut v = Self {
            iv: Interval { lo: lo_c, hi: hi_c },
            nonzero: false,
            ptr: PtrNullness::Top,
            lsb_one: lo_c == hi_c && (lo_c & 1) != 0,
            lsb_zero: lo_c == hi_c && (lo_c & 1) == 0,
        };
        v.reduce();
        v
    }

    pub fn nonnull_ptr() -> Self {
        Self {
            iv: Interval { lo: MIN_B, hi: MAX_B },
            nonzero: true,
            ptr: PtrNullness::NonNull,
            lsb_one: false,
            lsb_zero: false,
        }
    }

    pub fn null_ptr() -> Self {
        Self {
            iv: Interval { lo: 0, hi: 0 },
            nonzero: false,
            ptr: PtrNullness::Null,
            lsb_one: false,
            lsb_zero: true,
        }
    }

    pub fn maybe_null_ptr() -> Self {
        Self {
            iv: Interval { lo: MIN_B, hi: MAX_B },
            nonzero: false,
            ptr: PtrNullness::MaybeNull,
            lsb_one: false,
            lsb_zero: false,
        }
    }

    pub fn unsigned_top() -> Self {
        Self {
            iv: Interval { lo: 0, hi: MAX_B },
            nonzero: false,
            ptr: PtrNullness::Top,
            lsb_one: false,
            lsb_zero: false,
        }
    }

    #[inline]
    pub fn is_bottom(&self) -> bool {
        self.iv.lo > self.iv.hi || self.ptr == PtrNullness::Bottom
    }

    /// Reduced-product mutual tightening between `iv`, `nonzero`, and `ptr`.
    pub fn reduce(&mut self) {
        if self.iv.lo > self.iv.hi || self.ptr == PtrNullness::Bottom || (self.lsb_one && self.lsb_zero) {
            *self = Self::BOTTOM;
            return;
        }
        if self.lsb_one {
            self.nonzero = true;
        }
        if self.ptr == PtrNullness::Null {
            if self.nonzero || self.lsb_one || self.iv.lo > 0 || self.iv.hi < 0 {
                *self = Self::BOTTOM;
                return;
            }
            self.iv = Interval { lo: 0, hi: 0 };
            self.lsb_zero = true;
            return;
        }
        if self.ptr == PtrNullness::NonNull {
            self.nonzero = true;
        }
        if self.iv.lo > 0 || self.iv.hi < 0 {
            self.nonzero = true;
            if matches!(self.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                self.ptr = PtrNullness::NonNull;
            }
        }
        if self.iv.lo == 0 && self.iv.hi == 0 {
            if self.nonzero {
                *self = Self::BOTTOM;
                return;
            }
            if matches!(self.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                self.ptr = PtrNullness::Null;
            }
            return;
        }
        if self.nonzero {
            if self.iv.lo == 0 {
                self.iv.lo = 1;
            }
            if self.iv.hi == 0 {
                self.iv.hi = -1;
            }
            if self.iv.lo > self.iv.hi {
                *self = Self::BOTTOM;
                return;
            }
            if matches!(self.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                self.ptr = PtrNullness::NonNull;
            }
        }
    }

    #[inline]
    pub fn is_proven_nonzero(&self) -> bool {
        !self.is_bottom() && (self.nonzero || self.iv.lo > 0 || self.iv.hi < 0 || self.ptr == PtrNullness::NonNull)
    }

    #[inline]
    pub fn is_proven_zero(&self) -> bool {
        !self.is_bottom() && ((self.iv.lo == 0 && self.iv.hi == 0) || self.ptr == PtrNullness::Null)
    }

    #[inline]
    pub fn is_proven_nonnull(&self) -> bool {
        !self.is_bottom() && (self.ptr == PtrNullness::NonNull || self.nonzero || self.iv.lo > 0 || self.iv.hi < 0)
    }

    #[inline]
    pub fn is_proven_null(&self) -> bool {
        !self.is_bottom() && (self.ptr == PtrNullness::Null || (self.iv.lo == 0 && self.iv.hi == 0))
    }

    pub fn join(self, other: Self) -> Self {
        if self.is_bottom() {
            return other;
        }
        if other.is_bottom() {
            return self;
        }
        let mut r = Self {
            iv: Interval {
                lo: self.iv.lo.min(other.iv.lo),
                hi: self.iv.hi.max(other.iv.hi),
            },
            nonzero: self.nonzero && other.nonzero,
            ptr: self.ptr.join(other.ptr),
            lsb_one: self.lsb_one && other.lsb_one,
            lsb_zero: self.lsb_zero && other.lsb_zero,
        };
        r.reduce();
        r
    }

    pub fn widen(self, next: Self) -> Self {
        if self.is_bottom() {
            return next;
        }
        if next.is_bottom() {
            return self;
        }
        let mut r = Self {
            iv: Interval {
                lo: if next.iv.lo < self.iv.lo { MIN_B } else { self.iv.lo },
                hi: if next.iv.hi > self.iv.hi { MAX_B } else { self.iv.hi },
            },
            nonzero: self.nonzero && next.nonzero,
            ptr: self.ptr.join(next.ptr),
            lsb_one: self.lsb_one && next.lsb_one,
            lsb_zero: self.lsb_zero && next.lsb_zero,
        };
        r.reduce();
        r
    }
}

#[derive(Clone, Debug)]
enum ValOrigin {
    Var(String),
    Field { base_var: Option<String>, field_key: String },
    Cmp { op: u8, lhs: u32, rhs: u32 },
    LogNot(u32),
    LogAnd(u32, u32),
    LogOr(u32, u32),
    Sum(u32, u32),
    Mul(u32, u32),
    EmptyCall(String),
    CallRet { callee: String, out_args: Vec<(u16, String, Option<AbstractVal>, bool)>, var: Option<String> },
    MinOf(Vec<String>),
}

#[derive(Clone, Debug)]
struct AbstractState {
    is_bottom: bool,
    vars: FxHashMap<String, AbstractVal>,
    fields: FxHashMap<String, AbstractVal>,
    vals: FxHashMap<u32, AbstractVal>,
    origins: FxHashMap<u32, ValOrigin>,
    /// Lightweight relational difference constraints: `(x, y) -> c` means `x - y <= c`.
    diffs: FxHashMap<(String, String), i64>,
    /// Pending call arguments collected before `SsaOp::Call`: `call_dst -> [(arg_idx, out_var_name)]`
    pending_call_out_args: FxHashMap<u32, Vec<(u16, String)>>,
    /// Argument indices whose `CallArg` carried an explicit out-arg symbol (e.g. `&x`).
    pending_call_explicit_out_args: FxHashMap<u32, FxHashSet<u16>>,
    /// Pending call argument SSA values: `call_dst -> [(arg_idx, arg_val)]`
    pending_call_arg_vals: FxHashMap<u32, Vec<(u16, u32)>>,
    /// Per-block narrowing cast provenance where non-zero / range proof failed: `val_id -> reason`.
    val_narrow_cast_reason: FxHashMap<u32, String>,
    /// Maps a local return-code variable (e.g. `int rc = init(&p);`) to `(callee, out_args)`.
    var_call_rets: FxHashMap<String, (String, Vec<(u16, String, Option<AbstractVal>, bool)>)>,
    /// Lightweight Trace Partitioning: `flag_var != 0 => { var -> refined AbstractVal }`.
    flag_implies: FxHashMap<String, FxHashMap<String, AbstractVal>>,
    /// Correlated condition-value implications: `(cond_var, cond_is_nonzero) => { target_var -> refined AbstractVal }`.
    select_implies: FxHashMap<(String, bool), FxHashMap<String, AbstractVal>>,
    /// Per-block SSA value correlation from `SsaOp::Select`: `val_id -> (cond_var, true_val, false_val)`.
    val_select_implies: FxHashMap<u32, (String, AbstractVal, AbstractVal)>,
    /// Local pointer variables freshly zero-initialized by `calloc`-like allocators (soundness guard for field invariants).
    zero_inited_vars: FxHashSet<String>,
    /// Per-block GVN symbolic expression keys for matching repeated subexpressions in `MAX(expr, k)` macros.
    expr_keys: FxHashMap<u32, String>,
    /// V2 Symbolic Heap lifetime per variable (missing = Live).
    heap_vars: FxHashMap<String, HeapState>,
    /// V2 Symbolic Heap lifetime per struct field `base::field` (missing = Live).
    heap_fields: FxHashMap<String, HeapState>,
    /// Pointer alias links `q -> p` (from `q = p;`), broken by reassignment or `p != q` guard.
    ptr_alias: FxHashMap<String, String>,
    /// Variables/values returned from user-defined nullable-return functions (not yet null-checked)
    var_nullable_ret: FxHashSet<String>,
    val_nullable_ret: FxHashSet<u32>,
    /// Conditional free guards: `ptr_var -> (cond_var, free_when_nonzero)`
    heap_free_guards: FxHashMap<String, (String, bool)>,
    /// Conditions active when `ptr_var` was freed: `ptr_var -> Vec<(cond_var, free_when_nonzero)>`
    freed_under_cond: FxHashMap<String, Vec<(String, bool)>>,
    /// Allocated buffer capacity origin key per pointer variable (`v:p -> origin_key(size)`).
    ptr_alloc_size: FxHashMap<String, String>,
    /// Per-block SSA value -> allocated buffer capacity origin key.
    val_alloc_size: FxHashMap<u32, String>,
    ptr_alloc_exact_cap: FxHashMap<String, (String, i64)>,
    val_alloc_exact_cap: FxHashMap<u32, (String, i64)>,
    /// Octagon sum lower-bound constraints: canonical `(min(a,b), max(a,b)) -> c` meaning `a + b >= c`.
    sum_lb: FxHashMap<(String, String), i64>,
    /// Dominating dereference expression keys proven non-null (invalidated on store/unknown call, intersected on join).
    nonnull_exprs: FxHashSet<String>,
    /// Constant element capacity of local stack arrays (`arr -> N` from `T arr[N]`).
    array_caps: FxHashMap<String, i64>,
    /// Per-block SSA value -> constant element capacity.
    val_array_cap: FxHashMap<u32, i64>,
    /// Per-block SSA values produced by `sizeof(...)` for unwrapping `malloc(n * sizeof(T))`.
    val_is_sizeof: FxHashSet<u32>,
    val_is_addrof: FxHashSet<u32>,
    /// Per-block `(x >> c) & mask` tracking: `val_id -> (var_key, shift_c)`.
    val_shifted_var: FxHashMap<u32, (String, i64)>,
    /// Per-block log2-table lookup tracking: `val_id -> (var_key, shift_c, zero_is_neg)`.
    val_log2_src: FxHashMap<u32, (String, i64, bool)>,
    /// Per-block conditional MSB lower-bound: `val_id -> (base_var_key, min_thresh)`.
    val_msb_cond: FxHashMap<u32, (String, i64)>,
    /// Persistent conditional MSB lower-bound per variable: `e_var_key -> (base_var_key, min_thresh)`.
    var_msb_cond: FxHashMap<String, (String, i64)>,
    /// Per-block byte-slice mask origin: `val_id -> (var_key, shift_c)` for `x & (0xff << shift_c)`.
    val_byte_mask: FxHashMap<u32, (String, i64)>,
    /// Per-block byte-slice nonzero facts from `(x & (0xff << shift)) != 0`.
    nonzero_byte_shifts: FxHashSet<(String, i64)>,
    /// Sound zero-implication map: `var != 0 => all dep vars != 0` (e.g. `len = nitems * size` => `len != 0 => nitems != 0 && size != 0`).
    nonzero_implies: FxHashMap<String, Vec<String>>,
    /// Per-block SSA value -> nonzero-implied variable keys (propagated across Mul/BitAnd/LogAnd/Copy/Load).
    val_nonzero_implies: FxHashMap<u32, Vec<String>>,
}

impl AbstractState {
    fn top() -> Self {
        Self {
            is_bottom: false,
            vars: FxHashMap::default(),
            fields: FxHashMap::default(),
            vals: FxHashMap::default(),
            origins: FxHashMap::default(),
            diffs: FxHashMap::default(),
            pending_call_out_args: FxHashMap::default(),
            pending_call_explicit_out_args: FxHashMap::default(),
            pending_call_arg_vals: FxHashMap::default(),
            val_narrow_cast_reason: FxHashMap::default(),
            var_call_rets: FxHashMap::default(),
            flag_implies: FxHashMap::default(),
            select_implies: FxHashMap::default(),
            val_select_implies: FxHashMap::default(),
            zero_inited_vars: FxHashSet::default(),
            expr_keys: FxHashMap::default(),
            heap_vars: FxHashMap::default(),
            heap_fields: FxHashMap::default(),
            ptr_alias: FxHashMap::default(),
            var_nullable_ret: FxHashSet::default(),
            val_nullable_ret: FxHashSet::default(),
            heap_free_guards: FxHashMap::default(),
            freed_under_cond: FxHashMap::default(),
            ptr_alloc_size: FxHashMap::default(),
            val_alloc_size: FxHashMap::default(),
            ptr_alloc_exact_cap: FxHashMap::default(),
            val_alloc_exact_cap: FxHashMap::default(),
            sum_lb: FxHashMap::default(),
            nonnull_exprs: FxHashSet::default(),
            array_caps: FxHashMap::default(),
            val_array_cap: FxHashMap::default(),
            val_is_sizeof: FxHashSet::default(),
            val_is_addrof: FxHashSet::default(),
            val_shifted_var: FxHashMap::default(),
            val_log2_src: FxHashMap::default(),
            val_msb_cond: FxHashMap::default(),
            var_msb_cond: FxHashMap::default(),
            val_byte_mask: FxHashMap::default(),
            nonzero_byte_shifts: FxHashSet::default(),
            nonzero_implies: FxHashMap::default(),
            val_nonzero_implies: FxHashMap::default(),
        }
    }

    fn get_val(&self, v: u32) -> AbstractVal {
        if v == SYM_NONE {
            return AbstractVal::TOP;
        }
        self.vals.get(&v).copied().unwrap_or(AbstractVal::TOP)
    }

    fn kill_diffs_for(&mut self, var: &str) {
        self.diffs.retain(|(a, b), _| a != var && b != var);
        self.sum_lb.retain(|(a, b), _| a != var && b != var);
    }

    fn add_sum_lb(&mut self, a: &str, b: &str, c: i64) {
        if a == b || self.sum_lb.len() > 32 {
            return;
        }
        let key = if a <= b {
            (a.to_string(), b.to_string())
        } else {
            (b.to_string(), a.to_string())
        };
        let e = self.sum_lb.entry(key).or_insert(c);
        if c > *e {
            *e = c;
        }
    }

    fn get_sum_lb(&self, a: &str, b: &str) -> Option<i64> {
        let key = if a <= b {
            (a.to_string(), b.to_string())
        } else {
            (b.to_string(), a.to_string())
        };
        self.sum_lb.get(&key).copied()
    }

    fn add_diff(&mut self, a: &str, b: &str, c: i64) {
        if a == b {
            if c < 0 {
                self.is_bottom = true;
            }
            return;
        }
        if self.diffs.len() > 64 {
            return;
        }
        let key = (a.to_string(), b.to_string());
        let entry = self.diffs.entry(key).or_insert(c);
        if c < *entry {
            *entry = c;
        }
        // Check direct 2-cycle contradiction: `a - b <= c1` and `b - a <= c2` with `c1 + c2 < 0`
        if let Some(&rev) = self.diffs.get(&(b.to_string(), a.to_string())) {
            if c.saturating_add(rev) < 0 {
                self.is_bottom = true;
                return;
            }
        }
        // 1-hop transitive difference closure: (x - a <= c1) & (a - b <= c) => (x - b <= c1 + c)
        // and (a - b <= c) & (b - y <= c2) => (a - y <= c + c2)
        if self.diffs.len() <= 48 {
            let mut derived: Vec<(String, String, i64)> = Vec::new();
            for ((u, v), &w) in &self.diffs {
                if v == a && u != b {
                    derived.push((u.clone(), b.to_string(), w.saturating_add(c).clamp(MIN_B, MAX_B)));
                } else if u == b && v != a {
                    derived.push((a.to_string(), v.clone(), c.saturating_add(w).clamp(MIN_B, MAX_B)));
                }
            }
            for (u, v, w) in derived {
                if self.diffs.len() > 64 {
                    break;
                }
                if let Some(&rev) = self.diffs.get(&(v.clone(), u.clone())) {
                    if w.saturating_add(rev) < 0 {
                        self.is_bottom = true;
                        return;
                    }
                }
                let e = self.diffs.entry((u, v)).or_insert(w);
                if w < *e {
                    *e = w;
                }
            }
        }
    }

    fn set_var(&mut self, name: &str, mut val: AbstractVal) {
        val.reduce();
        if val.is_bottom() {
            self.is_bottom = true;
            return;
        }
        let prev = self.vars.get(name).copied();
        self.kill_diffs_for(name);
        self.var_call_rets.remove(name);
        // Invalidate any implication whose target variable is overwritten
        for imp_map in self.flag_implies.values_mut() {
            imp_map.remove(name);
        }
        self.select_implies.remove(&(name.to_string(), true));
        self.select_implies.remove(&(name.to_string(), false));
        for imp_map in self.select_implies.values_mut() {
            imp_map.remove(name);
        }
        self.select_implies.retain(|_, m| !m.is_empty());
        self.nonzero_implies.remove(name);
        self.nonzero_implies.retain(|_, deps| {
            deps.retain(|d| d != name);
            !deps.is_empty()
        });
        // If a zero-initialized flag is set to a non-zero constant, capture currently refined vars as correlated implications
        if prev.map_or(false, |p| p.is_proven_zero()) && val.is_proven_nonzero() && self.flag_implies.len() < 8 {
            let mut snap = FxHashMap::default();
            for (vk, &vv) in &self.vars {
                if vk != name && (vv.is_proven_nonzero() || vv.is_proven_nonnull()) {
                    snap.insert(vk.clone(), vv);
                    if snap.len() >= 8 { break; }
                }
            }
            if !snap.is_empty() {
                self.flag_implies.insert(name.to_string(), snap);
            }
        } else {
            self.flag_implies.remove(name);
        }
        self.vars.insert(name.to_string(), val);
    }

    fn refine_var(&mut self, name: &str, refine_fn: impl FnOnce(&mut AbstractVal)) {
        if self.is_bottom {
            return;
        }
        let mut cur = self.vars.get(name).copied().unwrap_or(AbstractVal::TOP);
        refine_fn(&mut cur);
        cur.reduce();
        if cur.is_bottom() {
            self.is_bottom = true;
            return;
        }
        self.vars.insert(name.to_string(), cur);
        if cur.is_proven_nonnull() {
            self.var_nullable_ret.remove(name);
        }
        if cur.is_proven_nonzero() {
            if let Some(deps) = self.nonzero_implies.get(name).cloned() {
                for dep in deps {
                    if dep == name { continue; }
                    let mut dv = self.vars.get(&dep).copied().unwrap_or(AbstractVal::TOP);
                    if !dv.is_proven_nonzero() {
                        dv.nonzero = true;
                        if dv.iv.lo == 0 { dv.iv.lo = 1; }
                        dv.reduce();
                        if dv.is_bottom() {
                            self.is_bottom = true;
                            return;
                        }
                        self.vars.insert(dep, dv);
                    }
                }
            }
        }
        if cur.is_proven_zero() || cur.is_proven_nonzero() {
            let is_zero = cur.is_proven_zero();
            let mut cleared = Vec::new();
            for (pv, (gv, free_when_nz)) in &self.heap_free_guards {
                if gv == name && ((*free_when_nz && is_zero) || (!*free_when_nz && !is_zero)) {
                    cleared.push(pv.clone());
                }
            }
            for pv in cleared {
                if self.get_heap_var(&pv) == HeapState::MaybeFreed {
                    self.heap_vars.remove(&pv);
                }
                self.heap_free_guards.remove(&pv);
            }
        }
    }

    fn refine_field(&mut self, fkey: &str, refine_fn: impl FnOnce(&mut AbstractVal)) {
        if self.is_bottom {
            return;
        }
        let mut cur = self.fields.get(fkey).copied().unwrap_or(AbstractVal::TOP);
        refine_fn(&mut cur);
        cur.reduce();
        if cur.is_bottom() {
            self.is_bottom = true;
            return;
        }
        self.fields.insert(fkey.to_string(), cur);
    }

    fn get_heap_var(&self, v: &str) -> HeapState {
        self.heap_vars.get(v).copied().unwrap_or(HeapState::Live)
    }

    fn get_heap_field(&self, fk: &str) -> HeapState {
        self.heap_fields.get(fk).copied().unwrap_or(HeapState::Live)
    }

    fn set_heap_live(&mut self, key: &str, is_field: bool) {
        if is_field {
            self.heap_fields.remove(key);
        } else {
            self.heap_vars.remove(key);
            self.ptr_alias.remove(key);
            self.ptr_alias.retain(|_, target| target != key);
        }
    }

    fn break_alias_pair(&mut self, a: &str, b: &str) {
        if self.ptr_alias.get(a).map(|s| s.as_str()) == Some(b) {
            self.ptr_alias.remove(a);
        }
        if self.ptr_alias.get(b).map(|s| s.as_str()) == Some(a) {
            self.ptr_alias.remove(b);
        }
    }

    fn mark_heap_freed(&mut self, key: &str, is_field: bool) {
        if is_field {
            self.heap_fields.insert(key.to_string(), HeapState::Freed);
        } else {
            // Collect connected alias group (1-hop both directions)
            let mut group: Vec<String> = vec![key.to_string()];
            if let Some(t) = self.ptr_alias.get(key).cloned() {
                group.push(t);
            }
            let base_set: Vec<String> = group.clone();
            for (k, v) in &self.ptr_alias {
                if base_set.iter().any(|b| b == v || b == k) {
                    if !group.contains(k) { group.push(k.clone()); }
                    if !group.contains(v) { group.push(v.clone()); }
                }
            }
            for g in group {
                self.heap_vars.insert(g, HeapState::Freed);
            }
        }
    }

    fn join_from(&mut self, other: &Self, widen: bool) -> bool {
        if other.is_bottom {
            return false;
        }
        if self.is_bottom {
            *self = other.clone();
            return true;
        }
        let mut changed = false;
        // Octagon Relational Join Synthesis: if `self` has `a >= 1 && b >= 0` and `other` has `b >= 1 && a >= 0`,
        // then `a + b >= 1` holds soundly across both incoming CFG paths (e.g., short-circuited `if (a == 0 && b == 0) return;`).
        let mut synth_sum_lbs: Vec<(String, String, i64)> = Vec::new();
        if !widen && self.vars.len() <= 24 && other.vars.len() <= 24 {
            let mut pos_in_self: Vec<(&str, i64)> = Vec::new();
            let mut pos_in_other: Vec<(&str, i64)> = Vec::new();
            for (k, v1) in &self.vars {
                if let Some(v2) = other.vars.get(k) {
                    if v1.iv.lo >= 1 && v2.iv.lo >= 0 && v2.iv.lo == 0 {
                        pos_in_self.push((k.as_str(), v1.iv.lo));
                    } else if v2.iv.lo >= 1 && v1.iv.lo >= 0 && v1.iv.lo == 0 {
                        pos_in_other.push((k.as_str(), v2.iv.lo));
                    }
                }
            }
            for &(ka, la) in &pos_in_self {
                for &(kb, lb) in &pos_in_other {
                    if ka != kb && synth_sum_lbs.len() < 16 {
                        let key = if ka <= kb {
                            (ka.to_string(), kb.to_string())
                        } else {
                            (kb.to_string(), ka.to_string())
                        };
                        synth_sum_lbs.push((key.0, key.1, la.min(lb)));
                    }
                }
            }
        }

        let mut new_implies = FxHashMap::default();
        let imp_keys: Vec<String> = self.flag_implies.keys().chain(other.flag_implies.keys()).cloned().collect::<FxHashSet<_>>().into_iter().collect();
        for fk in imp_keys {
            match (self.flag_implies.get(&fk), other.flag_implies.get(&fk)) {
                (Some(m1), Some(m2)) => {
                    let mut merged = FxHashMap::default();
                    for (vk, &v1) in m1 {
                        if let Some(&v2) = m2.get(vk) {
                            let j = v1.join(v2);
                            if j.is_proven_nonzero() || j.is_proven_nonnull() {
                                merged.insert(vk.clone(), j);
                            }
                        }
                    }
                    if !merged.is_empty() { new_implies.insert(fk, merged); }
                }
                (Some(m1), None) => {
                    if other.vars.get(&fk).map_or(false, |v| v.is_proven_zero()) {
                        new_implies.insert(fk, m1.clone());
                    } else {
                        let mut merged = FxHashMap::default();
                        for (vk, &v1) in m1 {
                            if let Some(&vo) = other.vars.get(vk) {
                                let j = v1.join(vo);
                                if j.is_proven_nonzero() || j.is_proven_nonnull() {
                                    merged.insert(vk.clone(), j);
                                }
                            }
                        }
                        if !merged.is_empty() { new_implies.insert(fk, merged); }
                    }
                }
                (None, Some(m2)) => {
                    if self.vars.get(&fk).map_or(false, |v| v.is_proven_zero()) {
                        new_implies.insert(fk, m2.clone());
                    } else {
                        let mut merged = FxHashMap::default();
                        for (vk, &v2) in m2 {
                            if let Some(&vs) = self.vars.get(vk) {
                                let j = vs.join(v2);
                                if j.is_proven_nonzero() || j.is_proven_nonnull() {
                                    merged.insert(vk.clone(), j);
                                }
                            }
                        }
                        if !merged.is_empty() { new_implies.insert(fk, merged); }
                    }
                }
                (None, None) => {}
            }
        }
        // Correlated Guard-Pointer Join Synthesis:
        // If `flag == 0` on one incoming path and `flag != 0 && p != NULL` on the other,
        // synthesize `flag != 0 => p != NULL` soundly across the join!
        if !widen && self.vars.len() <= 32 && other.vars.len() <= 32 && new_implies.len() < 12 {
            for (fk, v1) in &self.vars {
                if new_implies.len() >= 12 { break; }
                let Some(v2) = other.vars.get(fk) else { continue; };
                if v1.is_proven_zero() && v2.is_proven_nonzero() {
                    let entry = new_implies.entry(fk.clone()).or_insert_with(FxHashMap::default);
                    for (vk, &vo) in &other.vars {
                        if vk == fk || entry.len() >= 16 { continue; }
                        if vo.is_proven_nonnull() && !self.vars.get(vk).map_or(false, |vs| vs.is_proven_nonnull()) {
                            entry.entry(vk.clone()).or_insert(vo);
                        }
                    }
                    if entry.is_empty() { new_implies.remove(fk); }
                } else if v2.is_proven_zero() && v1.is_proven_nonzero() {
                    let entry = new_implies.entry(fk.clone()).or_insert_with(FxHashMap::default);
                    for (vk, &vs) in &self.vars {
                        if vk == fk || entry.len() >= 16 { continue; }
                        if vs.is_proven_nonnull() && !other.vars.get(vk).map_or(false, |vo| vo.is_proven_nonnull()) {
                            entry.entry(vk.clone()).or_insert(vs);
                        }
                    }
                    if entry.is_empty() { new_implies.remove(fk); }
                }
            }
        }
        if new_implies != self.flag_implies {
            self.flag_implies = new_implies;
            if !widen { changed = true; }
        }
        let mut new_msb = FxHashMap::default();
        for (ek, (bk1, t1)) in &self.var_msb_cond {
            if let Some((bk2, t2)) = other.var_msb_cond.get(ek) {
                if bk1 == bk2 {
                    new_msb.insert(ek.clone(), (bk1.clone(), (*t1).max(*t2)));
                }
            }
        }
        if new_msb != self.var_msb_cond {
            self.var_msb_cond = new_msb;
            if !widen { changed = true; }
        }
        let old_nbs_len = self.nonzero_byte_shifts.len();
        self.nonzero_byte_shifts.retain(|k| other.nonzero_byte_shifts.contains(k));
        if self.nonzero_byte_shifts.len() != old_nbs_len && !widen {
            changed = true;
        }
        let mut new_nzi = FxHashMap::default();
        for (k, deps1) in &self.nonzero_implies {
            if let Some(deps2) = other.nonzero_implies.get(k) {
                let common: Vec<String> = deps1.iter().filter(|d| deps2.contains(d)).cloned().collect();
                if !common.is_empty() {
                    new_nzi.insert(k.clone(), common);
                }
            }
        }
        if new_nzi != self.nonzero_implies {
            self.nonzero_implies = new_nzi;
            if !widen { changed = true; }
        }

        // Vars: keys missing in one side default to TOP
        // Correlated condition-value join synthesis (e.g. `if (q) d = 0; else d = 1;` or ternary CFG join)
        {
            let mut merged_sel: FxHashMap<(String, bool), FxHashMap<String, AbstractVal>> = FxHashMap::default();
            for (k, m1) in &self.select_implies {
                if let Some(m2) = other.select_implies.get(k) {
                    let mut jm = FxHashMap::default();
                    for (tv, &v1) in m1 {
                        if let Some(&v2) = m2.get(tv) {
                            let mv = if widen { v1.widen(v2) } else { v1.join(v2) };
                            if mv != AbstractVal::TOP {
                                jm.insert(tv.clone(), mv);
                            }
                        }
                    }
                    if !jm.is_empty() {
                        merged_sel.insert(k.clone(), jm);
                    }
                }
            }
            if !widen && merged_sel.len() < 16 {
                for (cv, &sv1) in &self.vars {
                    if let Some(&sv2) = other.vars.get(cv) {
                        let (nz_side, z_side) = if sv1.is_proven_nonzero() && sv2.is_proven_zero() {
                            (Some(&self.vars), Some(&other.vars))
                        } else if sv1.is_proven_zero() && sv2.is_proven_nonzero() {
                            (Some(&other.vars), Some(&self.vars))
                        } else {
                            (None, None)
                        };
                        if let (Some(nz_vars), Some(z_vars)) = (nz_side, z_side) {
                            let mut nz_map = FxHashMap::default();
                            let mut z_map = FxHashMap::default();
                            for (tv, &vnz) in nz_vars {
                                if tv == cv { continue; }
                                if let Some(&vz) = z_vars.get(tv) {
                                    if vnz != vz {
                                        if vnz != AbstractVal::TOP { nz_map.insert(tv.clone(), vnz); }
                                        if vz != AbstractVal::TOP { z_map.insert(tv.clone(), vz); }
                                    }
                                }
                            }
                            if !nz_map.is_empty() {
                                merged_sel.entry((cv.clone(), true)).or_insert(nz_map);
                            }
                            if !z_map.is_empty() {
                                merged_sel.entry((cv.clone(), false)).or_insert(z_map);
                            }
                        }
                    }
                }
            }
            if merged_sel != self.select_implies {
                self.select_implies = merged_sel;
                if !widen { changed = true; }
            }
        }
        let all_var_keys: Vec<String> = self
            .vars
            .keys()
            .chain(other.vars.keys())
            .cloned()
            .collect::<FxHashSet<_>>()
            .into_iter()
            .collect();
        for k in all_var_keys {
            let a = self.vars.get(&k).copied().unwrap_or(AbstractVal::TOP);
            let b = other.vars.get(&k).copied().unwrap_or(AbstractVal::TOP);
            let merged = if widen { a.widen(b) } else { a.join(b) };
            if merged != a {
                if merged == AbstractVal::TOP {
                    self.vars.remove(&k);
                } else {
                    self.vars.insert(k, merged);
                }
                changed = true;
            }
        }

        for z in &other.zero_inited_vars {
            if self.zero_inited_vars.insert(z.clone()) && !widen {
                changed = true;
            }
        }

        // Fields
        let all_field_keys: Vec<String> = self
            .fields
            .keys()
            .chain(other.fields.keys())
            .cloned()
            .collect::<FxHashSet<_>>()
            .into_iter()
            .collect();
        for k in all_field_keys {
            let a = self.fields.get(&k).copied().unwrap_or(AbstractVal::TOP);
            let b = other.fields.get(&k).copied().unwrap_or(AbstractVal::TOP);
            let merged = if widen { a.widen(b) } else { a.join(b) };
            if merged != a {
                if merged == AbstractVal::TOP {
                    self.fields.remove(&k);
                } else {
                    self.fields.insert(k, merged);
                }
                changed = true;
            }
        }

        // Relational diffs: keep only constraints present on both sides with max bound
        let prev_diffs_len = self.diffs.len();
        let mut new_diffs = FxHashMap::default();
        for (k, &c1) in &self.diffs {
            if let Some(&c2) = other.diffs.get(k) {
                let mc = if widen && c2 > c1 { continue } else { c1.max(c2) };
                if mc != c1 {
                    changed = true;
                }
                new_diffs.insert(k.clone(), mc);
            }
        }
        if new_diffs.len() != prev_diffs_len {
            changed = true;
        }
        self.diffs = new_diffs;
        self.var_call_rets.retain(|k, v| other.var_call_rets.get(k) == Some(v));

        // Join V2 Symbolic Heap lifetime states (missing = Live)
        let all_hvars: FxHashSet<String> = self
            .heap_vars
            .keys()
            .chain(other.heap_vars.keys())
            .cloned()
            .collect();
        for k in all_hvars {
            let a = self.get_heap_var(&k);
            let b = other.get_heap_var(&k);
            let merged = a.join(b);
            if merged != a {
                if merged == HeapState::Live {
                    self.heap_vars.remove(&k);
                } else {
                    self.heap_vars.insert(k, merged);
                }
                changed = true;
            }
        }
        let all_hfields: FxHashSet<String> = self
            .heap_fields
            .keys()
            .chain(other.heap_fields.keys())
            .cloned()
            .collect();
        for k in all_hfields {
            let a = self.get_heap_field(&k);
            let b = other.get_heap_field(&k);
            let merged = a.join(b);
            if merged != a {
                if merged == HeapState::Live {
                    self.heap_fields.remove(&k);
                } else {
                    self.heap_fields.insert(k, merged);
                }
                changed = true;
            }
        }
        let prev_pa_len = self.ptr_alias.len();
        self.ptr_alias.retain(|k, v| other.ptr_alias.get(k) == Some(v));
        for v in &other.var_nullable_ret {
            if self.var_nullable_ret.insert(v.clone()) { changed = true; }
        }
        self.heap_free_guards.retain(|k, v| other.heap_free_guards.get(k) == Some(v));
        for (k, lst) in &other.freed_under_cond {
            let e = self.freed_under_cond.entry(k.clone()).or_default();
            for item in lst {
                if !e.contains(item) && e.len() < 4 {
                    e.push(item.clone());
                }
            }
        }
        if self.ptr_alias.len() != prev_pa_len && !widen {
            changed = true;
        }
        let prev_pas = self.ptr_alloc_size.len();
        self.ptr_alloc_size.retain(|k, v| other.ptr_alloc_size.get(k) == Some(v));
        self.ptr_alloc_exact_cap.retain(|k, v| other.ptr_alloc_exact_cap.get(k) == Some(v));
        if self.ptr_alloc_size.len() != prev_pas && !widen {
            changed = true;
        }
        let prev_nne = self.nonnull_exprs.len();
        self.nonnull_exprs.retain(|k| other.nonnull_exprs.contains(k));
        if self.nonnull_exprs.len() != prev_nne && !widen {
            changed = true;
        }
        let prev_ac = self.array_caps.len();
        self.array_caps.retain(|k, v| other.array_caps.get(k) == Some(v));
        if self.array_caps.len() != prev_ac && !widen {
            changed = true;
        }
        let mut next_slb: FxHashMap<(String, String), i64> = FxHashMap::default();
        for (k, &c1) in &self.sum_lb {
            if let Some(&c2) = other.sum_lb.get(k) {
                let m = c1.min(c2);
                if m > MIN_B {
                    next_slb.insert(k.clone(), m);
                }
            }
        }
        for (a, b, c) in synth_sum_lbs {
            let e = next_slb.entry((a, b)).or_insert(c);
            if c > *e {
                *e = c;
            }
        }
        if next_slb != self.sum_lb {
            self.sum_lb = next_slb;
            if !widen {
                changed = true;
            }
        }

        changed
    }
}

/// Whole-program bottom-up relational summaries inferred directly from V2 SSA IR.
#[derive(Clone, Debug, Default)]
pub struct V2RelationalSummaries {
    /// `callee -> set of arg indices` guaranteed NonNull when callee returns `0`.
    pub ret_zero_nonnull_outs: FxHashMap<String, FxHashSet<u16>>,
    /// `callee -> set of arg indices` guaranteed NonNull when callee returns `!= 0`.
    pub ret_nonzero_nonnull_outs: FxHashMap<String, FxHashSet<u16>>,
    /// `callee -> set of arg indices` guaranteed UNMODIFIED when callee returns `!= 0`.
    pub ret_nonzero_unchanged_outs: FxHashMap<String, FxHashSet<u16>>,
    /// `callee -> set of arg indices` guaranteed UNMODIFIED when callee returns `0`.
    pub ret_zero_unchanged_outs: FxHashMap<String, FxHashSet<u16>>,
    /// `callee -> joined return AbstractVal` across all reachable return statements.
    pub return_vals: FxHashMap<String, AbstractVal>,
    /// Interprocedural Mod/Ref: `callee -> Some(modified_field_keys)` or `None` (unknown/may modify any field).
    pub fn_mod_fields: FxHashMap<String, Option<FxHashSet<String>>>,
    /// Top-down joined argument values for TU-local `static` functions: `(tu_name, fn_name, param_idx) -> AbstractVal`.
    pub static_param_vals: FxHashMap<(String, String, u16), AbstractVal>,
    /// Whole-program joined interval invariants from all reachable `FieldStore` and global `Store` writes.
    pub field_invariants: FxHashMap<String, AbstractVal>,
    /// Bottom-up V2-inferred noreturn functions (every CFG exit is unreachable / Bottom).
    pub v2_noreturn_fns: FxHashSet<String>,
    /// Bottom-up V2-inferred interprocedural heap ownership transfer: `callee -> arg indices unconditionally freed`.
    pub frees_arg: FxHashMap<String, FxHashSet<u16>>,
    /// Whole-program discovered custom allocator wrappers (direct or via function-pointer struct fields like `hiredisAllocFns.mallocFn`).
    pub alloc_wrappers: FxHashSet<String>,
    /// Function-pointer struct fields initialized to known allocators/deallocators.
    pub alloc_fn_fields: FxHashSet<String>,
    pub free_fn_fields: FxHashSet<String>,
    pub analyzed_fns: FxHashSet<String>,
    /// Conditional frees: callee -> Vec<(freed_arg_idx, cond_arg_idx, free_when_nonzero)>
    pub cond_frees_arg: FxHashMap<String, Vec<(u16, u16, bool)>>,
    /// Guarded scalar parameter summaries: `callee -> { param_idx -> joined AbstractVal when ret != 0 }`.
    pub ret_nonzero_param_vals: FxHashMap<String, FxHashMap<u16, AbstractVal>>,
    /// Guarded scalar parameter summaries: `callee -> { param_idx -> joined AbstractVal when ret == 0 }`.
    pub ret_zero_param_vals: FxHashMap<String, FxHashMap<u16, AbstractVal>>,
    /// Guarded struct/record parameter field summaries: `callee -> { (param_idx, field_suffix) -> joined AbstractVal when ret != 0 }`.
    pub ret_nonzero_param_fields: FxHashMap<String, FxHashMap<(u16, String), AbstractVal>>,
    /// Guarded struct/record parameter field summaries: `callee -> { (param_idx, field_suffix) -> joined AbstractVal when ret == 0 }`.
    pub ret_zero_param_fields: FxHashMap<String, FxHashMap<(u16, String), AbstractVal>>,
    /// Top-down joined struct/record field values passed to TU-local `static` functions: `(tu_name, fn_name, param_idx, field_suffix) -> AbstractVal`.
    pub static_param_field_vals: FxHashMap<(String, String, u16, String), AbstractVal>,
    /// Whole-program joined argument values across all call sites: `(fn_name, param_idx) -> AbstractVal`.
    pub whole_prog_param_vals: FxHashMap<(String, u16), AbstractVal>,
    /// Bottom-up joined struct/record field values returned by value: `callee -> { field_suffix -> AbstractVal }`.
    pub return_field_vals: FxHashMap<String, FxHashMap<String, AbstractVal>>,
    /// Constant 1D integer arrays from `const` global/static initializers: `(tu_name, array_name) -> values`.
    pub const_arrays: FxHashMap<(String, String), Vec<i64>>,
    /// Constant arrays satisfying `0 <= T[i] < 31 && (i >> T[i]) >= 1` for all `i >= 1`.
    pub log2_tables: FxHashSet<(String, String)>,
    /// Struct fields used directly as boolean branch/select conditions (never assumed always-true `[1, 1]` from legacy summaries).
    pub branched_fields: FxHashSet<String>,
}

/// Result of V2 abstract interpretation on a single function.
#[derive(Clone, Debug, Default)]
pub struct V2FunctionVerdicts {
    pub has_ssa_ir: bool,
    pub div_verdicts: FxHashMap<u32, V2Verdict>,
    pub div_narrow_reasons: FxHashMap<u32, String>,
    pub div_zero_evidence: FxHashSet<u32>,
    pub null_verdicts: FxHashMap<u32, V2Verdict>,
    pub uaf_verdicts: FxHashMap<u32, V2Verdict>,
    pub df_verdicts: FxHashMap<u32, V2Verdict>,
    pub oob_verdicts: FxHashMap<u32, V2Verdict>,
    /// Call sites (`cpg_node`) of size-bounded memory/alloc sinks proven upper-bounded by V2 SSA IR.
    pub taint_safe_calls: FxHashSet<u32>,
    /// Call arguments `(cpg_node, arg_idx)` proven non-negative & upper-bounded by V2 SSA IR (1-CFA taint bounds).
    pub taint_bounded_call_args: FxHashSet<(u32, u16)>,
    /// True iff no CFG exit block is reachable (all paths terminate in noreturn/bottom).
    pub all_exits_unreachable: bool,
    /// Variables unconditionally in `HeapState::Freed` across all reachable CFG exits.
    pub freed_vars_at_exit: FxHashSet<String>,
    pub cond_freed_vars_at_exit: Vec<(String, String, bool)>,
    pub nullable_ret_verdicts: FxHashSet<u32>,
}

/// Whole-program V2 SSA IR taint-bounds proofs for IFDS context-sensitive taint analysis.
#[derive(Clone, Debug, Default)]
pub struct V2TaintProofs {
    pub safe_sinks: FxHashSet<u32>,
    pub bounded_call_args: FxHashSet<(u32, u16)>,
}

fn eval_binop(op: u8, a: AbstractVal, b: AbstractVal, is_unsigned: bool) -> AbstractVal {
    if a.is_bottom() || b.is_bottom() {
        return AbstractVal::BOTTOM;
    }
    let mut res = match op {
        x if x == SsaOp::Add as u8 => {
            let lo = a.iv.lo.saturating_add(b.iv.lo).clamp(MIN_B, MAX_B);
            let hi = a.iv.hi.saturating_add(b.iv.hi).clamp(MIN_B, MAX_B);
            let mut r = AbstractVal::from_interval(lo, hi);
            r.lsb_one = r.lsb_one || (a.lsb_one && b.lsb_zero) || (a.lsb_zero && b.lsb_one);
            r.lsb_zero = r.lsb_zero || (a.lsb_one && b.lsb_one) || (a.lsb_zero && b.lsb_zero);
            r
        }
        x if x == SsaOp::Sub as u8 => {
            let lo = a.iv.lo.saturating_sub(b.iv.hi).clamp(MIN_B, MAX_B);
            let hi = a.iv.hi.saturating_sub(b.iv.lo).clamp(MIN_B, MAX_B);
            let mut r = AbstractVal::from_interval(lo, hi);
            r.lsb_one = r.lsb_one || (a.lsb_one && b.lsb_zero) || (a.lsb_zero && b.lsb_one);
            r.lsb_zero = r.lsb_zero || (a.lsb_one && b.lsb_one) || (a.lsb_zero && b.lsb_zero);
            r
        }
        x if x == SsaOp::Mul as u8 => {
            let p1 = a.iv.lo.saturating_mul(b.iv.lo);
            let p2 = a.iv.lo.saturating_mul(b.iv.hi);
            let p3 = a.iv.hi.saturating_mul(b.iv.lo);
            let p4 = a.iv.hi.saturating_mul(b.iv.hi);
            let lo = p1.min(p2).min(p3).min(p4).clamp(MIN_B, MAX_B);
            let hi = p1.max(p2).max(p3).max(p4).clamp(MIN_B, MAX_B);
            let mut r = AbstractVal::from_interval(lo, hi);
            if a.is_proven_nonzero() && b.is_proven_nonzero() {
                r.nonzero = true;
            }
            r.lsb_one = r.lsb_one || (a.lsb_one && b.lsb_one);
            r.lsb_zero = r.lsb_zero || a.lsb_zero || b.lsb_zero;
            r
        }
        x if x == SsaOp::Div as u8 => {
            if b.is_proven_zero() {
                return AbstractVal::TOP;
            }
            if b.iv.lo > 0 && a.iv.lo >= 0 {
                let lo = a.iv.lo / b.iv.hi.max(1);
                let hi = a.iv.hi / b.iv.lo.max(1);
                AbstractVal::from_interval(lo, hi)
            } else if b.iv.hi < 0 && a.iv.hi <= 0 {
                let lo = a.iv.hi / b.iv.lo.min(-1);
                let hi = a.iv.lo / b.iv.hi.min(-1);
                AbstractVal::from_interval(lo.min(hi), lo.max(hi))
            } else if a.iv.lo == a.iv.hi && b.iv.lo == b.iv.hi && b.iv.lo != 0 {
                AbstractVal::from_const(a.iv.lo.saturating_div(b.iv.lo))
            } else {
                if is_unsigned { AbstractVal::unsigned_top() } else { AbstractVal::TOP }
            }
        }
        x if x == SsaOp::Rem as u8 => {
            if b.iv.lo > 0 {
                if a.iv.lo >= 0 {
                    AbstractVal::from_interval(0, b.iv.hi.saturating_sub(1))
                } else {
                    AbstractVal::from_interval(-(b.iv.hi.saturating_sub(1)), b.iv.hi.saturating_sub(1))
                }
            } else {
                if is_unsigned { AbstractVal::unsigned_top() } else { AbstractVal::TOP }
            }
        }
        x if x == SsaOp::BitOr as u8 => {
            let mut r = if is_unsigned || (a.iv.lo >= 0 && b.iv.lo >= 0) {
                AbstractVal::from_interval(a.iv.lo.max(b.iv.lo).max(0), MAX_B)
            } else {
                AbstractVal::TOP
            };
            // `x | k` with any proven non-zero operand is ALWAYS non-zero!
            if a.is_proven_nonzero() || b.is_proven_nonzero() {
                r.nonzero = true;
            }
            r.lsb_one = r.lsb_one || a.lsb_one || b.lsb_one;
            r.lsb_zero = r.lsb_zero || (a.lsb_zero && b.lsb_zero);
            r
        }
        x if x == SsaOp::BitAnd as u8 => {
            let mut r = if b.iv.lo >= 0 && b.iv.hi >= 0 {
                AbstractVal::from_interval(0, b.iv.hi)
            } else if a.iv.lo >= 0 && a.iv.hi >= 0 {
                AbstractVal::from_interval(0, a.iv.hi)
            } else if is_unsigned {
                AbstractVal::unsigned_top()
            } else {
                AbstractVal::TOP
            };
            r.lsb_one = r.lsb_one || (a.lsb_one && b.lsb_one);
            r.lsb_zero = r.lsb_zero || a.lsb_zero || b.lsb_zero;
            r
        }
        x if x == SsaOp::Shl as u8 => {
            let mut r = if a.iv.lo == a.iv.hi && b.iv.lo == b.iv.hi && (0..62).contains(&b.iv.lo) {
                AbstractVal::from_const(a.iv.lo.wrapping_shl(b.iv.lo as u32))
            } else if a.iv.lo >= 1 && b.iv.lo >= 0 && (b.iv.hi <= 62 || is_unsigned) {
                let lo = a.iv.lo.saturating_mul(1i64 << (b.iv.lo.clamp(0, 30) as u32)).clamp(1, MAX_B);
                let mut r = AbstractVal::from_interval(lo, MAX_B);
                r.nonzero = true;
                r
            } else if is_unsigned {
                AbstractVal::unsigned_top()
            } else {
                AbstractVal::TOP
            };
            if b.iv.lo >= 1 {
                r.lsb_zero = true;
            }
            r
        }
        x if x == SsaOp::Shr as u8 => {
            if a.iv.lo >= 0 && b.iv.lo >= 0 && b.iv.hi <= 62 {
                let lo = a.iv.lo >> (b.iv.hi as u32);
                let hi = a.iv.hi >> (b.iv.lo as u32);
                AbstractVal::from_interval(lo, hi)
            } else if is_unsigned {
                AbstractVal::unsigned_top()
            } else {
                AbstractVal::TOP
            }
        }
        x if x == SsaOp::CmpLt as u8 => {
            if a.iv.hi < b.iv.lo { AbstractVal::from_const(1) }
            else if a.iv.lo >= b.iv.hi { AbstractVal::from_const(0) }
            else { AbstractVal::from_interval(0, 1) }
        }
        x if x == SsaOp::CmpLe as u8 => {
            if a.iv.hi <= b.iv.lo { AbstractVal::from_const(1) }
            else if a.iv.lo > b.iv.hi { AbstractVal::from_const(0) }
            else { AbstractVal::from_interval(0, 1) }
        }
        x if x == SsaOp::CmpGt as u8 => {
            if a.iv.lo > b.iv.hi { AbstractVal::from_const(1) }
            else if a.iv.hi <= b.iv.lo { AbstractVal::from_const(0) }
            else { AbstractVal::from_interval(0, 1) }
        }
        x if x == SsaOp::CmpGe as u8 => {
            if a.iv.lo >= b.iv.hi { AbstractVal::from_const(1) }
            else if a.iv.hi < b.iv.lo { AbstractVal::from_const(0) }
            else { AbstractVal::from_interval(0, 1) }
        }
        x if x == SsaOp::CmpEq as u8 => {
            if a.iv.lo == a.iv.hi && b.iv.lo == b.iv.hi {
                AbstractVal::from_const(if a.iv.lo == b.iv.lo { 1 } else { 0 })
            } else if a.iv.hi < b.iv.lo || b.iv.hi < a.iv.lo
                || (a.is_proven_nonzero() && b.is_proven_zero())
                || (b.is_proven_nonzero() && a.is_proven_zero())
            {
                AbstractVal::from_const(0)
            } else {
                AbstractVal::from_interval(0, 1)
            }
        }
        x if x == SsaOp::CmpNe as u8 => {
            if a.iv.lo == a.iv.hi && b.iv.lo == b.iv.hi {
                AbstractVal::from_const(if a.iv.lo != b.iv.lo { 1 } else { 0 })
            } else if a.iv.hi < b.iv.lo || b.iv.hi < a.iv.lo
                || (a.is_proven_nonzero() && b.is_proven_zero())
                || (b.is_proven_nonzero() && a.is_proven_zero())
            {
                AbstractVal::from_const(1)
            } else {
                AbstractVal::from_interval(0, 1)
            }
        }
        _ => if is_unsigned { AbstractVal::unsigned_top() } else { AbstractVal::TOP },
    };
    if is_unsigned && res.iv.lo < 0 {
        res.iv.lo = 0;
    }
    res.reduce();
    res
}

fn invert_cmp_op(op: u8) -> u8 {
    match op {
        x if x == SsaOp::CmpLt as u8 => SsaOp::CmpGe as u8,
        x if x == SsaOp::CmpLe as u8 => SsaOp::CmpGt as u8,
        x if x == SsaOp::CmpGt as u8 => SsaOp::CmpLe as u8,
        x if x == SsaOp::CmpGe as u8 => SsaOp::CmpLt as u8,
        x if x == SsaOp::CmpEq as u8 => SsaOp::CmpNe as u8,
        x if x == SsaOp::CmpNe as u8 => SsaOp::CmpEq as u8,
        _ => op,
    }
}

fn origin_key(origin: &ValOrigin) -> Option<String> {
    match origin {
        ValOrigin::Var(v) | ValOrigin::CallRet { var: Some(v), .. } => Some(v.clone()),
        ValOrigin::Field { base_var, field_key } => {
            if let Some(b) = base_var {
                Some(format!("{b}::{field_key}"))
            } else {
                Some(field_key.clone())
            }
        }
        _ => None,
    }
}

fn refine_origin_with_val(state: &mut AbstractState, origin: &ValOrigin, f: impl FnOnce(&mut AbstractVal)) {
    match origin {
        ValOrigin::Var(v) | ValOrigin::CallRet { var: Some(v), .. } => {
            state.refine_var(v, f);
        }
        ValOrigin::Field { base_var, field_key } => {
            let key = if let Some(b) = base_var {
                format!("{b}::{field_key}")
            } else {
                field_key.clone()
            };
            state.refine_field(&key, f);
        }
        _ => {}
    }
}

/// Refines `state` assuming SSA value `cond_val` is truthy (`is_true == true`) or falsy (`is_true == false`).
fn apply_call_ret_summaries(
    state: &mut AbstractState,
    rel_summaries: &V2RelationalSummaries,
    callee: &str,
    out_args: &[(u16, String, Option<AbstractVal>, bool)],
    ret_nonzero: bool,
) {
    let (nonnull_outs, unchanged_outs, param_vals, param_fields) = if ret_nonzero {
        (
            rel_summaries.ret_nonzero_nonnull_outs.get(callee),
            rel_summaries.ret_nonzero_unchanged_outs.get(callee),
            rel_summaries.ret_nonzero_param_vals.get(callee),
            rel_summaries.ret_nonzero_param_fields.get(callee),
        )
    } else {
        (
            rel_summaries.ret_zero_nonnull_outs.get(callee),
            rel_summaries.ret_zero_unchanged_outs.get(callee),
            rel_summaries.ret_zero_param_vals.get(callee),
            rel_summaries.ret_zero_param_fields.get(callee),
        )
    };
    if let Some(nonnull_idx) = nonnull_outs {
        for (idx, var_name, _, _) in out_args {
            if nonnull_idx.contains(idx) {
                state.set_var(var_name, AbstractVal::nonnull_ptr());
            }
        }
    }
    if let Some(unchanged_idx) = unchanged_outs {
        for (idx, var_name, prev_val, _) in out_args {
            if unchanged_idx.contains(idx) {
                if let Some(pv) = prev_val {
                    state.set_var(var_name, *pv);
                }
            }
        }
    }
    if let Some(pvals) = param_vals {
        for (idx, var_name, _, is_addrof) in out_args {
            if *is_addrof { continue; }
            if let Some(&pv) = pvals.get(idx) {
                state.refine_var(var_name, |av| {
                    if pv.iv.lo > av.iv.lo { av.iv.lo = pv.iv.lo; }
                    if pv.iv.hi < av.iv.hi { av.iv.hi = pv.iv.hi; }
                    if pv.nonzero { av.nonzero = true; }
                    if pv.ptr == PtrNullness::NonNull && matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                        av.ptr = PtrNullness::NonNull;
                    }
                });
            }
        }
    }
    if let Some(pfields) = param_fields {
        let mod_fields = rel_summaries.fn_mod_fields.get(callee).and_then(|o| o.as_ref());
        for (idx, var_name, _, is_addrof) in out_args {
            for ((pidx, fsuffix), &fv) in pfields {
                if pidx == idx {
                    if !*is_addrof && mod_fields.is_some_and(|m| m.contains(fsuffix)) {
                        continue;
                    }
                    let fkey = format!("{var_name}::{fsuffix}");
                    state.refine_field(&fkey, |av| {
                        if fv.iv.lo > av.iv.lo { av.iv.lo = fv.iv.lo; }
                        if fv.iv.hi < av.iv.hi { av.iv.hi = fv.iv.hi; }
                        if fv.nonzero { av.nonzero = true; }
                        if fv.ptr == PtrNullness::NonNull && matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                            av.ptr = PtrNullness::NonNull;
                        }
                    });
                }
            }
        }
    }
}

fn refine_branch(
    state: &mut AbstractState,
    cond_val: u32,
    is_true: bool,
    rel_summaries: &V2RelationalSummaries,
    depth: u8,
) {
    if state.is_bottom || cond_val == SYM_NONE || depth > 8 {
        return;
    }
    let cv = state.get_val(cond_val);
    if is_true && cv.is_proven_zero() {
        state.is_bottom = true;
        return;
    }
    if !is_true && cv.is_proven_nonzero() {
        state.is_bottom = true;
        return;
    }
    if is_true {
        if let Some((bk, sc)) = state.val_byte_mask.get(&cond_val).cloned() {
            state.nonzero_byte_shifts.insert((bk, sc));
        }
        if let Some(deps) = state.val_nonzero_implies.get(&cond_val).cloned() {
            for dep in deps {
                state.refine_var(&dep, |av| {
                    av.nonzero = true;
                    if av.iv.lo == 0 { av.iv.lo = 1; }
                });
            }
        }
    }
    if let Some(v) = state.vals.get_mut(&cond_val) {
        if is_true {
            v.nonzero = true;
            if matches!(v.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                v.ptr = PtrNullness::NonNull;
            }
        } else {
            v.iv = Interval { lo: 0, hi: 0 };
            v.nonzero = false;
            v.ptr = PtrNullness::Null;
        }
        v.reduce();
    }

    let origin = state.origins.get(&cond_val).cloned();
    match origin {
        Some(ValOrigin::LogNot(inner)) => {
            refine_branch(state, inner, !is_true, rel_summaries, depth + 1);
        }
        Some(ValOrigin::LogAnd(lhs, rhs)) => {
            if is_true {
                refine_branch(state, lhs, true, rel_summaries, depth + 1);
                refine_branch(state, rhs, true, rel_summaries, depth + 1);
            } else {
                // Octagon disjunctive zero-guard: `!(a == 0 && b == 0)` with `a >= 0 && b >= 0` => `a + b >= 1`
                let extract_zero_check = |vid: u32| -> Option<(String, AbstractVal)> {
                    match state.origins.get(&vid)? {
                        ValOrigin::Cmp { op, lhs: cl, rhs: cr } if *op == SsaOp::CmpEq as u8 => {
                            let lv = state.get_val(*cl);
                            let rv = state.get_val(*cr);
                            if rv.is_proven_zero() {
                                Some((state.origins.get(cl).and_then(origin_key)?, lv))
                            } else if lv.is_proven_zero() {
                                Some((state.origins.get(cr).and_then(origin_key)?, rv))
                            } else {
                                None
                            }
                        }
                        ValOrigin::LogNot(inner) => {
                            let iv = state.get_val(*inner);
                            Some((state.origins.get(inner).and_then(origin_key)?, iv))
                        }
                        _ => None,
                    }
                };
                if let (Some((ka, va)), Some((kb, vb))) = (extract_zero_check(lhs), extract_zero_check(rhs)) {
                    if va.iv.lo >= 0 && vb.iv.lo >= 0 {
                        state.add_sum_lb(&ka, &kb, 1);
                    }
                }
            }
        }
        Some(ValOrigin::LogOr(lhs, rhs)) => {
            if !is_true {
                refine_branch(state, lhs, false, rel_summaries, depth + 1);
                refine_branch(state, rhs, false, rel_summaries, depth + 1);
            } else {
                // Octagon disjunctive positive-guard: `(a > 0 || b > 0)` or `(a != 0 || b != 0)` with `a >= 0 && b >= 0` => `a + b >= 1`
                let extract_pos_check = |vid: u32| -> Option<(String, AbstractVal)> {
                    match state.origins.get(&vid)? {
                        ValOrigin::Cmp { op, lhs: cl, rhs: cr }
                            if *op == SsaOp::CmpGt as u8 || *op == SsaOp::CmpNe as u8 =>
                        {
                            let lv = state.get_val(*cl);
                            let rv = state.get_val(*cr);
                            if rv.is_proven_zero() {
                                Some((state.origins.get(cl).and_then(origin_key)?, lv))
                            } else {
                                None
                            }
                        }
                        ValOrigin::Var(v) => Some((v.clone(), state.get_val(vid))),
                        _ => None,
                    }
                };
                if let (Some((ka, va)), Some((kb, vb))) = (extract_pos_check(lhs), extract_pos_check(rhs)) {
                    if va.iv.lo >= 0 && vb.iv.lo >= 0 {
                        state.add_sum_lb(&ka, &kb, 1);
                    }
                }
            }
        }
        Some(ValOrigin::EmptyCall(recv)) => {
            let fkey = format!("{recv}::size");
            if is_true {
                state.fields.insert(fkey, AbstractVal::from_const(0));
            } else {
                let mut av = state.fields.get(&fkey).copied().unwrap_or(AbstractVal::unsigned_top());
                av.iv.lo = av.iv.lo.max(1);
                av.nonzero = true;
                av.reduce();
                state.fields.insert(fkey, av);
            }
        }
        Some(ValOrigin::Var(v)) => {
            if is_true {
                state.refine_var(&v, |av| {
                    av.nonzero = true;
                    if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                        av.ptr = PtrNullness::NonNull;
                    }
                });
                if let Some(imps) = state.flag_implies.get(&v).cloned() {
                    for (tv, tval) in imps {
                        state.refine_var(&tv, |av| {
                            if tval.iv.lo > av.iv.lo { av.iv.lo = tval.iv.lo; }
                            if tval.iv.hi < av.iv.hi { av.iv.hi = tval.iv.hi; }
                            if tval.nonzero { av.nonzero = true; }
                            if tval.ptr == PtrNullness::NonNull && matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                av.ptr = PtrNullness::NonNull;
                            }
                        });
                    }
                }
                if let Some(imps) = state.select_implies.get(&(v.clone(), true)).cloned() {
                    for (tv, tval) in imps {
                        state.refine_var(&tv, |av| {
                            if tval.iv.lo > av.iv.lo { av.iv.lo = tval.iv.lo; }
                            if tval.iv.hi < av.iv.hi { av.iv.hi = tval.iv.hi; }
                            if tval.nonzero { av.nonzero = true; }
                            if tval.is_proven_zero() {
                                av.iv = Interval { lo: 0, hi: 0 };
                                av.nonzero = false;
                            }
                        });
                    }
                }
            } else {
                state.refine_var(&v, |av| {
                    av.iv = Interval { lo: 0, hi: 0 };
                    av.nonzero = false;
                    av.ptr = PtrNullness::Null;
                });
                if let Some(imps) = state.select_implies.get(&(v.clone(), false)).cloned() {
                    for (tv, tval) in imps {
                        state.refine_var(&tv, |av| {
                            if tval.iv.lo > av.iv.lo { av.iv.lo = tval.iv.lo; }
                            if tval.iv.hi < av.iv.hi { av.iv.hi = tval.iv.hi; }
                            if tval.nonzero { av.nonzero = true; }
                            if tval.is_proven_zero() {
                                av.iv = Interval { lo: 0, hi: 0 };
                                av.nonzero = false;
                            }
                        });
                    }
                }
            }
        }
        Some(ValOrigin::Field { base_var, field_key }) => {
            let key = if let Some(b) = base_var {
                format!("{b}::{field_key}")
            } else {
                field_key
            };
            if is_true {
                state.refine_field(&key, |av| {
                    av.nonzero = true;
                    if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                        av.ptr = PtrNullness::NonNull;
                    }
                });
            } else {
                state.refine_field(&key, |av| {
                    av.iv = Interval { lo: 0, hi: 0 };
                    av.nonzero = false;
                    av.ptr = PtrNullness::Null;
                });
            }
        }
        Some(ValOrigin::CallRet { callee, out_args, var }) => {
            apply_call_ret_summaries(state, rel_summaries, &callee, &out_args, is_true);
            if let Some(v) = var {
                if is_true {
                    state.refine_var(&v, |av| {
                        av.nonzero = true;
                        if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                            av.ptr = PtrNullness::NonNull;
                        }
                    });
                    if let Some(imps) = state.flag_implies.get(&v).cloned() {
                        for (tv, tval) in imps {
                            state.refine_var(&tv, |av| {
                                if tval.iv.lo > av.iv.lo { av.iv.lo = tval.iv.lo; }
                                if tval.iv.hi < av.iv.hi { av.iv.hi = tval.iv.hi; }
                                if tval.nonzero { av.nonzero = true; }
                                if tval.ptr == PtrNullness::NonNull && matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                    av.ptr = PtrNullness::NonNull;
                                }
                            });
                        }
                    }
                } else {
                    state.refine_var(&v, |av| {
                        av.iv = Interval { lo: 0, hi: 0 };
                        av.nonzero = false;
                        av.ptr = PtrNullness::Null;
                    });
                }
            }
        }
        Some(ValOrigin::Cmp { op, lhs, rhs }) => {
            let eff_op = if is_true { op } else { invert_cmp_op(op) };
            let lv = state.get_val(lhs);
            if let Some(ValOrigin::Sum(sa, sb)) = state.origins.get(&lhs).cloned() {
                let rv = state.get_val(rhs);
                if rv.iv.lo == rv.iv.hi && rv.iv.lo > MIN_B && rv.iv.hi < MAX_B {
                    let c = rv.iv.lo;
                    if let (Some(ka), Some(kb)) = (
                        state.origins.get(&sa).and_then(origin_key),
                        state.origins.get(&sb).and_then(origin_key),
                    ) {
                        let va = state.get_val(sa);
                        let vb = state.get_val(sb);
                        if eff_op == SsaOp::CmpGt as u8 {
                            state.add_sum_lb(&ka, &kb, c.saturating_add(1));
                        } else if eff_op == SsaOp::CmpGe as u8 {
                            state.add_sum_lb(&ka, &kb, c);
                        } else if eff_op == SsaOp::CmpNe as u8 && c == 0 && va.iv.lo >= 0 && vb.iv.lo >= 0 {
                            state.add_sum_lb(&ka, &kb, 1);
                        }
                    }
                    // Sound wrap-around nonzero guard: e.g. `!((uint)x + 1u <= 1u)` => `(uint)x + 1u > 1u` => `x != 0`.
                    // Works in both signed and 2's-complement unsigned arithmetic because x==0 gives k_add <= c (contradicting > c).
                    let va = state.get_val(sa);
                    let vb = state.get_val(sb);
                    let check_const_add_nonzero = |state: &mut AbstractState, x_val: u32, k_val: AbstractVal| {
                        if k_val.iv.lo == k_val.iv.hi && k_val.iv.lo >= 0 && k_val.iv.hi < MAX_B {
                            let k_add = k_val.iv.lo;
                            let excludes_zero = (eff_op == SsaOp::CmpGt as u8 && k_add <= c)
                                || (eff_op == SsaOp::CmpGe as u8 && k_add < c);
                            if excludes_zero {
                                if let Some(orig_x) = state.origins.get(&x_val).cloned() {
                                    refine_origin_with_val(state, &orig_x, |av| {
                                        av.nonzero = true;
                                        av.reduce();
                                    });
                                }
                            }
                        }
                    };
                    check_const_add_nonzero(state, sa, vb);
                    check_const_add_nonzero(state, sb, va);
                }
            }
            let rv = state.get_val(rhs);
            let l_orig = state.origins.get(&lhs).cloned();
            let r_orig = state.origins.get(&rhs).cloned();

            // Unwrap `(cond) != 0` / `(cond) == 0` (common in `likely`/`unlikely`/`__builtin_expect` macros)
            if rv.is_proven_zero() && (eff_op == SsaOp::CmpEq as u8 || eff_op == SsaOp::CmpNe as u8) {
                if matches!(
                    l_orig,
                    Some(ValOrigin::Cmp { .. } | ValOrigin::LogNot(_) | ValOrigin::LogAnd(_, _) | ValOrigin::LogOr(_, _) | ValOrigin::EmptyCall(_))
                ) {
                    refine_branch(state, lhs, eff_op == SsaOp::CmpNe as u8, rel_summaries, depth + 1);
                    if state.is_bottom { return; }
                }
            }
            if lv.is_proven_zero() && (eff_op == SsaOp::CmpEq as u8 || eff_op == SsaOp::CmpNe as u8) {
                if matches!(
                    r_orig,
                    Some(ValOrigin::Cmp { .. } | ValOrigin::LogNot(_) | ValOrigin::LogAnd(_, _) | ValOrigin::LogOr(_, _) | ValOrigin::EmptyCall(_))
                ) {
                    refine_branch(state, rhs, eff_op == SsaOp::CmpNe as u8, rel_summaries, depth + 1);
                    if state.is_bottom { return; }
                }
            }

            // Check correlated call return comparison: `ret == 0` or `ret != 0` or `ret > 0` or `ret < 0`
            if let Some(ValOrigin::CallRet { callee, out_args, .. }) = &l_orig {
                if rv.is_proven_zero() {
                    if eff_op == SsaOp::CmpEq as u8 {
                        apply_call_ret_summaries(state, rel_summaries, callee, out_args, false);
                    } else if eff_op == SsaOp::CmpNe as u8 || eff_op == SsaOp::CmpGt as u8 || eff_op == SsaOp::CmpLt as u8 {
                        apply_call_ret_summaries(state, rel_summaries, callee, out_args, true);
                    }
                }
            }

            // Refine unnamed LHS SSA temporary directly (enables `MAX(expr, 1)` & `MIN(expr, k)`)
            if let Some(av) = state.vals.get_mut(&lhs) {
                match eff_op {
                    x if x == SsaOp::CmpLt as u8 => av.iv.hi = av.iv.hi.min(rv.iv.hi.saturating_sub(1)),
                    x if x == SsaOp::CmpLe as u8 => av.iv.hi = av.iv.hi.min(rv.iv.hi),
                    x if x == SsaOp::CmpGt as u8 => av.iv.lo = av.iv.lo.max(rv.iv.lo.saturating_add(1)),
                    x if x == SsaOp::CmpGe as u8 => av.iv.lo = av.iv.lo.max(rv.iv.lo),
                    x if x == SsaOp::CmpEq as u8 => {
                        av.iv.lo = av.iv.lo.max(rv.iv.lo);
                        av.iv.hi = av.iv.hi.min(rv.iv.hi);
                        if rv.is_proven_zero() { av.ptr = PtrNullness::Null; av.nonzero = false; }
                        else if rv.is_proven_nonzero() { av.nonzero = true; }
                    }
                    x if x == SsaOp::CmpNe as u8 => {
                        if rv.is_proven_zero() {
                            av.nonzero = true;
                            if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) { av.ptr = PtrNullness::NonNull; }
                        }
                    }
                    _ => {}
                }
                av.reduce();
                if av.is_bottom() { state.is_bottom = true; return; }
            }
            // Refine unnamed RHS SSA temporary directly
            if let Some(av) = state.vals.get_mut(&rhs) {
                match eff_op {
                    x if x == SsaOp::CmpLt as u8 => av.iv.lo = av.iv.lo.max(lv.iv.lo.saturating_add(1)),
                    x if x == SsaOp::CmpLe as u8 => av.iv.lo = av.iv.lo.max(lv.iv.lo),
                    x if x == SsaOp::CmpGt as u8 => av.iv.hi = av.iv.hi.min(lv.iv.hi.saturating_sub(1)),
                    x if x == SsaOp::CmpGe as u8 => av.iv.hi = av.iv.hi.min(lv.iv.hi),
                    x if x == SsaOp::CmpEq as u8 => {
                        av.iv.lo = av.iv.lo.max(lv.iv.lo);
                        av.iv.hi = av.iv.hi.min(lv.iv.hi);
                        if lv.is_proven_zero() { av.ptr = PtrNullness::Null; av.nonzero = false; }
                        else if lv.is_proven_nonzero() { av.nonzero = true; }
                    }
                    x if x == SsaOp::CmpNe as u8 => {
                        if lv.is_proven_zero() {
                            av.nonzero = true;
                            if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) { av.ptr = PtrNullness::NonNull; }
                        }
                    }
                    _ => {}
                }
                av.reduce();
                if av.is_bottom() { state.is_bottom = true; return; }
            }

            // Refine LHS against RHS interval
            if let Some(lo) = &l_orig {
                match eff_op {
                    x if x == SsaOp::CmpLt as u8 => {
                        let bound = rv.iv.hi.saturating_sub(1);
                        refine_origin_with_val(state, lo, |av| av.iv.hi = av.iv.hi.min(bound));
                    }
                    x if x == SsaOp::CmpLe as u8 => {
                        let bound = rv.iv.hi;
                        refine_origin_with_val(state, lo, |av| av.iv.hi = av.iv.hi.min(bound));
                    }
                    x if x == SsaOp::CmpGt as u8 => {
                        let bound = rv.iv.lo.saturating_add(1);
                        refine_origin_with_val(state, lo, |av| av.iv.lo = av.iv.lo.max(bound));
                    }
                    x if x == SsaOp::CmpGe as u8 => {
                        let bound = rv.iv.lo;
                        refine_origin_with_val(state, lo, |av| av.iv.lo = av.iv.lo.max(bound));
                    }
                    x if x == SsaOp::CmpEq as u8 => {
                        refine_origin_with_val(state, lo, |av| {
                            av.iv.lo = av.iv.lo.max(rv.iv.lo);
                            av.iv.hi = av.iv.hi.min(rv.iv.hi);
                            if rv.is_proven_zero() {
                                av.ptr = PtrNullness::Null;
                                av.nonzero = false;
                            } else if rv.is_proven_nonzero() {
                                av.nonzero = true;
                            }
                        });
                        if let Some(fk) = origin_key(lo) {
                            if rv.is_proven_zero() {
                                if let Some(imps) = state.select_implies.get(&(fk.clone(), false)).cloned() {
                                    for (tv, tval) in imps {
                                        state.refine_var(&tv, |av| {
                                            if tval.iv.lo > av.iv.lo { av.iv.lo = tval.iv.lo; }
                                            if tval.iv.hi < av.iv.hi { av.iv.hi = tval.iv.hi; }
                                            if tval.nonzero { av.nonzero = true; }
                                            if tval.is_proven_zero() { av.iv = Interval { lo: 0, hi: 0 }; av.nonzero = false; }
                                        });
                                    }
                                }
                            }
                            if rv.iv.lo == rv.iv.hi {
                                let k = rv.iv.lo;
                                let peers: Vec<(String, i64)> = state.diffs.iter().filter_map(|((da, db), &c1)| {
                                    if db == &fk && state.diffs.get(&(fk.clone(), da.clone())).copied() == Some(c1.saturating_neg()) {
                                        Some((da.clone(), c1))
                                    } else {
                                        None
                                    }
                                }).collect();
                                for (other, c1) in peers {
                                    let val = k.saturating_add(c1);
                                    state.refine_var(&other, |av| {
                                        av.iv.lo = av.iv.lo.max(val);
                                        av.iv.hi = av.iv.hi.min(val);
                                        if val == 0 { av.nonzero = false; } else { av.nonzero = true; }
                                    });
                                }
                            }
                        }
                    }
                    x if x == SsaOp::CmpNe as u8 => {
                        if rv.is_proven_zero() {
                            refine_origin_with_val(state, lo, |av| {
                                av.nonzero = true;
                                if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                    av.ptr = PtrNullness::NonNull;
                                }
                            });
                            if let Some(fk) = origin_key(lo) {
                                if let Some(imps) = state.flag_implies.get(&fk).cloned() {
                                    for (tv, tval) in imps {
                                        state.refine_var(&tv, |av| {
                                            if tval.iv.lo > av.iv.lo { av.iv.lo = tval.iv.lo; }
                                            if tval.iv.hi < av.iv.hi { av.iv.hi = tval.iv.hi; }
                                            if tval.nonzero { av.nonzero = true; }
                                            if tval.ptr == PtrNullness::NonNull && matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                                av.ptr = PtrNullness::NonNull;
                                            }
                                        });
                                    }
                                }
                                if let Some(imps) = state.select_implies.get(&(fk.clone(), true)).cloned() {
                                    for (tv, tval) in imps {
                                        state.refine_var(&tv, |av| {
                                            if tval.iv.lo > av.iv.lo { av.iv.lo = tval.iv.lo; }
                                            if tval.iv.hi < av.iv.hi { av.iv.hi = tval.iv.hi; }
                                            if tval.nonzero { av.nonzero = true; }
                                            if tval.is_proven_zero() { av.iv = Interval { lo: 0, hi: 0 }; av.nonzero = false; }
                                        });
                                    }
                                }
                            }
                        }
                        if rv.iv.lo == rv.iv.hi {
                            let k = rv.iv.lo;
                            refine_origin_with_val(state, lo, |av| {
                                if av.iv.lo == k { av.iv.lo = k.saturating_add(1); }
                                if av.iv.hi == k { av.iv.hi = k.saturating_sub(1); }
                            });
                            if let Some(fk) = origin_key(lo) {
                                let peers: Vec<(String, i64)> = state.diffs.iter().filter_map(|((da, db), &c1)| {
                                    if db == &fk && state.diffs.get(&(fk.clone(), da.clone())).copied() == Some(c1.saturating_neg()) {
                                        Some((da.clone(), c1))
                                    } else {
                                        None
                                    }
                                }).collect();
                                for (other, c1) in peers {
                                    let excl = k.saturating_add(c1);
                                    state.refine_var(&other, |av| {
                                        if excl == 0 { av.nonzero = true; }
                                        if av.iv.lo == excl { av.iv.lo = excl.saturating_add(1); }
                                        if av.iv.hi == excl { av.iv.hi = excl.saturating_sub(1); }
                                    });
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }

            // Refine RHS against LHS interval (symmetric)
            if let Some(ro) = &r_orig {
                match eff_op {
                    x if x == SsaOp::CmpLt as u8 => {
                        let bound = lv.iv.lo.saturating_add(1);
                        refine_origin_with_val(state, ro, |av| av.iv.lo = av.iv.lo.max(bound));
                    }
                    x if x == SsaOp::CmpLe as u8 => {
                        let bound = lv.iv.lo;
                        refine_origin_with_val(state, ro, |av| av.iv.lo = av.iv.lo.max(bound));
                    }
                    x if x == SsaOp::CmpGt as u8 => {
                        let bound = lv.iv.hi.saturating_sub(1);
                        refine_origin_with_val(state, ro, |av| av.iv.hi = av.iv.hi.min(bound));
                    }
                    x if x == SsaOp::CmpGe as u8 => {
                        let bound = lv.iv.hi;
                        refine_origin_with_val(state, ro, |av| av.iv.hi = av.iv.hi.min(bound));
                    }
                    x if x == SsaOp::CmpEq as u8 => {
                        refine_origin_with_val(state, ro, |av| {
                            av.iv.lo = av.iv.lo.max(lv.iv.lo);
                            av.iv.hi = av.iv.hi.min(lv.iv.hi);
                            if lv.is_proven_zero() {
                                av.ptr = PtrNullness::Null;
                                av.nonzero = false;
                            } else if lv.is_proven_nonzero() {
                                av.nonzero = true;
                            }
                        });
                    }
                    x if x == SsaOp::CmpNe as u8 => {
                        if lv.is_proven_zero() {
                            refine_origin_with_val(state, ro, |av| {
                                av.nonzero = true;
                                if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                    av.ptr = PtrNullness::NonNull;
                                }
                            });
                        }
                    }
                    _ => {}
                }
            }

            // Record relational difference constraint between any two named variables or fields!
            if let (Some(lv_name), Some(rv_name)) = (
                l_orig.as_ref().and_then(origin_key),
                r_orig.as_ref().and_then(origin_key),
            ) {
                if lv_name != rv_name {
                    match eff_op {
                        x if x == SsaOp::CmpLt as u8 => state.add_diff(&lv_name, &rv_name, -1),
                        x if x == SsaOp::CmpLe as u8 => state.add_diff(&lv_name, &rv_name, 0),
                        x if x == SsaOp::CmpGt as u8 => state.add_diff(&rv_name, &lv_name, -1),
                        x if x == SsaOp::CmpGe as u8 => state.add_diff(&rv_name, &lv_name, 0),
                        x if x == SsaOp::CmpEq as u8 => {
                            state.add_diff(&lv_name, &rv_name, 0);
                            state.add_diff(&rv_name, &lv_name, 0);
                        }
                        x if x == SsaOp::CmpNe as u8 => {
                            state.break_alias_pair(&lv_name, &rv_name);
                        }
                        _ => {}
                    }
                }
            }
        }
        _ => {}
    }
}

/// Lightweight 1-CFA on-demand callee specialization context within a TU shard.
struct OneCfaCtx<'a> {
    fn_name_to_id: &'a FxHashMap<String, u32>,
    fn_blocks: &'a FxHashMap<u32, Vec<&'a SsaBlockMeta>>,
    fn_edges: &'a FxHashMap<u32, Vec<&'a SsaEdgeMeta>>,
    cache: FxHashMap<(u32, Vec<(u16, i64, i64, bool, u8)>), AbstractVal>,
    depth: u8,
}

fn ptr_tag(p: PtrNullness) -> u8 {
    match p {
        PtrNullness::Bottom => 0,
        PtrNullness::Null => 1,
        PtrNullness::NonNull => 2,
        PtrNullness::MaybeNull => 3,
        PtrNullness::Top => 4,
    }
}

fn step_block(
    shard: &TuShard,
    insts: &[SsaInstMeta],
    state: &mut AbstractState,
    summaries: Option<&FunctionSummaries>,
    rel_summaries: &V2RelationalSummaries,
    record_verdicts: bool,
    div_verdicts: &mut FxHashMap<u32, V2Verdict>,
    null_verdicts: &mut FxHashMap<u32, V2Verdict>,
    uaf_verdicts: &mut FxHashMap<u32, V2Verdict>,
    df_verdicts: &mut FxHashMap<u32, V2Verdict>,
    oob_verdicts: &mut FxHashMap<u32, V2Verdict>,
    nullable_ret_verdicts: &mut FxHashSet<u32>,
    taint_safe_calls: &mut FxHashSet<u32>,
    taint_bounded_call_args: &mut FxHashSet<(u32, u16)>,
    param_overrides: Option<&FxHashMap<u16, AbstractVal>>,
    mut cfa_ctx: Option<&mut OneCfaCtx<'_>>,
    return_states: Option<&mut Vec<(AbstractVal, FxHashMap<String, AbstractVal>)>>,
    mut call_arg_collector: Option<&mut FxHashMap<(String, u16), AbstractVal>>,
    mut call_arg_field_collector: Option<&mut FxHashMap<(String, u16, String), AbstractVal>>,
    mut field_write_collector: Option<&mut FxHashMap<String, AbstractVal>>,
    mut div_narrow_reasons: Option<&mut FxHashMap<u32, String>>,
    mut div_zero_evidence: Option<&mut FxHashSet<u32>>,
) -> Option<(u8, u32)> {
    let mut term_cond: Option<(u8, u32)> = None;
    let mut return_states = return_states;

    for (inst_idx, inst) in insts.iter().enumerate() {
        if state.is_bottom {
            break;
        }
        let op = inst.op;
        let is_unsigned = (inst.flags & SsaFlags::IS_UNSIGNED) != 0;
        let is_ptr = (inst.flags & SsaFlags::IS_POINTER) != 0;
        let sym = if inst.sym_id != SYM_NONE {
            shard.symbol_str(inst.sym_id)
        } else {
            ""
        };

        match op {
            x if x == SsaOp::ConstInt as u8 => {
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, AbstractVal::from_const(inst.const_val));
                    state.expr_keys.insert(inst.dst_val, format!("c:{}", inst.const_val));
                }
            }
            x if x == SsaOp::ConstNull as u8 => {
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, AbstractVal::null_ptr());
                }
            }
            x if x == SsaOp::Sizeof as u8 => {
                if inst.dst_val != SYM_NONE {
                    let c = if inst.const_val > 0 { inst.const_val } else { 1 };
                    state.vals.insert(inst.dst_val, AbstractVal::from_const(c));
                    state.val_is_sizeof.insert(inst.dst_val);
                }
            }
            x if x == SsaOp::Alloca as u8 || x == SsaOp::AddrOf as u8 => {
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, AbstractVal::nonnull_ptr());
                    if x == SsaOp::Alloca as u8 && inst.const_val > 0 {
                        state.val_array_cap.insert(inst.dst_val, inst.const_val);
                        if !sym.is_empty() {
                            state.array_caps.insert(sym.to_string(), inst.const_val);
                        }
                    } else if x == SsaOp::AddrOf as u8 && !sym.is_empty() {
                        state.val_is_addrof.insert(inst.dst_val);
                        state.origins.insert(inst.dst_val, ValOrigin::Var(sym.to_string()));
                        if let Some(&cap) = state.array_caps.get(sym) {
                            state.val_array_cap.insert(inst.dst_val, cap);
                        }
                    }
                }
            }
            x if x == SsaOp::Param as u8 => {
                if inst.dst_val != SYM_NONE {
                    let mut v = if is_unsigned {
                        AbstractVal::unsigned_top()
                    } else {
                        AbstractVal::TOP
                    };
                    let fn_name = shard.symbol_str(shard.node_sym[inst.enclosing_fn as usize].0);
                    if let Some(sums) = summaries {
                        if let Some(pidx_set) = sums.nonzero_params.get(fn_name) {
                            if inst.const_val >= 0 && pidx_set.contains(&(inst.const_val as usize)) {
                                v.nonzero = true;
                                v.reduce();
                            }
                        }
                    }
                    if inst.const_val >= 0 {
                        let pidx = inst.const_val as u16;
                        let wp_pv = rel_summaries.whole_prog_param_vals.get(&(fn_name.to_string(), pidx)).copied();
                        let st_pv = rel_summaries.static_param_vals.get(&(
                            shard.tu_name.clone(),
                            fn_name.to_string(),
                            pidx,
                        )).copied();
                        for pv in [st_pv, wp_pv].into_iter().flatten() {
                            if pv.iv.lo > v.iv.lo { v.iv.lo = pv.iv.lo; }
                            if pv.iv.hi < v.iv.hi { v.iv.hi = pv.iv.hi; }
                            if pv.nonzero { v.nonzero = true; }
                            if pv.ptr == PtrNullness::NonNull && matches!(v.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                v.ptr = PtrNullness::NonNull;
                            }
                            v.reduce();
                        }
                        if !sym.is_empty() {
                            for ((tu, f_n, p_i, fsuf), &fv) in &rel_summaries.static_param_field_vals {
                                if tu == &shard.tu_name && f_n == fn_name && *p_i == pidx {
                                    let fkey = format!("{sym}::{fsuf}");
                                    state.refine_field(&fkey, |av| {
                                        if fv.iv.lo > av.iv.lo { av.iv.lo = fv.iv.lo; }
                                        if fv.iv.hi < av.iv.hi { av.iv.hi = fv.iv.hi; }
                                        if fv.nonzero { av.nonzero = true; }
                                        if fv.ptr == PtrNullness::NonNull && matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                            av.ptr = PtrNullness::NonNull;
                                        }
                                    });
                                }
                            }
                        }
                    }
                    if inst.const_val >= 0 {
                        if let Some(overrides) = param_overrides {
                            if let Some(&ov) = overrides.get(&(inst.const_val as u16)) {
                                if ov.iv.lo > v.iv.lo { v.iv.lo = ov.iv.lo; }
                                if ov.iv.hi < v.iv.hi { v.iv.hi = ov.iv.hi; }
                                if ov.nonzero { v.nonzero = true; }
                                if ov.ptr == PtrNullness::NonNull && matches!(v.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                    v.ptr = PtrNullness::NonNull;
                                } else if ov.ptr == PtrNullness::Null {
                                    v = AbstractVal::null_ptr();
                                }
                                v.reduce();
                            }
                        }
                    }
                    state.vals.insert(inst.dst_val, v);
                    if let Some(&cap) = state.array_caps.get(sym) {
                        state.val_array_cap.insert(inst.dst_val, cap);
                    }
                    if !sym.is_empty() {
                        state.origins.insert(inst.dst_val, ValOrigin::Var(sym.to_string()));
                    }
                }
            }
            x if x == SsaOp::Load as u8 => {
                if inst.dst_val != SYM_NONE {
                    let mut v = if (inst.flags & SsaFlags::HAS_CONST_VAL) != 0 && inst.const_val != NO_INT_VAL {
                        AbstractVal::from_const(inst.const_val)
                    } else if let Some(&existing) = state.vars.get(sym) {
                        existing
                    } else {
                        let mut base = if is_unsigned {
                            AbstractVal::unsigned_top()
                        } else {
                            AbstractVal::TOP
                        };
                        if (inst.flags & SsaFlags::IS_GLOBAL) != 0 && !sym.is_empty() {
                            let gkey = format!("global::{sym}");
                            if let Some(&fv) = rel_summaries.field_invariants.get(&gkey) {
                                if fv.iv.lo > base.iv.lo { base.iv.lo = fv.iv.lo; }
                                if fv.iv.hi < base.iv.hi { base.iv.hi = fv.iv.hi; }
                                if fv.nonzero { base.nonzero = true; }
                                if fv.ptr == PtrNullness::NonNull && matches!(base.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                    base.ptr = PtrNullness::NonNull;
                                }
                                base.reduce();
                            }
                            if let Some(sums) = summaries {
                                if sums.nonzero_invariants.contains(&gkey) {
                                    base.nonzero = true;
                                    base.reduce();
                                }
                                if sums.nonnull_field_invariants.contains(&gkey) {
                                    base.ptr = PtrNullness::NonNull;
                                    base.reduce();
                                }
                            }
                        }
                        base
                    };
                    if is_unsigned && v.iv.lo < 0 {
                        v.iv.lo = 0;
                        v.reduce();
                    }
                    state.vals.insert(inst.dst_val, v);
                    if !sym.is_empty() {
                        state.expr_keys.insert(inst.dst_val, format!("v:{sym}"));
                        if let Some((callee, out_args)) = state.var_call_rets.get(sym).cloned() {
                            state.origins.insert(inst.dst_val, ValOrigin::CallRet { callee, out_args, var: Some(sym.to_string()) });
                        } else {
                            state.origins.insert(inst.dst_val, ValOrigin::Var(sym.to_string()));
                        }
                        if let Some(mc) = state.var_msb_cond.get(sym).cloned() {
                            state.val_msb_cond.insert(inst.dst_val, mc);
                        }
                        if state.var_nullable_ret.contains(sym) {
                            state.val_nullable_ret.insert(inst.dst_val);
                        }
                        if let Some(deps) = state.nonzero_implies.get(sym).cloned() {
                            state.val_nonzero_implies.insert(inst.dst_val, deps);
                        }
                    }
                }
            }
            x if x == SsaOp::Store as u8 => {
                let rhs = state.get_val(inst.src2_val);
                if !sym.is_empty() {
                    let mut v = rhs;
                    if is_unsigned && v.iv.lo < 0 {
                        v.iv.lo = 0;
                    }
                    let rhs_call_ret = match state.origins.get(&inst.src2_val) {
                        Some(ValOrigin::CallRet { callee, out_args, .. }) => Some((callee.clone(), out_args.clone())),
                        _ => None,
                    };
                    if let Some((ref callee, _)) = rhs_call_ret {
                        if let Some(rf_map) = rel_summaries.return_field_vals.get(callee) {
                            for (fsuf, &fv) in rf_map {
                                state.fields.insert(format!("{sym}::{fsuf}"), fv);
                            }
                        }
                    }
                    if (inst.flags & SsaFlags::IS_GLOBAL) != 0 {
                        if let Some(ref mut fwc) = field_write_collector {
                            let gkey = format!("global::{sym}");
                            fwc.entry(gkey)
                                .and_modify(|cur| *cur = cur.join(v))
                                .or_insert(v);
                        }
                    }
                    let is_calloc_rhs = matches!(
                        state.origins.get(&inst.src2_val),
                        Some(ValOrigin::CallRet { callee, .. })
                            if matches!(callee.as_str(), "calloc" | "zcalloc" | "xcalloc" | "ngx_pcalloc" | "ngx_calloc")
                    );
                    if is_calloc_rhs {
                        state.zero_inited_vars.insert(sym.to_string());
                    } else {
                        state.zero_inited_vars.remove(sym);
                    }
                    let rhs_orig_for_flag = state.origins.get(&inst.src2_val).cloned();
                    let rhs_ek_for_diff = state.expr_keys.get(&inst.src2_val).cloned()
                        .or_else(|| state.origins.get(&inst.src2_val).and_then(origin_key));
                    state.set_var(sym, v);
                    let rhs_field_prefix: Option<String> = match &rhs_orig_for_flag {
                        Some(ValOrigin::Var(rv)) if rv != sym => Some(format!("{rv}::")),
                        Some(ValOrigin::Field { base_var: Some(bv), field_key: fk }) => Some(format!("{bv}::{fk}::")),
                        Some(ValOrigin::Field { base_var: None, field_key: fk }) => Some(format!("{fk}::")),
                        _ => None,
                    };
                    if let Some(pref) = rhs_field_prefix {
                        let copied: Vec<(String, AbstractVal)> = state
                            .fields
                            .iter()
                            .filter_map(|(k, &fv)| k.strip_prefix(&pref).map(|sub| (format!("{sym}::{sub}"), fv)))
                            .collect();
                        for (nk, fv) in copied {
                            state.fields.insert(nk, fv);
                        }
                    }
                    if let Some(ref ek) = rhs_ek_for_diff {
                        if ek != sym {
                            let mut to_add: Vec<(String, String, i64)> = Vec::new();
                            for ((da, db), &dc) in &state.diffs {
                                if da == ek && db != sym {
                                    to_add.push((sym.to_string(), db.clone(), dc));
                                } else if db == ek && da != sym {
                                    to_add.push((da.clone(), sym.to_string(), dc));
                                }
                            }
                            for (da, db, dc) in to_add {
                                state.add_diff(&da, &db, dc);
                            }
                        }
                    }
                    let vtok = format!("v:{sym}");
                    state.nonnull_exprs.retain(|ek| !ek.contains(&vtok));
                    if let Some(&cap) = state.val_array_cap.get(&inst.src2_val) {
                        state.array_caps.insert(sym.to_string(), cap);
                    } else {
                        state.array_caps.remove(sym);
                    }
                    if let Some(mc) = state.val_msb_cond.get(&inst.src2_val).cloned() {
                        state.var_msb_cond.insert(sym.to_string(), mc);
                    } else {
                        state.var_msb_cond.remove(sym);
                    }
                    if state.val_nullable_ret.contains(&inst.src2_val) {
                        state.var_nullable_ret.insert(sym.to_string());
                    } else {
                        state.var_nullable_ret.remove(sym);
                    }
                    if let Some((cv_name, tv, fv)) = state.val_select_implies.get(&inst.src2_val).cloned() {
                        if cv_name != sym {
                            if tv != AbstractVal::TOP {
                                state.select_implies.entry((cv_name.clone(), true)).or_default().insert(sym.to_string(), tv);
                            }
                            if fv != AbstractVal::TOP {
                                state.select_implies.entry((cv_name, false)).or_default().insert(sym.to_string(), fv);
                            }
                        }
                    }
                    // Boolean-cached guard: `ok = (p != NULL)` or `ok = (x > 0)` => `ok != 0 => p != NULL` / `x > 0`
                    if let Some(ValOrigin::Cmp { op: cop, lhs, rhs }) = rhs_orig_for_flag {
                        let lv = state.get_val(lhs);
                        let rv = state.get_val(rhs);
                        let mut implied: Option<(String, AbstractVal)> = None;
                        if cop == SsaOp::CmpNe as u8 {
                            if rv.is_proven_zero() {
                                if let Some(ValOrigin::Var(vn)) = state.origins.get(&lhs) {
                                    if vn != sym {
                                        let mut av = lv;
                                        av.nonzero = true;
                                        if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                            av.ptr = PtrNullness::NonNull;
                                        }
                                        av.reduce();
                                        if !av.is_bottom() { implied = Some((vn.clone(), av)); }
                                    }
                                }
                            } else if lv.is_proven_zero() {
                                if let Some(ValOrigin::Var(vn)) = state.origins.get(&rhs) {
                                    if vn != sym {
                                        let mut av = rv;
                                        av.nonzero = true;
                                        if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                            av.ptr = PtrNullness::NonNull;
                                        }
                                        av.reduce();
                                        if !av.is_bottom() { implied = Some((vn.clone(), av)); }
                                    }
                                }
                            }
                        } else if cop == SsaOp::CmpEq as u8 {
                            if rv.is_proven_zero() {
                                if let Some(ValOrigin::Var(vn)) = state.origins.get(&lhs) {
                                    if vn != sym { implied = Some((vn.clone(), AbstractVal::null_ptr())); }
                                }
                            } else if lv.is_proven_zero() {
                                if let Some(ValOrigin::Var(vn)) = state.origins.get(&rhs) {
                                    if vn != sym { implied = Some((vn.clone(), AbstractVal::null_ptr())); }
                                }
                            }
                        } else if cop == SsaOp::CmpGt as u8 && rv.iv.lo >= 0 {
                            if let Some(ValOrigin::Var(vn)) = state.origins.get(&lhs) {
                                if vn != sym {
                                    let mut av = lv;
                                    av.iv.lo = av.iv.lo.max(rv.iv.lo.saturating_add(1));
                                    av.nonzero = true;
                                    av.reduce();
                                    if !av.is_bottom() { implied = Some((vn.clone(), av)); }
                                }
                            }
                        }
                        if let Some((vn, av)) = implied {
                            if state.flag_implies.len() < 12 {
                                state.flag_implies.entry(sym.to_string()).or_default().insert(vn, av);
                            }
                        }
                    }
                    if let Some(cr) = rhs_call_ret {
                        if !cr.1.is_empty() {
                            state.var_call_rets.insert(sym.to_string(), cr);
                        }
                    }
                    if let Some(deps) = state.val_nonzero_implies.get(&inst.src2_val).cloned() {
                        let filtered: Vec<String> = deps.into_iter().filter(|d| d != sym).collect();
                        if !filtered.is_empty() && state.nonzero_implies.len() < 32 {
                            state.nonzero_implies.insert(sym.to_string(), filtered);
                        }
                    }
                    // Propagate HeapState & alias if RHS came from another variable/field; otherwise mark Live!
                    let pkey_alloc = sym.to_string();
                    // Kill any symbolic capacity bound referencing `sym` now that `sym` is being reassigned
                    state.ptr_alloc_exact_cap.retain(|_, (ck, _)| ck != sym);
                    state.val_alloc_exact_cap.retain(|_, (ck, _)| ck != sym);
                    if let Some(cap_k) = state.val_alloc_size.get(&inst.src2_val).cloned() {
                        state.ptr_alloc_size.insert(pkey_alloc.clone(), cap_k);
                    } else if let Some(rhs_k) = state.origins.get(&inst.src2_val).and_then(origin_key) {
                        if let Some(cap_k) = state.ptr_alloc_size.get(&rhs_k).cloned() {
                            state.ptr_alloc_size.insert(pkey_alloc.clone(), cap_k);
                        } else {
                            state.ptr_alloc_size.remove(&pkey_alloc);
                        }
                    } else {
                        state.ptr_alloc_size.remove(&pkey_alloc);
                    }
                    if let Some(ec) = state.val_alloc_exact_cap.get(&inst.src2_val).cloned() {
                        state.ptr_alloc_exact_cap.insert(pkey_alloc, ec);
                    } else if let Some(rhs_k) = state.origins.get(&inst.src2_val).and_then(origin_key) {
                        if let Some(ec) = state.ptr_alloc_exact_cap.get(&rhs_k).cloned() {
                            state.ptr_alloc_exact_cap.insert(pkey_alloc, ec);
                        } else {
                            state.ptr_alloc_exact_cap.remove(&pkey_alloc);
                        }
                    } else {
                        state.ptr_alloc_exact_cap.remove(&pkey_alloc);
                    }
                    match state.origins.get(&inst.src2_val).cloned() {
                        Some(ValOrigin::Var(rhs_var)) => {
                            if rhs_var != sym {
                                let rhs_hs = state.get_heap_var(&rhs_var);
                                state.set_heap_live(sym, false);
                                if rhs_hs != HeapState::Live {
                                    state.heap_vars.insert(sym.to_string(), rhs_hs);
                                }
                                if !v.is_proven_null() {
                                    state.ptr_alias.insert(sym.to_string(), rhs_var.clone());
                                }
                                state.add_diff(sym, &rhs_var, 0);
                                state.add_diff(&rhs_var, sym, 0);
                            }
                        }
                        Some(ValOrigin::Field { base_var, field_key }) => {
                            let fk = if let Some(b) = base_var { format!("{b}::{field_key}") } else { field_key };
                            let rhs_hs = state.get_heap_field(&fk);
                            state.set_heap_live(sym, false);
                            if rhs_hs != HeapState::Live {
                                state.heap_vars.insert(sym.to_string(), rhs_hs);
                            }
                        }
                        Some(ValOrigin::Sum(s1, s2)) => {
                            state.set_heap_live(sym, false);
                            let v1 = state.get_val(s1);
                            let v2 = state.get_val(s2);
                            if v2.iv.lo >= 0 {
                                if let Some(k1) = state.origins.get(&s1).and_then(origin_key) {
                                    if k1 != sym {
                                        state.add_diff(&k1, sym, v2.iv.lo.saturating_neg());
                                    }
                                }
                            }
                            if v1.iv.lo >= 0 {
                                if let Some(k2) = state.origins.get(&s2).and_then(origin_key) {
                                    if k2 != sym {
                                        state.add_diff(&k2, sym, v1.iv.lo.saturating_neg());
                                    }
                                }
                            }
                        }
                        _ => {
                            state.set_heap_live(sym, false);
                            if inst.src2_val != SYM_NONE && !matches!(state.origins.get(&inst.src2_val), Some(ValOrigin::CallRet { .. })) {
                                // Bind RHS temporary value to the assigned variable so `while ((x = fn()) == 0)` refines `x`!
                                state.origins.insert(inst.src2_val, ValOrigin::Var(sym.to_string()));
                            }
                        }
                    }
                } else if inst.src1_val != SYM_NONE {
                    // Indirect store `*ptr = rhs`: if `ptr` came from a param `out`, record `*_out` for relational summary
                    if let Some(ValOrigin::Var(pvar)) = state.origins.get(&inst.src1_val).cloned() {
                        let deref_key = format!("*{pvar}");
                        state.set_var(&deref_key, rhs);
                    }
                }
            }
            x if x == SsaOp::FieldAddr as u8 => {
                let is_arrow = inst.const_val == 1;
                if is_arrow && record_verdicts && inst.cpg_node != SYM_NONE && inst.src1_val != SYM_NONE {
                    let bv = state.get_val(inst.src1_val);
                    let verdict = if bv.is_proven_nonnull() {
                        V2Verdict::MustSafe
                    } else if bv.is_proven_null() {
                        V2Verdict::MustBug
                    } else {
                        V2Verdict::MayBug
                    };
                    merge_verdict(null_verdicts, inst.cpg_node, verdict);
                    if let Some(orig) = state.origins.get(&inst.src1_val) {
                        let hs = match orig {
                            ValOrigin::Var(vn) | ValOrigin::CallRet { var: Some(vn), .. } => Some(state.get_heap_var(vn)),
                            ValOrigin::Field { base_var, field_key } => {
                                let fk = if let Some(b) = base_var { format!("{b}::{field_key}") } else { field_key.clone() };
                                Some(state.get_heap_field(&fk))
                            }
                            _ => None,
                        };
                        if let Some(h) = hs {
                            let uv = match h {
                                HeapState::Freed => V2Verdict::MustBug,
                                HeapState::MaybeFreed => V2Verdict::MayBug,
                                HeapState::Live | HeapState::Bottom => V2Verdict::MustSafe,
                            };
                            merge_verdict(uaf_verdicts, inst.cpg_node, uv);
                        }
                    }
                }
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, AbstractVal::nonnull_ptr());
                }
            }
            x if x == SsaOp::FieldLoad as u8 => {
                let is_arrow = inst.const_val == 1;
                if is_arrow && record_verdicts && inst.cpg_node != SYM_NONE && inst.src1_val != SYM_NONE {
                    let bv = state.get_val(inst.src1_val);
                    let verdict = if bv.is_proven_nonnull() {
                        V2Verdict::MustSafe
                    } else if bv.is_proven_null() {
                        V2Verdict::MustBug
                    } else {
                        V2Verdict::MayBug
                    };
                    merge_verdict(null_verdicts, inst.cpg_node, verdict);
                    if let Some(orig) = state.origins.get(&inst.src1_val) {
                        let hs = match orig {
                            ValOrigin::Var(vn) => Some(state.get_heap_var(vn)),
                            ValOrigin::Field { base_var, field_key } => {
                                let fk = if let Some(b) = base_var { format!("{b}::{field_key}") } else { field_key.clone() };
                                Some(state.get_heap_field(&fk))
                            }
                            _ => None,
                        };
                        if let Some(h) = hs {
                            let uv = match h {
                                HeapState::Freed => V2Verdict::MustBug,
                                HeapState::MaybeFreed => V2Verdict::MayBug,
                                HeapState::Live | HeapState::Bottom => V2Verdict::MustSafe,
                            };
                            merge_verdict(uaf_verdicts, inst.cpg_node, uv);
                        }
                    }
                    if verdict != V2Verdict::MustBug {
                        if let Some(orig) = state.origins.get(&inst.src1_val).cloned() {
                            refine_origin_with_val(state, &orig, |av| {
                                av.nonzero = true;
                                if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                    av.ptr = PtrNullness::NonNull;
                                }
                            });
                        }
                        if let Some(ek) = state.expr_keys.get(&inst.src1_val).cloned() {
                            if state.nonnull_exprs.len() < 64 {
                                state.nonnull_exprs.insert(ek);
                            }
                        }
                    }
                }
                let base_var = if inst.src1_val != SYM_NONE {
                    match state.origins.get(&inst.src1_val) {
                        Some(ValOrigin::Var(bv)) => Some(bv.clone()),
                        Some(ValOrigin::Field { base_var: Some(bv), field_key: fk }) => Some(format!("{bv}::{fk}")),
                        Some(ValOrigin::Field { base_var: None, field_key: fk }) => Some(fk.clone()),
                        _ => None,
                    }
                } else {
                    None
                };
                if inst.dst_val != SYM_NONE {
                    let fkey = if let Some(ref bv) = base_var {
                        format!("{bv}::{sym}")
                    } else {
                        sym.to_string()
                    };
                    let mut v = if let Some(&existing) = state.fields.get(&fkey) {
                        existing
                    } else {
                        let mut base = if is_unsigned {
                            AbstractVal::unsigned_top()
                        } else {
                            AbstractVal::TOP
                        };
                        let base_zero_inited = base_var
                            .as_ref()
                            .map_or(false, |bv| state.zero_inited_vars.contains(bv));
                        if base_zero_inited {
                            base = AbstractVal::from_const(0);
                        } else {
                            if !sym.is_empty() {
                                if let Some(&fv) = rel_summaries.field_invariants.get(sym) {
                                    if fv.iv.lo > base.iv.lo { base.iv.lo = fv.iv.lo; }
                                    if fv.iv.hi < base.iv.hi { base.iv.hi = fv.iv.hi; }
                                    if fv.nonzero { base.nonzero = true; }
                                    if fv.ptr == PtrNullness::NonNull && matches!(base.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                        base.ptr = PtrNullness::NonNull;
                                    }
                                    base.reduce();
                                }
                            }
                            if let Some(sums) = summaries {
                                let is_branched_f = rel_summaries.branched_fields.contains(sym)
                                    || sym.rsplit_once("::").is_some_and(|(_, suf)| rel_summaries.branched_fields.contains(suf));
                                if !sym.is_empty()
                                    && !is_branched_f
                                    && sums.nonzero_invariants.contains(sym)
                                {
                                    base.nonzero = true;
                                    base.reduce();
                                }
                                if !sym.is_empty() && sums.nonnull_field_invariants.contains(sym) {
                                    base.ptr = PtrNullness::NonNull;
                                    base.reduce();
                                }
                            }
                        }
                        base
                    };
                    if is_unsigned && v.iv.lo < 0 {
                        v.iv.lo = 0;
                        v.reduce();
                    }
                    state.vals.insert(inst.dst_val, v);
                    if !sym.is_empty() {
                        let fk_gvn = if let Some(ref b) = base_var { format!("f:{b}::{sym}") } else { format!("f:{sym}") };
                        state.expr_keys.insert(inst.dst_val, fk_gvn);
                        state.origins.insert(
                            inst.dst_val,
                            ValOrigin::Field {
                                base_var,
                                field_key: sym.to_string(),
                            },
                        );
                    }
                }
            }
            x if x == SsaOp::FieldStore as u8 => {
                let is_arrow = inst.const_val == 1;
                if is_arrow && record_verdicts && inst.cpg_node != SYM_NONE && inst.src1_val != SYM_NONE {
                    let bv = state.get_val(inst.src1_val);
                    let verdict = if bv.is_proven_nonnull() {
                        V2Verdict::MustSafe
                    } else if bv.is_proven_null() {
                        V2Verdict::MustBug
                    } else {
                        V2Verdict::MayBug
                    };
                    merge_verdict(null_verdicts, inst.cpg_node, verdict);
                    if let Some(orig) = state.origins.get(&inst.src1_val) {
                        let hs = match orig {
                            ValOrigin::Var(vn) => Some(state.get_heap_var(vn)),
                            ValOrigin::Field { base_var, field_key } => {
                                let fk = if let Some(b) = base_var { format!("{b}::{field_key}") } else { field_key.clone() };
                                Some(state.get_heap_field(&fk))
                            }
                            _ => None,
                        };
                        if let Some(h) = hs {
                            let uv = match h {
                                HeapState::Freed => V2Verdict::MustBug,
                                HeapState::MaybeFreed => V2Verdict::MayBug,
                                HeapState::Live | HeapState::Bottom => V2Verdict::MustSafe,
                            };
                            merge_verdict(uaf_verdicts, inst.cpg_node, uv);
                        }
                    }
                }
                let base_var = if inst.src1_val != SYM_NONE {
                    match state.origins.get(&inst.src1_val) {
                        Some(ValOrigin::Var(bv)) => Some(bv.clone()),
                        Some(ValOrigin::Field { base_var: Some(bv), field_key: fk }) => Some(format!("{bv}::{fk}")),
                        Some(ValOrigin::Field { base_var: None, field_key: fk }) => Some(fk.clone()),
                        _ => None,
                    }
                } else {
                    None
                };
                if !sym.is_empty() {
                    let fkey = if let Some(bv) = base_var {
                        format!("{bv}::{sym}")
                    } else {
                        sym.to_string()
                    };
                    let rhs = state.get_val(inst.src2_val);
                    if let Some(ValOrigin::Var(rv)) = state.origins.get(&inst.src2_val).cloned() {
                        state.zero_inited_vars.remove(&rv);
                    }
                    state.kill_diffs_for(&fkey);
                    match state.origins.get(&inst.src2_val) {
                        Some(ValOrigin::Var(rv)) => {
                            let rhs_hs = state.get_heap_var(rv);
                            if rhs_hs == HeapState::Live {
                                state.heap_fields.remove(&fkey);
                            } else {
                                state.heap_fields.insert(fkey.clone(), rhs_hs);
                            }
                        }
                        _ => {
                            state.heap_fields.remove(&fkey);
                        }
                    }
                    if let Some(ValOrigin::MinOf(ubs)) = state.origins.get(&inst.src2_val).cloned() {
                        for ub in ubs {
                            state.add_diff(&fkey, &ub, 0);
                        }
                    }
                    let rhs_field_prefix: Option<String> = match state.origins.get(&inst.src2_val) {
                        Some(ValOrigin::Var(rv)) => Some(format!("{rv}::")),
                        Some(ValOrigin::Field { base_var: Some(bv), field_key: fk }) => Some(format!("{bv}::{fk}::")),
                        Some(ValOrigin::Field { base_var: None, field_key: fk }) => Some(format!("{fk}::")),
                        _ => None,
                    };
                    if let Some(pref) = rhs_field_prefix {
                        let copied: Vec<(String, AbstractVal)> = state
                            .fields
                            .iter()
                            .filter_map(|(k, &fv)| k.strip_prefix(&pref).map(|sub| (format!("{fkey}::{sub}"), fv)))
                            .collect();
                        for (nk, fv) in copied {
                            state.fields.insert(nk, fv);
                        }
                    }
                    state.fields.insert(fkey, rhs);
                    if let Some(ref mut fwc) = field_write_collector {
                        fwc.entry(sym.to_string())
                            .and_modify(|cur| *cur = cur.join(rhs))
                            .or_insert(rhs);
                    }
                }
            }
            x if x == SsaOp::Deref as u8 => {
                let is_ptr_deref = inst.const_val == 1;
                // V2 SSA AI Constant-Capacity Array Out-of-Bounds Check (`a[idx]`)
                if record_verdicts && inst.cpg_node != SYM_NONE && inst.src1_val != SYM_NONE && inst.src2_val != SYM_NONE {
                    let cap_opt = state.val_array_cap.get(&inst.src1_val).copied().or_else(|| {
                        match state.origins.get(&inst.src1_val) {
                            Some(ValOrigin::Var(vn)) => state.array_caps.get(vn).copied(),
                            _ => None,
                        }
                    });
                    if let Some(cap) = cap_opt {
                        if cap > 0 {
                            let idx_v = state.get_val(inst.src2_val);
                            if !idx_v.is_bottom() {
                                if idx_v.iv.lo >= 0 && idx_v.iv.hi < cap {
                                    merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustSafe);
                                } else if idx_v.iv.lo >= cap || idx_v.iv.hi < 0 {
                                    merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustBug);
                                } else if (idx_v.iv.hi == cap && idx_v.iv.lo >= 0)
                                    || (idx_v.iv.lo < 0 && idx_v.iv.lo >= -16 && idx_v.iv.hi < cap && idx_v.iv.hi >= 0)
                                {
                                    let mut oob_v = V2Verdict::MayBug;
                                    if crate::smt_refuter::is_smt_enabled() {
                                        let var_bounds: FxHashMap<String, (i64, i64, bool)> = state
                                            .vars
                                            .iter()
                                            .map(|(k, v)| (k.clone(), (v.iv.lo, v.iv.hi, v.is_proven_nonzero())))
                                            .collect();
                                        let qctx = crate::smt_refuter::SmtQueryContext {
                                            shard,
                                            block_insts: insts,
                                            div_inst_idx: inst_idx,
                                            div_val_id: inst.src2_val,
                                            var_bounds: &var_bounds,
                                            diffs: &state.diffs,
                                            sum_lb: &state.sum_lb,
                                        };
                                        if crate::smt_refuter::refute_oob_with_z3(&qctx, cap) {
                                            oob_v = V2Verdict::MustSafe;
                                        }
                                    }
                                    merge_verdict(oob_verdicts, inst.cpg_node, oob_v);
                                }
                            }
                        }
                    } else {
                        // Symbolic Heap Dynamic-Array OOB Check (`p = malloc((n + extra) * sizeof(T))` / `calloc(n, sizeof(T))`)
                        let sym_cap = state.val_alloc_exact_cap.get(&inst.src1_val).cloned().or_else(|| {
                            state
                                .origins
                                .get(&inst.src1_val)
                                .and_then(origin_key)
                                .and_then(|pk| state.ptr_alloc_exact_cap.get(&pk).cloned())
                        });
                        if let Some((cap_k, extra)) = sym_cap {
                            let idx_v = state.get_val(inst.src2_val);
                            let idx_k = state.origins.get(&inst.src2_val).and_then(origin_key);
                            if idx_k.as_deref() == Some(cap_k.as_str()) {
                                if extra == 0 {
                                    merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustBug);
                                } else if extra > 0 && idx_v.iv.lo >= 0 {
                                    merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustSafe);
                                }
                            } else if let Some(ik) = idx_k {
                                if state.diffs.get(&(ik.clone(), cap_k.clone())).is_some_and(|&c| c <= extra - 1)
                                    && idx_v.iv.lo >= 0
                                {
                                    merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustSafe);
                                } else if state.diffs.get(&(cap_k.clone(), ik.clone())).is_some_and(|&c| c <= -extra) {
                                    merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustBug);
                                } else if state.diffs.get(&(ik, cap_k)).is_some_and(|&c| c == extra)
                                    && idx_v.iv.lo >= 0
                                {
                                    merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MayBug);
                                }
                            } else if let Some(ValOrigin::Sum(s1, s2)) = state.origins.get(&inst.src2_val) {
                                let k1 = state.origins.get(s1).and_then(origin_key);
                                let k2 = state.origins.get(s2).and_then(origin_key);
                                if (k1.as_deref() == Some(cap_k.as_str()) && state.get_val(*s2).iv.lo >= extra)
                                    || (k2.as_deref() == Some(cap_k.as_str()) && state.get_val(*s1).iv.lo >= extra)
                                {
                                    merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustBug);
                                }
                            }
                        }
                    }
                }
                let is_nullable_ret_base = state.val_nullable_ret.contains(&inst.src1_val)
                    || matches!(state.origins.get(&inst.src1_val), Some(ValOrigin::Var(vn) | ValOrigin::CallRet { var: Some(vn), .. }) if state.var_nullable_ret.contains(vn));
                if (is_ptr_deref || is_nullable_ret_base) && record_verdicts && inst.cpg_node != SYM_NONE && inst.src1_val != SYM_NONE {
                    let pv = state.get_val(inst.src1_val);
                    let verdict = if pv.is_proven_nonnull() {
                        V2Verdict::MustSafe
                    } else if pv.is_proven_null() {
                        V2Verdict::MustBug
                    } else {
                        V2Verdict::MayBug
                    };
                    merge_verdict(null_verdicts, inst.cpg_node, verdict);
                    if verdict == V2Verdict::MayBug && is_nullable_ret_base {
                        nullable_ret_verdicts.insert(inst.cpg_node);
                    }
                    if let Some(orig) = state.origins.get(&inst.src1_val) {
                        let hs = match orig {
                            ValOrigin::Var(vn) => Some(state.get_heap_var(vn)),
                            ValOrigin::Field { base_var, field_key } => {
                                let fk = if let Some(b) = base_var { format!("{b}::{field_key}") } else { field_key.clone() };
                                Some(state.get_heap_field(&fk))
                            }
                            _ => None,
                        };
                        if let Some(h) = hs {
                            let uv = match h {
                                HeapState::Freed => V2Verdict::MustBug,
                                HeapState::MaybeFreed => V2Verdict::MayBug,
                                HeapState::Live | HeapState::Bottom => V2Verdict::MustSafe,
                            };
                            merge_verdict(uaf_verdicts, inst.cpg_node, uv);
                        }
                    }
                    if verdict != V2Verdict::MustBug {
                        if let Some(orig) = state.origins.get(&inst.src1_val).cloned() {
                            refine_origin_with_val(state, &orig, |av| {
                                av.nonzero = true;
                                if matches!(av.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                    av.ptr = PtrNullness::NonNull;
                                }
                            });
                        }
                        if let Some(ek) = state.expr_keys.get(&inst.src1_val).cloned() {
                            if state.nonnull_exprs.len() < 64 {
                                state.nonnull_exprs.insert(ek);
                            }
                        }
                    }
                }
                if inst.dst_val != SYM_NONE {
                    let mut v = if is_unsigned {
                        AbstractVal::unsigned_top()
                    } else {
                        AbstractVal::TOP
                    };
                    if !is_ptr_deref && inst.src1_val != SYM_NONE && inst.src2_val != SYM_NONE {
                        let arr_name_opt = match state.origins.get(&inst.src1_val) {
                            Some(ValOrigin::Var(vn)) => Some(vn.clone()),
                            _ => None,
                        };
                        if let Some(arr_name) = arr_name_opt {
                            let key = (shard.tu_name.clone(), arr_name);
                            if let Some(tbl) = rel_summaries.const_arrays.get(&key) {
                                let mut idx_v = state.get_val(inst.src2_val);
                                if let Some((bx, sc)) = state.val_shifted_var.get(&inst.src2_val).cloned() {
                                    if let Some(x_key) = bx.strip_prefix("__msb_lb:") {
                                        if sc > idx_v.iv.lo {
                                            idx_v.iv.lo = sc;
                                            idx_v.reduce();
                                        }
                                        // Non-UB array index `arr[x >> s]` implies `x >= 0`.
                                        if let Some(cur_x) = state.vars.get_mut(x_key) {
                                            if cur_x.iv.lo < 0 {
                                                cur_x.iv.lo = 0;
                                                cur_x.reduce();
                                            }
                                        }
                                    } else if state.nonzero_byte_shifts.contains(&(bx, sc)) && idx_v.iv.lo < 1 {
                                        idx_v.iv.lo = 1;
                                        idx_v.reduce();
                                    }
                                }
                                if !idx_v.is_bottom() && idx_v.iv.lo >= 0 && !tbl.is_empty() {
                                    let lo = idx_v.iv.lo.clamp(0, tbl.len() as i64 - 1) as usize;
                                    let hi = idx_v.iv.hi.clamp(0, tbl.len() as i64 - 1) as usize;
                                    if lo <= hi {
                                        let mut mn = i64::MAX;
                                        let mut mx = i64::MIN;
                                        let mut all_nz = true;
                                        for &elem in &tbl[lo..=hi] {
                                            if elem < mn { mn = elem; }
                                            if elem > mx { mx = elem; }
                                            if elem == 0 { all_nz = false; }
                                        }
                                        v = AbstractVal::from_interval(mn, mx);
                                        if all_nz { v.nonzero = true; }
                                        v.reduce();
                                    }
                                }
                                if rel_summaries.log2_tables.contains(&key) {
                                    if let Some((bx, sc)) = state.val_shifted_var.get(&inst.src2_val).cloned() {
                                        let zero_neg = tbl.first().copied().unwrap_or(0) < 0;
                                        state.val_log2_src.insert(inst.dst_val, (bx, sc, zero_neg));
                                    }
                                }
                            }
                        }
                    }
                    if let Some(k1) = state.expr_keys.get(&inst.src1_val).cloned() {
                        let dk = if let Some(k2) = state.expr_keys.get(&inst.src2_val) {
                            format!("deref({k1},{k2})")
                        } else {
                            format!("deref({k1})")
                        };
                        if state.nonnull_exprs.contains(&dk) {
                            v.ptr = PtrNullness::NonNull;
                            v.nonzero = true;
                            v.reduce();
                        }
                        state.expr_keys.insert(inst.dst_val, dk);
                    }
                    state.vals.insert(inst.dst_val, v);
                }
            }
            x if x == SsaOp::Copy as u8 => {
                if inst.dst_val != SYM_NONE {
                    let mut v = state.get_val(inst.src1_val);
                    let mut narrow_reason: Option<String> = None;
                    let is_narrow_cast = (inst.flags & SsaFlags::HAS_CONST_VAL) == 0
                        && inst.const_val != NO_INT_VAL
                        && inst.const_val > 0;
                    if is_narrow_cast {
                        let src_bits = (inst.const_val >> 16) as u32;
                        let dst_bits = (inst.const_val & 0xFFFF) as u32;
                        if dst_bits > 0 && dst_bits < src_bits && dst_bits < 64 {
                            if is_unsigned {
                                let max_dst: i64 = if dst_bits >= 62 {
                                    MAX_B
                                } else {
                                    ((1u64 << dst_bits) - 1) as i64
                                };
                                if v.iv.lo >= 0 && v.iv.hi <= max_dst {
                                    v.reduce();
                                } else if v.lsb_one {
                                    // Odd values (LSB == 1, e.g. `2*x + 1` or `x | 1`) remain odd and strictly non-zero under any narrowing cast (dst_bits >= 1).
                                    v.nonzero = true;
                                    v.ptr = PtrNullness::NonNull;
                                    v.iv.lo = 1;
                                    v.iv.hi = max_dst.min(MAX_B);
                                    v.reduce();
                                } else {
                                    v.nonzero = false;
                                    v.ptr = PtrNullness::Top;
                                    v.iv.lo = 0;
                                    v.iv.hi = max_dst.min(MAX_B);
                                    v.reduce();
                                    let vlabel = state.origins.get(&inst.src1_val)
                                        .and_then(origin_key)
                                        .or_else(|| state.expr_keys.get(&inst.src1_val).cloned())
                                        .unwrap_or_else(|| "expr".to_string());
                                    narrow_reason = Some(format!(
                                        "narrowing cast {}->{} bit unsigned on '{}' (proven [{}..{}]) may truncate upper bits to zero; caller/local upper bound <= {} not proven",
                                        src_bits, dst_bits, vlabel, v.iv.lo, v.iv.hi, max_dst
                                    ));
                                }
                            } else {
                                let min_dst: i64 = if dst_bits >= 62 {
                                    MIN_B
                                } else {
                                    -(1i64 << (dst_bits - 1))
                                };
                                let max_dst: i64 = if dst_bits >= 62 {
                                    MAX_B
                                } else {
                                    (1i64 << (dst_bits - 1)) - 1
                                };
                                if v.iv.lo >= min_dst && v.iv.hi <= max_dst {
                                    v.reduce();
                                } else if v.lsb_one {
                                    v.nonzero = true;
                                    v.ptr = PtrNullness::NonNull;
                                    v.iv.lo = min_dst.max(MIN_B);
                                    v.iv.hi = max_dst.min(MAX_B);
                                    v.reduce();
                                } else {
                                    v.nonzero = false;
                                    v.ptr = PtrNullness::Top;
                                    v.iv.lo = min_dst.max(MIN_B);
                                    v.iv.hi = max_dst.min(MAX_B);
                                    v.reduce();
                                    let vlabel = state.origins.get(&inst.src1_val)
                                        .and_then(origin_key)
                                        .or_else(|| state.expr_keys.get(&inst.src1_val).cloned())
                                        .unwrap_or_else(|| "expr".to_string());
                                    narrow_reason = Some(format!(
                                        "narrowing cast {}->{} bit signed on '{}' (proven [{}..{}]) may truncate upper bits to zero; caller/local range [{}..{}] not proven",
                                        src_bits, dst_bits, vlabel, v.iv.lo, v.iv.hi, min_dst, max_dst
                                    ));
                                }
                            }
                        }
                    } else if is_unsigned && v.iv.lo < 0 {
                        if v.iv.hi < 0 {
                            let nz = v.nonzero || v.iv.hi < 0;
                            v = AbstractVal::unsigned_top();
                            v.nonzero = nz;
                            v.reduce();
                        } else {
                            v.iv.lo = 0;
                            v.iv.hi = MAX_B;
                            v.reduce();
                        }
                    }
                    if let Some(nr) = narrow_reason {
                        state.val_narrow_cast_reason.insert(inst.dst_val, nr);
                    } else if let Some(nr) = state.val_narrow_cast_reason.get(&inst.src1_val).cloned() {
                        state.val_narrow_cast_reason.insert(inst.dst_val, nr);
                    }
                    state.vals.insert(inst.dst_val, v);
                    if let Some(orig) = state.origins.get(&inst.src1_val).cloned() {
                        state.origins.insert(inst.dst_val, orig);
                    }
                    if let Some(ek) = state.expr_keys.get(&inst.src1_val).cloned() {
                        state.expr_keys.insert(inst.dst_val, ek);
                    }
                    if let Some(sv) = state.val_shifted_var.get(&inst.src1_val).cloned() {
                        state.val_shifted_var.insert(inst.dst_val, sv);
                    }
                    if let Some(ls) = state.val_log2_src.get(&inst.src1_val).cloned() {
                        state.val_log2_src.insert(inst.dst_val, ls);
                    }
                    if let Some(mc) = state.val_msb_cond.get(&inst.src1_val).cloned() {
                        state.val_msb_cond.insert(inst.dst_val, mc);
                    }
                    if state.val_is_addrof.contains(&inst.src1_val) { state.val_is_addrof.insert(inst.dst_val); }
                    if let Some(bm) = state.val_byte_mask.get(&inst.src1_val).cloned() {
                        state.val_byte_mask.insert(inst.dst_val, bm);
                    }
                    if let Some(&cap) = state.val_array_cap.get(&inst.src1_val) {
                        state.val_array_cap.insert(inst.dst_val, cap);
                    }
                    if let Some(cap_k) = state.val_alloc_size.get(&inst.src1_val).cloned() {
                        state.val_alloc_size.insert(inst.dst_val, cap_k);
                    }
                    if let Some(ec) = state.val_alloc_exact_cap.get(&inst.src1_val).cloned() {
                        state.val_alloc_exact_cap.insert(inst.dst_val, ec);
                    }
                    if state.val_is_sizeof.contains(&inst.src1_val) {
                        state.val_is_sizeof.insert(inst.dst_val);
                    }
                    if state.val_nullable_ret.contains(&inst.src1_val) {
                        state.val_nullable_ret.insert(inst.dst_val);
                    }
                    if let Some(deps) = state.val_nonzero_implies.get(&inst.src1_val).cloned() {
                        state.val_nonzero_implies.insert(inst.dst_val, deps);
                    }
                }
            }
            x if x == SsaOp::Neg as u8 => {
                if inst.dst_val != SYM_NONE {
                    let a = state.get_val(inst.src1_val);
                    let mut v = AbstractVal::from_interval(
                        a.iv.hi.saturating_neg().clamp(MIN_B, MAX_B),
                        a.iv.lo.saturating_neg().clamp(MIN_B, MAX_B),
                    );
                    if a.is_proven_nonzero() {
                        v.nonzero = true;
                        v.reduce();
                    }
                    state.vals.insert(inst.dst_val, v);
                }
            }
            x if x == SsaOp::LogNot as u8 => {
                if inst.dst_val != SYM_NONE {
                    let a = state.get_val(inst.src1_val);
                    let v = if a.is_proven_zero() {
                        AbstractVal::from_const(1)
                    } else if a.is_proven_nonzero() {
                        AbstractVal::from_const(0)
                    } else {
                        AbstractVal::from_interval(0, 1)
                    };
                    state.vals.insert(inst.dst_val, v);
                    if inst.src1_val != SYM_NONE {
                        state.origins.insert(inst.dst_val, ValOrigin::LogNot(inst.src1_val));
                    }
                }
            }
            x if x == SsaOp::Sub as u8 => {
                let a = state.get_val(inst.src1_val);
                let b = state.get_val(inst.src2_val);
                let mut res = eval_binop(op, a, b, is_unsigned);
                // Check relational difference constraint: if `b - a <= c` then `a - b >= -c`!
                if let (Some(la), Some(rb)) = (
                    state.origins.get(&inst.src1_val).and_then(origin_key),
                    state.origins.get(&inst.src2_val).and_then(origin_key),
                ) {
                    if let Some(&c) = state.diffs.get(&(rb.clone(), la.clone())) {
                        let lower = c.saturating_neg().clamp(MIN_B, MAX_B);
                        res.iv.lo = res.iv.lo.max(lower);
                        res.reduce();
                    }
                    if let Some(&c) = state.diffs.get(&(la.clone(), rb.clone())) {
                        let upper = c.clamp(MIN_B, MAX_B);
                        res.iv.hi = res.iv.hi.min(upper);
                        res.reduce();
                    }
                }
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, res);
                    let dk_opt = if let (Some(k1), Some(k2)) = (state.expr_keys.get(&inst.src1_val).cloned(), state.expr_keys.get(&inst.src2_val).cloned()) {
                        let dk = format!("op{op}({k1},{k2})");
                        state.expr_keys.insert(inst.dst_val, dk.clone());
                        Some(dk)
                    } else {
                        None
                    };
                    let a_key = state.origins.get(&inst.src1_val).and_then(origin_key)
                        .or_else(|| state.expr_keys.get(&inst.src1_val).cloned())
                        .unwrap_or_else(|| format!("__ssa:{}", inst.src1_val));
                    {
                        let dst_key = dk_opt.unwrap_or_else(|| format!("__ssa:{}", inst.dst_val));
                        if b.iv.lo == b.iv.hi && b.iv.lo > MIN_B && b.iv.hi < MAX_B {
                            let c = b.iv.lo;
                            state.diffs.insert((dst_key.clone(), a_key.clone()), -c);
                            state.diffs.insert((a_key, dst_key), c);
                        } else if b.iv.lo >= 0 {
                            let mut new_diffs = Vec::new();
                            for ((da, db), &dc) in &state.diffs {
                                if da == &a_key {
                                    new_diffs.push(((dst_key.clone(), db.clone()), dc.saturating_sub(b.iv.lo)));
                                }
                            }
                            for (k, v) in new_diffs {
                                state.diffs.entry(k).and_modify(|cur| *cur = (*cur).min(v)).or_insert(v);
                            }
                        }
                    }
                }
            }
            x if x == SsaOp::Div as u8 || x == SsaOp::Rem as u8 => {
                let a = state.get_val(inst.src1_val);
                let b = state.get_val(inst.src2_val);
                if record_verdicts && inst.cpg_node != SYM_NONE {
                    let mut verdict = if b.is_proven_nonzero() {
                        V2Verdict::MustSafe
                    } else if b.is_proven_zero() {
                        V2Verdict::MustBug
                    } else {
                        V2Verdict::MayBug
                    };
                    if verdict == V2Verdict::MayBug
                        && inst.src2_val != SYM_NONE
                        && crate::smt_refuter::is_smt_enabled()
                    {
                        let mut var_bounds: FxHashMap<String, (i64, i64, bool)> = state
                            .vars
                            .iter()
                            .map(|(k, v)| (k.clone(), (v.iv.lo, v.iv.hi, v.is_proven_nonzero())))
                            .collect();
                        for (fk, fv) in &state.fields {
                            var_bounds.entry(fk.clone()).or_insert((fv.iv.lo, fv.iv.hi, fv.is_proven_nonzero()));
                        }
                        let qctx = crate::smt_refuter::SmtQueryContext {
                            shard,
                            block_insts: insts,
                            div_inst_idx: inst_idx,
                            div_val_id: inst.src2_val,
                            var_bounds: &var_bounds,
                            diffs: &state.diffs,
                            sum_lb: &state.sum_lb,
                        };
                        if crate::smt_refuter::refute_div_zero_with_z3(&qctx) {
                            verdict = V2Verdict::MustSafe;
                        }
                    }
                    merge_verdict(div_verdicts, inst.cpg_node, verdict);
                    if verdict != V2Verdict::MustSafe {
                        if let Some(ref mut dnr) = div_narrow_reasons {
                            if let Some(reason) = state.val_narrow_cast_reason.get(&inst.src2_val) {
                                dnr.entry(inst.cpg_node).or_insert_with(|| reason.clone());
                            }
                        }
                        if let Some(ref mut dze) = div_zero_evidence {
                            let non_trivial_hi = b.iv.hi < MAX_B / 4
                                && b.iv.hi != i32::MAX as i64
                                && b.iv.hi != u32::MAX as i64;
                            let non_trivial_lo = b.iv.lo > MIN_B / 4
                                && b.iv.lo != i32::MIN as i64;
                            if (b.iv.lo == 0 && non_trivial_hi)
                                || (b.iv.lo < 0 && non_trivial_lo && b.iv.hi >= 0)
                            {
                                dze.insert(inst.cpg_node);
                            }
                        }
                    }
                    // Post-division assumption: if execution continues past `x / d`, `d != 0` holds along surviving paths
                    // (prevents cascading downstream DivZero FPs from the same divisor or derived quotient).
                    if verdict != V2Verdict::MustSafe {
                        match state.origins.get(&inst.src2_val).cloned() {
                            Some(ValOrigin::Var(vn)) => {
                                state.refine_var(&vn, |av| {
                                    av.nonzero = true;
                                    if av.iv.lo == 0 { av.iv.lo = 1; }
                                });
                            }
                            Some(ValOrigin::Field { base_var, field_key }) => {
                                let fk = if let Some(bv) = base_var {
                                    format!("{bv}::{field_key}")
                                } else {
                                    field_key
                                };
                                state.refine_field(&fk, |av| {
                                    av.nonzero = true;
                                    if av.iv.lo == 0 { av.iv.lo = 1; }
                                });
                            }
                            _ => {}
                        }
                    }
                }
                if inst.dst_val != SYM_NONE {
                    let mut res = eval_binop(op, a, b, is_unsigned);
                    // Relational integer division: if `a >= b` (i.e. `b - a <= 0`) and `b > 0` (or `a > 0 && b >= 0`), then `a / b >= 1`!
                    if op == SsaOp::Div as u8 {
                        if let (Some(la), Some(rb)) = (
                            state.origins.get(&inst.src1_val).and_then(origin_key),
                            state.origins.get(&inst.src2_val).and_then(origin_key),
                        ) {
                            if let Some(&c) = state.diffs.get(&(rb, la)) {
                                if c <= 0 && a.iv.lo >= 0 && b.iv.lo >= 0 {
                                    res.iv.lo = res.iv.lo.max(1);
                                    res.nonzero = true;
                                    res.reduce();
                                }
                            }
                        }
                    }
                    state.vals.insert(inst.dst_val, res);
                    if let (Some(k1), Some(k2)) = (state.expr_keys.get(&inst.src1_val).cloned(), state.expr_keys.get(&inst.src2_val).cloned()) {
                        state.expr_keys.insert(inst.dst_val, format!("op{op}({k1},{k2})"));
                    }
                }
            }
            x if (x >= SsaOp::Add as u8 && x <= SsaOp::Shr as u8) => {
                let a = state.get_val(inst.src1_val);
                let b = state.get_val(inst.src2_val);
                let mut res = eval_binop(op, a, b, is_unsigned);
                if x == SsaOp::Mul as u8 && !is_unsigned {
                    let same_origin = inst.src1_val == inst.src2_val
                        || matches!(
                            (
                                state.origins.get(&inst.src1_val).and_then(origin_key),
                                state.origins.get(&inst.src2_val).and_then(origin_key),
                            ),
                            (Some(ka), Some(kb)) if ka == kb
                        );
                    if same_origin && res.iv.lo < 0 {
                        res.iv.lo = 0;
                        res.reduce();
                    }
                }
                if x == SsaOp::Add as u8 || (x == SsaOp::BitOr as u8 && a.iv.lo >= 0 && b.iv.lo >= 0) {
                    if let (Some(ka), Some(kb)) = (
                        state.origins.get(&inst.src1_val).and_then(origin_key),
                        state.origins.get(&inst.src2_val).and_then(origin_key),
                    ) {
                        if let Some(lb) = state.get_sum_lb(&ka, &kb) {
                            if lb > res.iv.lo {
                                res.iv.lo = lb;
                            }
                            if lb >= 1 {
                                res.nonzero = true;
                            }
                            res.reduce();
                        }
                    }
                }
                if x == SsaOp::Shr as u8 && inst.dst_val != SYM_NONE {
                    if let Some(a_key) = state.origins.get(&inst.src1_val).and_then(origin_key) {
                        if b.iv.lo == b.iv.hi && (0..62).contains(&b.iv.lo) {
                            state.val_shifted_var.insert(inst.dst_val, (a_key.clone(), b.iv.lo));
                        }
                        let b_key_opt = state.origins.get(&inst.src2_val).and_then(origin_key)
                            .or_else(|| state.expr_keys.get(&inst.src2_val).cloned())
                            .or_else(|| Some(format!("__ssa:{}", inst.src2_val)));
                        if let Some(b_key) = b_key_opt {
                            let mut msb_lb_k: Option<i64> = None;
                            for (ek, (bk, thresh)) in &state.var_msb_cond {
                                if bk == &a_key {
                                    let ev = state.vars.get(ek).copied().unwrap_or(AbstractVal::TOP);
                                    if ev.iv.lo >= *thresh {
                                        if let Some(&dc) = state.diffs.get(&(b_key.clone(), ek.clone())) {
                                            let k = -dc;
                                            if (0..62).contains(&k) {
                                                msb_lb_k = Some(msb_lb_k.map_or(k, |cur: i64| cur.max(k)));
                                            }
                                        }
                                    }
                                }
                            }
                            if let Some(k) = msb_lb_k {
                                let lb = 1i64 << (k as u32);
                                if a.iv.lo >= 0 {
                                    if lb > res.iv.lo {
                                        res.iv.lo = lb;
                                        if lb >= 1 { res.nonzero = true; }
                                        res.reduce();
                                    }
                                } else {
                                    // Record conditional lower bound `lb` if `res >= 0` (non-UB array index)
                                    state.val_shifted_var.insert(inst.dst_val, (format!("__msb_lb:{a_key}"), lb));
                                }
                            }
                        }
                    }
                }
                if x == SsaOp::BitAnd as u8 && inst.dst_val != SYM_NONE {
                    let check_byte_mask = |m: i64| -> Option<i64> {
                        for s in [0i64, 8, 16, 24] {
                            if m == (0xffi64 << s) { return Some(s); }
                        }
                        None
                    };
                    if b.iv.lo == b.iv.hi && b.iv.lo >= 1 {
                        if let Some(sv) = state.val_shifted_var.get(&inst.src1_val).cloned() {
                            state.val_shifted_var.insert(inst.dst_val, sv);
                        } else if let Some(a_key) = state.origins.get(&inst.src1_val).and_then(origin_key) {
                            state.val_shifted_var.insert(inst.dst_val, (a_key.clone(), 0));
                            if let Some(s) = check_byte_mask(b.iv.lo) {
                                state.val_byte_mask.insert(inst.dst_val, (a_key, s));
                            }
                        }
                    } else if a.iv.lo == a.iv.hi && a.iv.lo >= 1 {
                        if let Some(sv) = state.val_shifted_var.get(&inst.src2_val).cloned() {
                            state.val_shifted_var.insert(inst.dst_val, sv);
                        } else if let Some(b_key) = state.origins.get(&inst.src2_val).and_then(origin_key) {
                            state.val_shifted_var.insert(inst.dst_val, (b_key.clone(), 0));
                            if let Some(s) = check_byte_mask(a.iv.lo) {
                                state.val_byte_mask.insert(inst.dst_val, (b_key, s));
                            }
                        }
                    }
                }
                if x == SsaOp::Add as u8 && inst.dst_val != SYM_NONE {
                    let mut log2_pair = None;
                    if a.iv.lo == a.iv.hi {
                        if let Some((bx, sc, zneg)) = state.val_log2_src.get(&inst.src2_val).cloned() {
                            if a.iv.lo == sc { log2_pair = Some((bx, sc, zneg)); }
                        }
                    } else if b.iv.lo == b.iv.hi {
                        if let Some((bx, sc, zneg)) = state.val_log2_src.get(&inst.src1_val).cloned() {
                            if b.iv.lo == sc { log2_pair = Some((bx, sc, zneg)); }
                        }
                    }
                    if let Some((bx, sc, zneg)) = log2_pair {
                        let byte_nz = state.nonzero_byte_shifts.contains(&(bx.clone(), sc));
                        let thresh = if zneg && !byte_nz { sc } else { 0 };
                        state.val_msb_cond.insert(inst.dst_val, (bx, thresh));
                    }
                }
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, res);
                    let k1_opt = state.expr_keys.get(&inst.src1_val).cloned().or_else(|| {
                        if a.iv.lo == a.iv.hi { Some(format!("c{}", a.iv.lo)) } else { None }
                    });
                    let k2_opt = state.expr_keys.get(&inst.src2_val).cloned().or_else(|| {
                        if b.iv.lo == b.iv.hi { Some(format!("c{}", b.iv.lo)) } else { None }
                    });
                    if let (Some(k1), Some(k2)) = (k1_opt, k2_opt) {
                        state.expr_keys.insert(inst.dst_val, format!("op{op}({k1},{k2})"));
                    }
                    if x == SsaOp::Add as u8 {
                        state.origins.insert(inst.dst_val, ValOrigin::Sum(inst.src1_val, inst.src2_val));
                        let dk = state.expr_keys.get(&inst.dst_val).cloned().unwrap_or_else(|| format!("__ssa:{}", inst.dst_val));
                        let a_key = state.origins.get(&inst.src1_val).and_then(origin_key)
                            .or_else(|| state.expr_keys.get(&inst.src1_val).cloned());
                        let b_key = state.origins.get(&inst.src2_val).and_then(origin_key)
                            .or_else(|| state.expr_keys.get(&inst.src2_val).cloned());
                        if let Some(ak) = a_key {
                            if b.iv.lo >= 0 {
                                let neg_lo = (-b.iv.lo).clamp(MIN_B, MAX_B);
                                state.add_diff(&ak, &dk, neg_lo);
                            }
                        }
                        if let Some(bk) = b_key {
                            if a.iv.lo >= 0 {
                                let neg_lo = (-a.iv.lo).clamp(MIN_B, MAX_B);
                                state.add_diff(&bk, &dk, neg_lo);
                            }
                        }
                    } else if x == SsaOp::Mul as u8 || x == SsaOp::BitAnd as u8 {
                        if x == SsaOp::Mul as u8 {
                            state.origins.insert(inst.dst_val, ValOrigin::Mul(inst.src1_val, inst.src2_val));
                        }
                        // Sound theorem: `(a * b) != 0 => a != 0 && b != 0`, and `(a & b) != 0 => a != 0 && b != 0`.
                        let mut deps: Vec<String> = Vec::new();
                        for sv in [inst.src1_val, inst.src2_val] {
                            if let Some(ValOrigin::Var(vn)) = state.origins.get(&sv) {
                                if !deps.contains(vn) && deps.len() < 8 {
                                    deps.push(vn.clone());
                                }
                            }
                            if let Some(sub) = state.val_nonzero_implies.get(&sv) {
                                for d in sub {
                                    if !deps.contains(d) && deps.len() < 8 {
                                        deps.push(d.clone());
                                    }
                                }
                            }
                        }
                        if !deps.is_empty() {
                            state.val_nonzero_implies.insert(inst.dst_val, deps);
                        }
                    }
                }
            }
            x if x == SsaOp::LogAnd as u8 || x == SsaOp::LogOr as u8 => {
                let a = state.get_val(inst.src1_val);
                let b = state.get_val(inst.src2_val);
                let res = if x == SsaOp::LogAnd as u8 {
                    if a.is_proven_zero() || b.is_proven_zero() { AbstractVal::from_const(0) }
                    else if a.is_proven_nonzero() && b.is_proven_nonzero() { AbstractVal::from_const(1) }
                    else { AbstractVal::from_interval(0, 1) }
                } else {
                    if a.is_proven_nonzero() || b.is_proven_nonzero() { AbstractVal::from_const(1) }
                    else if a.is_proven_zero() && b.is_proven_zero() { AbstractVal::from_const(0) }
                    else { AbstractVal::from_interval(0, 1) }
                };
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, res);
                    if x == SsaOp::LogAnd as u8 {
                        state.origins.insert(inst.dst_val, ValOrigin::LogAnd(inst.src1_val, inst.src2_val));
                    } else {
                        state.origins.insert(inst.dst_val, ValOrigin::LogOr(inst.src1_val, inst.src2_val));
                    }
                }
            }
            x if (x >= SsaOp::CmpLt as u8 && x <= SsaOp::CmpNe as u8) => {
                let a = state.get_val(inst.src1_val);
                let b = state.get_val(inst.src2_val);
                let res = eval_binop(op, a, b, false);
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, res);
                    state.origins.insert(
                        inst.dst_val,
                        ValOrigin::Cmp {
                            op,
                            lhs: inst.src1_val,
                            rhs: inst.src2_val,
                        },
                    );
                }
            }
            x if x == SsaOp::Select as u8 => {
                let cv = if inst.sym_id != SYM_NONE {
                    state.get_val(inst.sym_id)
                } else {
                    AbstractVal::TOP
                };
                let eval_in_refined = |base: &AbstractState, val_id: u32, cond_id: u32, branch_true: bool| -> AbstractVal {
                    let mut st_r = base.clone();
                    if cond_id != SYM_NONE {
                        refine_branch(&mut st_r, cond_id, branch_true, rel_summaries, 0);
                    }
                    if st_r.is_bottom {
                        return AbstractVal::BOTTOM;
                    }
                    match st_r.origins.get(&val_id) {
                        Some(ValOrigin::Var(vn)) => st_r.vars.get(vn).copied().unwrap_or_else(|| st_r.get_val(val_id)),
                        Some(ValOrigin::Field { base_var, field_key }) => {
                            let fk = if let Some(b) = base_var { format!("{b}::{field_key}") } else { field_key.clone() };
                            st_r.fields.get(&fk).copied().unwrap_or_else(|| st_r.get_val(val_id))
                        }
                        _ => {
                            let mut v = st_r.get_val(val_id);
                            if let Some(vk) = st_r.expr_keys.get(&val_id) {
                                for (oid, ok) in &st_r.expr_keys {
                                    if *oid != val_id && ok == vk {
                                        let ov = st_r.get_val(*oid);
                                        if ov.iv.lo > v.iv.lo { v.iv.lo = ov.iv.lo; }
                                        if ov.iv.hi < v.iv.hi { v.iv.hi = ov.iv.hi; }
                                        if ov.nonzero { v.nonzero = true; }
                                        v.reduce();
                                    }
                                }
                            }
                            v
                        }
                    }
                };
                let mut sel_msb: Option<(String, i64)> = None;
                let res = if cv.is_proven_nonzero() {
                    sel_msb = state.val_msb_cond.get(&inst.src1_val).cloned();
                    eval_in_refined(state, inst.src1_val, inst.sym_id, true)
                } else if cv.is_proven_zero() {
                    sel_msb = state.val_msb_cond.get(&inst.src2_val).cloned();
                    eval_in_refined(state, inst.src2_val, inst.sym_id, false)
                } else {
                    let tv = eval_in_refined(state, inst.src1_val, inst.sym_id, true);
                    let fv = eval_in_refined(state, inst.src2_val, inst.sym_id, false);
                    let m1 = state.val_msb_cond.get(&inst.src1_val).cloned();
                    let m2 = state.val_msb_cond.get(&inst.src2_val).cloned();
                    let cond_bm = state.val_byte_mask.get(&inst.sym_id).cloned();
                    let byte_nz_for = |bk: &str, th: i64| -> bool {
                        cond_bm.as_ref().is_some_and(|(cb, cs)| cb == bk && *cs == th)
                    };
                    match (m1, m2) {
                        (Some((b1, t1)), Some((b2, t2))) if b1 == b2 => {
                            let eff_t1 = if tv.iv.lo >= t1 || byte_nz_for(&b1, t1) { 0 } else { t1 };
                            let eff_t2 = if fv.iv.lo >= t2 { 0 } else { t2 };
                            sel_msb = Some((b1, eff_t1.max(eff_t2)));
                        }
                        (Some((b1, t1)), None) if fv.iv.hi < MAX_B => {
                            let eff_t1 = if tv.iv.lo >= t1 || byte_nz_for(&b1, t1) { 0 } else { t1 };
                            sel_msb = Some((b1, eff_t1.max(fv.iv.hi.saturating_add(1))));
                        }
                        (None, Some((b2, t2))) if tv.iv.hi < MAX_B => {
                            let eff_t2 = if fv.iv.lo >= t2 { 0 } else { t2 };
                            sel_msb = Some((b2, eff_t2.max(tv.iv.hi.saturating_add(1))));
                        }
                        _ => {}
                    }
                    if inst.dst_val != SYM_NONE && inst.sym_id != SYM_NONE {
                        if let Some(ValOrigin::Var(cv_name)) = state.origins.get(&inst.sym_id).cloned() {
                            state.val_select_implies.insert(inst.dst_val, (cv_name, tv, fv));
                        } else if let Some(ValOrigin::LogNot(inner)) = state.origins.get(&inst.sym_id).cloned() {
                            if let Some(ValOrigin::Var(cv_name)) = state.origins.get(&inner).cloned() {
                                state.val_select_implies.insert(inst.dst_val, (cv_name, fv, tv));
                            }
                        }
                    }
                    tv.join(fv)
                };
                if inst.dst_val != SYM_NONE {
                    if let Some(mc) = sel_msb {
                        state.val_msb_cond.insert(inst.dst_val, mc);
                    }
                }
                if inst.dst_val != SYM_NONE {
                    state.vals.insert(inst.dst_val, res);
                    if inst.sym_id != SYM_NONE {
                        if let Some(ValOrigin::Cmp { op: cop, lhs, rhs }) = state.origins.get(&inst.sym_id).cloned() {
                            let kl = state.origins.get(&lhs).and_then(origin_key);
                            let kr = state.origins.get(&rhs).and_then(origin_key);
                            let k1 = state.origins.get(&inst.src1_val).and_then(origin_key);
                            let k2 = state.origins.get(&inst.src2_val).and_then(origin_key);
                            let same_pair = ((lhs == inst.src1_val && rhs == inst.src2_val)
                                    || (lhs == inst.src2_val && rhs == inst.src1_val))
                                || (kl.is_some() && kr.is_some()
                                    && ((kl == k1 && kr == k2) || (kl == k2 && kr == k1)));
                            if (cop == SsaOp::CmpLt as u8 || cop == SsaOp::CmpLe as u8) && same_pair {
                                let mut ubs = Vec::new();
                                if let Some(k1) = state.origins.get(&inst.src1_val).and_then(origin_key) {
                                    ubs.push(k1);
                                }
                                if let Some(k2) = state.origins.get(&inst.src2_val).and_then(origin_key) {
                                    if !ubs.contains(&k2) {
                                        ubs.push(k2);
                                    }
                                }
                                if !ubs.is_empty() {
                                    state.origins.insert(inst.dst_val, ValOrigin::MinOf(ubs));
                                }
                            }
                        }
                    }
                }
            }
            x if x == SsaOp::CallArg as u8 => {
                let call_dst = inst.src1_val;
                let arg_idx = inst.const_val.max(0) as u16;
                if call_dst != SYM_NONE {
                    state
                        .pending_call_arg_vals
                        .entry(call_dst)
                        .or_default()
                        .push((arg_idx, inst.src2_val));
                    if !sym.is_empty() {
                        state
                            .pending_call_out_args
                            .entry(call_dst)
                            .or_default()
                            .push((arg_idx, sym.to_string()));
                        state
                            .pending_call_explicit_out_args
                            .entry(call_dst)
                            .or_default()
                            .insert(arg_idx);
                    } else if let Some(ValOrigin::Var(vn)) = state.origins.get(&inst.src2_val).cloned() {
                        state
                            .pending_call_out_args
                            .entry(call_dst)
                            .or_default()
                            .push((arg_idx, vn));
                    }
                }
            }
            x if x == SsaOp::Call as u8 => {
                let out_args = state
                    .pending_call_out_args
                    .remove(&inst.dst_val)
                    .unwrap_or_default();
                let explicit_out_args = state
                    .pending_call_explicit_out_args
                    .remove(&inst.dst_val)
                    .unwrap_or_default();
                let arg_vals = state.pending_call_arg_vals.remove(&inst.dst_val).unwrap_or_default();
                if let Some(ref mut collector) = call_arg_collector {
                    if !sym.is_empty() {
                        for (aidx, aval_id) in &arg_vals {
                            let av = state.get_val(*aval_id);
                            collector
                                .entry((sym.to_string(), *aidx))
                                .and_modify(|cur| *cur = cur.join(av))
                                .or_insert(av);
                        }
                    }
                }
                if let Some(ref mut fcollector) = call_arg_field_collector {
                    if !sym.is_empty() {
                        for (aidx, var_name) in &out_args {
                            let prefix = format!("{var_name}::");
                            for (fk, &fv) in &state.fields {
                                if let Some(fsuf) = fk.strip_prefix(&prefix) {
                                    fcollector
                                        .entry((sym.to_string(), *aidx, fsuf.to_string()))
                                        .and_modify(|cur| *cur = cur.join(fv))
                                        .or_insert(fv);
                                }
                            }
                        }
                        // Callback-argument field forwarding (e.g. `POOL_add(pool, worker_cb, &data)`, `pthread_create(..., cb, &ctx)`)
                        for (aidx, aval_id) in &arg_vals {
                            if let Some(ValOrigin::Var(cb_fn)) = state.origins.get(aval_id) {
                                if rel_summaries.analyzed_fns.contains(cb_fn) || rel_summaries.analyzed_fns.contains(&format!("{}::{cb_fn}", shard.tu_name)) {
                                    if let Some((_, data_var)) = out_args.iter().find(|(ni, _)| *ni == aidx + 1) {
                                        let prefix = format!("{data_var}::");
                                        for (fk, &fv) in &state.fields {
                                            if let Some(fsuf) = fk.strip_prefix(&prefix) {
                                                fcollector
                                                    .entry((cb_fn.clone(), 0, fsuf.to_string()))
                                                    .and_modify(|cur| *cur = cur.join(fv))
                                                    .or_insert(fv);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // Capture pre-call values before conservative kill so relational unchanged summaries can restore them
                let out_args_with_prev: Vec<(u16, String, Option<AbstractVal>, bool)> = out_args
                    .iter()
                    .map(|(idx, var_name)| {
                        let is_ao = arg_vals.iter().any(|(ai, vid)| ai == idx && state.val_is_addrof.contains(vid));
                        (*idx, var_name.clone(), state.vars.get(var_name).copied(), is_ao)
                    })
                    .collect();
                // Soundness: if a pointer parameter `p` (e.g. `char **end`) is forwarded to an inner call,
                // mark `*p` as potentially mutated (TOP) so `ret_*_unchanged_outs` never falsely assumes `*p` is unchanged!
                // Also clear `zero_inited_vars` if a freshly calloc'd pointer escapes to a non-readonly callee.
                let tu_sym = format!("{}::{sym}", shard.tu_name);
                let mod_entry = rel_summaries
                    .fn_mod_fields
                    .get(&tu_sym)
                    .or_else(|| rel_summaries.fn_mod_fields.get(sym));
                let is_ro_call = matches!(mod_entry, Some(Some(s)) if s.is_empty());
                if !is_ro_call {
                    state.zero_inited_vars.clear();
                }
                for (_, aval_id) in &arg_vals {
                    if let Some(ValOrigin::Var(aname)) = state.origins.get(aval_id).cloned() {
                        let dkey = format!("*{aname}");
                        state.vars.insert(dkey, AbstractVal::TOP);
                    }
                }
                // V2 Symbolic Heap: check & record deallocator calls (Double-Free & Freed state transition)
                let is_realloc_like = matches!(sym, "realloc" | "zrealloc" | "xrealloc" | "ngx_realloc");
                if !sym.is_empty() && !is_realloc_like {
                    let mut free_arg_indices: Vec<u16> = Vec::new();
                    if matches!(
                        sym,
                        "free" | "cfree" | "operator delete" | "operator delete[]"
                        | "zfree" | "sdsfree" | "ngx_free" | "curlx_free" | "curl_free"
                    ) {
                        free_arg_indices.push(0);
                    }
                    let is_analyzed = rel_summaries.analyzed_fns.contains(&tu_sym)
                        || rel_summaries.analyzed_fns.contains(sym);
                    if !is_analyzed {
                        if let Some(sums) = summaries {
                            if let Some(pidxs) = sums.frees_param.get(sym) {
                                for &pidx in pidxs {
                                    let p16 = pidx as u16;
                                    if !free_arg_indices.contains(&p16) {
                                        free_arg_indices.push(p16);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(cf_list) = rel_summaries
                        .cond_frees_arg
                        .get(&tu_sym)
                        .or_else(|| rel_summaries.cond_frees_arg.get(sym))
                    {
                        for &(fidx, cidx, free_when_nz) in cf_list {
                            if let Some(&(_, favid)) = arg_vals.iter().find(|(idx, _)| *idx == fidx) {
                                if let Some(ValOrigin::Var(fvar)) = state.origins.get(&favid).cloned() {
                                    let mut known_safe = false;
                                    if let Some(&(_, cavid)) = arg_vals.iter().find(|(idx, _)| *idx == cidx) {
                                        let cv = state.get_val(cavid);
                                        if (free_when_nz && cv.is_proven_zero()) || (!free_when_nz && cv.is_proven_nonzero()) {
                                            known_safe = true;
                                        } else if let Some(ValOrigin::Var(cvar)) = state.origins.get(&cavid).cloned() {
                                            state.heap_free_guards.insert(fvar.clone(), (cvar, free_when_nz));
                                        }
                                    }
                                    if !known_safe && state.get_heap_var(&fvar) == HeapState::Live {
                                        state.heap_vars.insert(fvar, HeapState::MaybeFreed);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(pidxs) = rel_summaries
                        .frees_arg
                        .get(&tu_sym)
                        .or_else(|| rel_summaries.frees_arg.get(sym))
                    {
                        for &p16 in pidxs {
                            if !free_arg_indices.contains(&p16) {
                                free_arg_indices.push(p16);
                            }
                        }
                    }
                    for fidx in free_arg_indices {
                        if let Some(&(_, aval_id)) = arg_vals.iter().find(|(idx, _)| *idx == fidx) {
                            let av = state.get_val(aval_id);
                            if av.is_proven_null() {
                                if record_verdicts && inst.cpg_node != SYM_NONE {
                                    merge_verdict(df_verdicts, inst.cpg_node, V2Verdict::MustSafe);
                                }
                                continue;
                            }
                            if let Some(orig) = state.origins.get(&aval_id).cloned() {
                                let (key, is_field, cur_hs) = match orig {
                                    ValOrigin::Var(vn) => {
                                        let h = state.get_heap_var(&vn);
                                        (Some(vn), false, h)
                                    }
                                    ValOrigin::Field { base_var, field_key } => {
                                        let fk = if let Some(b) = base_var { format!("{b}::{field_key}") } else { field_key };
                                        let h = state.get_heap_field(&fk);
                                        (Some(fk), true, h)
                                    }
                                    _ => (None, false, HeapState::Live),
                                };
                                if let Some(k) = key {
                                    if record_verdicts && inst.cpg_node != SYM_NONE {
                                        let dv = match cur_hs {
                                            HeapState::Freed => V2Verdict::MustBug,
                                            HeapState::MaybeFreed => V2Verdict::MayBug,
                                            HeapState::Live | HeapState::Bottom => V2Verdict::MustSafe,
                                        };
                                        merge_verdict(df_verdicts, inst.cpg_node, dv);
                                    }
                                    if !is_field {
                                        let mut conds = Vec::new();
                                        for (vn, vv) in &state.vars {
                                            if vn != &k && (vv.is_proven_nonzero() || vv.is_proven_zero()) {
                                                conds.push((vn.clone(), vv.is_proven_nonzero()));
                                                if conds.len() >= 4 { break; }
                                            }
                                        }
                                        if !conds.is_empty() {
                                            state.freed_under_cond.insert(k.clone(), conds);
                                        }
                                    }
                                    state.mark_heap_freed(&k, is_field);
                                }
                            }
                        }
                    }
                }
                // Soundness: any local variable passed by address `&x` may be mutated/reallocated by the callee!
                // Value-passed structs/scalars (`!explicit && !is_addrof`) cannot mutate caller storage.
                for (idx, var_name, _, is_ao) in &out_args_with_prev {
                    if *is_ao || explicit_out_args.contains(idx) {
                        state.kill_diffs_for(var_name);
                        state.vars.remove(var_name);
                        state.set_heap_live(var_name, false);
                    }
                }
                let is_pure_cpp_observer = inst.type_sym != SYM_NONE
                    && matches!(
                        sym,
                        "size" | "length" | "empty" | "capacity" | "get" | "data" | "c_str"
                        | "front" | "back" | "begin" | "end" | "cbegin" | "cend" | "at"
                        | "count" | "contains"
                    );
                // Mod/Ref-precise heap field invalidation: only kill fields the callee (transitively) modifies!
                if !is_pure_cpp_observer {
                    match mod_entry {
                        Some(Some(mod_set)) => {
                            if !mod_set.is_empty() {
                                state.fields.retain(|k, _| {
                                    !mod_set.iter().any(|mf| k == mf || k.ends_with(&format!("::{mf}")))
                                });
                                state.heap_fields.retain(|k, _| {
                                    !mod_set.iter().any(|mf| k == mf || k.ends_with(&format!("::{mf}")))
                                });
                            }
                        }
                        _ => {
                            let call_recv = if inst.type_sym != SYM_NONE {
                                shard.symbol_str(inst.type_sym)
                            } else {
                                ""
                            };
                            let unrelated_cpp_recv = !call_recv.is_empty() && call_recv != "this";
                            if unrelated_cpp_recv {
                                state.fields.retain(|k, _| k.starts_with("this::"));
                                state.heap_fields.retain(|k, _| k.starts_with("this::"));
                            } else {
                                state.fields.clear();
                                state.heap_fields.clear();
                            }
                            state.nonnull_exprs.clear();
                        }
                    }
                }

                // Standard and project assertion calls (`assert`, `*_assert`, `*Assert`, `CHECK`, etc.) refine their condition to truthy
                if (matches!(
                    sym,
                    "assert" | "__assert" | "DEBUGASSERT" | "CHECK" | "DCHECK" | "Q_ASSERT" | "g_assert"
                ) || ((sym.ends_with("_assert") || sym.ends_with("Assert")) && !sym.contains("static_assert") && !sym.contains("STATIC_ASSERT"))) {
                    if let Some(&(_, cond_vid)) = arg_vals.iter().find(|(idx, _)| *idx == 0) {
                        refine_branch(state, cond_vid, true, rel_summaries, 0);
                    }
                }

                // Check noreturn (Clang attribute, whole-program summary, or ISO C/POSIX standard noreturn)
                let is_noreturn = (inst.flags & SsaFlags::IS_NORETURN) != 0
                    || matches!(
                        sym,
                        "__assert_fail" | "__assert_rtn" | "_assert" | "_wassert"
                        | "abort" | "exit" | "_exit" | "_Exit" | "quick_exit"
                        | "errx" | "err" | "longjmp" | "siglongjmp" | "_longjmp" | "__longjmp_chk"
                        | "__builtin_trap" | "__builtin_unreachable"
                    )
                    || sym.ends_with("_abort")
                    || sym.ends_with("Abort")
                    || summaries.map_or(false, |s| s.noreturn_fns.contains(sym))
                    || rel_summaries.v2_noreturn_fns.contains(&tu_sym)
                    || rel_summaries.v2_noreturn_fns.contains(sym);
                if is_noreturn {
                    state.is_bottom = true;
                    break;
                }

                // V2 Taint Bounds Verification:
                // 1) Record any call-site non-pointer numeric argument proven non-negative & upper-bounded (1-CFA wrapper sanitization)
                // 2) Prove size/length argument of memory/alloc sinks is upper-bounded
                if record_verdicts && inst.cpg_node != SYM_NONE && !sym.is_empty() {
                    let is_svid_bounded = |svid: u32| -> bool {
                        let sv = state.get_val(svid);
                        if sv.ptr == PtrNullness::Null || sv.iv.lo < 0 {
                            return false;
                        }
                        if sv.iv.hi < MAX_B {
                            return true;
                        }
                        // Relational upper-bound check: e.g. `if (len > cap) return;` => `diffs[(len, cap)] <= 0`
                        if let Some(sk) = state.origins.get(&svid).and_then(origin_key) {
                            if state.diffs.iter().any(|((a, _), &c)| a == &sk && c <= 0) {
                                return true;
                            }
                        }
                        false
                    };
                    for &(aidx, svid) in &arg_vals {
                        if is_svid_bounded(svid) {
                            taint_bounded_call_args.insert((inst.cpg_node, aidx));
                        }
                    }
                    let size_arg_idxs: &[u16] = match sym {
                        "memcpy" | "memmove" | "memset" | "strncpy" | "strncat" | "bcopy" => &[2],
                        "malloc" | "alloca" | "ngx_palloc" | "ngx_alloc" | "zmalloc" => &[0],
                        "realloc" | "zrealloc" | "xrealloc" => &[1],
                        "calloc" | "zcalloc" | "xcalloc" => &[0, 1],
                        _ => &[],
                    };
                    if !size_arg_idxs.is_empty() {
                        let all_bounded = size_arg_idxs.iter().all(|&sidx| {
                            arg_vals
                                .iter()
                                .find(|(idx, _)| *idx == sidx)
                                .is_some_and(|&(_, svid)| is_svid_bounded(svid))
                        });
                        let len_arg_pos: Option<u16> = match sym {
                            "memcpy" | "memmove" | "memset" | "strncpy" | "strncat" | "bcopy" => Some(2),
                            "bzero" | "explicit_bzero" | "ngx_memzero" | "memzero" => Some(1),
                            _ => None,
                        };
                        let mut dst_alloc_matched = false;
                        let mut dst_alloc_oob = false;
                        if let Some(lpos) = len_arg_pos {
                            if let (Some(&(_, dst_svid)), Some(&(_, len_svid))) = (
                                arg_vals.iter().find(|(idx, _)| *idx == 0),
                                arg_vals.iter().find(|(idx, _)| *idx == lpos),
                            ) {
                                let len_v = state.get_val(len_svid);
                                // Check constant / stack array capacity first
                                let arr_cap_opt = state.val_array_cap.get(&dst_svid).copied().or_else(|| {
                                    match state.origins.get(&dst_svid) {
                                        Some(ValOrigin::Var(vn)) => state.array_caps.get(vn).copied(),
                                        _ => None,
                                    }
                                });
                                if let Some(arr_cap) = arr_cap_opt {
                                    if len_v.iv.lo >= 0 && len_v.iv.hi <= arr_cap {
                                        dst_alloc_matched = true;
                                    }
                                }
                                // Check symbolic heap capacity `(ck, extra)`
                                if !dst_alloc_matched && !dst_alloc_oob {
                                    let exact_cap = state.val_alloc_exact_cap.get(&dst_svid).cloned().or_else(|| {
                                        state.origins.get(&dst_svid).and_then(origin_key)
                                            .and_then(|dk| state.ptr_alloc_exact_cap.get(&dk).cloned())
                                    }).or_else(|| {
                                        state.val_alloc_size.get(&dst_svid).cloned().or_else(|| {
                                            state.origins.get(&dst_svid).and_then(origin_key)
                                                .and_then(|dk| state.ptr_alloc_size.get(&dk).cloned())
                                        }).map(|ck| (ck, 0))
                                    });
                                    if let Some((ck, extra)) = exact_cap {
                                        let len_k_opt = state.origins.get(&len_svid).and_then(origin_key)
                                            .or_else(|| state.expr_keys.get(&len_svid).cloned());
                                        if let Some(ValOrigin::Sum(s1, s2)) = state.origins.get(&len_svid).cloned() {
                                            let k1 = state.origins.get(&s1).and_then(origin_key);
                                            let k2 = state.origins.get(&s2).and_then(origin_key);
                                            let v1 = state.get_val(s1);
                                            let v2 = state.get_val(s2);
                                            if k1.as_deref() == Some(ck.as_str()) {
                                                if v2.iv.lo >= 0 && v2.iv.hi <= extra {
                                                    dst_alloc_matched = true;
                                                } else if v2.iv.lo > extra {
                                                    dst_alloc_oob = true;
                                                }
                                            } else if k2.as_deref() == Some(ck.as_str()) {
                                                if v1.iv.lo >= 0 && v1.iv.hi <= extra {
                                                    dst_alloc_matched = true;
                                                } else if v1.iv.lo > extra {
                                                    dst_alloc_oob = true;
                                                }
                                            }
                                        }
                                        if !dst_alloc_matched && !dst_alloc_oob {
                                            if let Some(lk) = len_k_opt {
                                                if (lk == ck && extra >= 0)
                                                    || state.diffs.get(&(lk.clone(), ck.clone())).is_some_and(|&c| c <= extra)
                                                {
                                                    dst_alloc_matched = true;
                                                } else if state.diffs.get(&(ck, lk)).is_some_and(|&c| c <= -(extra + 1)) {
                                                    dst_alloc_oob = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if dst_alloc_matched {
                            merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustSafe);
                        } else if dst_alloc_oob {
                            merge_verdict(oob_verdicts, inst.cpg_node, V2Verdict::MustBug);
                        }
                        if all_bounded || dst_alloc_matched {
                            taint_safe_calls.insert(inst.cpg_node);
                        }
                    }
                }
                // C++ receiver buffer-size tracking: `recv.init_size(n)` / `recv.resize(n)` -> `recv.data()`
                if inst.type_sym != SYM_NONE && !sym.is_empty() {
                    let recv = shard.symbol_str(inst.type_sym);
                    if !recv.is_empty() && recv != "<external_obj>" {
                        let rkey = format!("recv:{recv}");
                        let bare_m = sym.rsplit("::").next().unwrap_or(sym);
                        if matches!(bare_m, "init_size" | "resize" | "reserve" | "assign" | "reallocate") {
                            if let Some(&(_, cap_svid)) = arg_vals.first() {
                                if let Some(cap_k) = state.origins.get(&cap_svid).and_then(origin_key)
                                    .or_else(|| state.expr_keys.get(&cap_svid).cloned())
                                {
                                    state.ptr_alloc_size.insert(rkey, cap_k.clone());
                                    state.ptr_alloc_exact_cap.insert(format!("recv_exact:{recv}"), (cap_k, 0));
                                }
                            }
                        } else if matches!(bare_m, "data" | "c_str" | "begin") && inst.dst_val != SYM_NONE {
                            if let Some(cap_k) = state.ptr_alloc_size.get(&rkey).cloned() {
                                state.val_alloc_size.insert(inst.dst_val, cap_k.clone());
                                state.val_alloc_exact_cap.insert(inst.dst_val, (cap_k, 0));
                            }
                        }
                    }
                }
                // Record allocated buffer capacity for `dst = alloc(..., cap)` during fixpoint & verdict passes
                if inst.dst_val != SYM_NONE && !sym.is_empty() {
                    let alloc_cap_idx: Option<u16> = match sym {
                        "malloc" | "alloca" | "zmalloc" | "xmalloc" | "ngx_alloc" | "calloc" | "zcalloc" | "xcalloc"
                        | "allocate" => Some(0),
                        "realloc" | "zrealloc" | "xrealloc" | "ngx_palloc" | "ngx_pnalloc"
                        | "ngx_pcalloc" | "ngx_pmemalign" => Some(1),
                        _ if sym.ends_with("::allocate") => Some(0),
                        _ if rel_summaries.alloc_wrappers.contains(sym)
                            || rel_summaries.alloc_fn_fields.contains(sym)
                            || rel_summaries.alloc_fn_fields.contains(sym.rsplit(['.', '>', ':']).next().unwrap_or(sym)) =>
                        {
                            if arg_vals.len() == 1 {
                                Some(0)
                            } else if arg_vals.len() == 2 {
                                Some(1)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(cidx) = alloc_cap_idx {
                        if let Some(&(_, cap_svid)) = arg_vals.iter().find(|(idx, _)| *idx == cidx) {
                            let eff_svid = match state.origins.get(&cap_svid).cloned() {
                                Some(ValOrigin::Mul(m1, m2)) if state.val_is_sizeof.contains(&m2) => m1,
                                Some(ValOrigin::Mul(m1, m2)) if state.val_is_sizeof.contains(&m1) => m2,
                                _ => cap_svid,
                            };
                            let eff_v = state.get_val(eff_svid);
                            if eff_v.iv.lo == eff_v.iv.hi && eff_v.iv.lo > 0 && eff_v.iv.lo <= (1 << 28) {
                                state.val_array_cap.insert(inst.dst_val, eff_v.iv.lo);
                            }
                            if let Some(cap_k) = state.origins.get(&eff_svid).and_then(origin_key) {
                                state.val_alloc_size.insert(inst.dst_val, cap_k.clone());
                                state.val_alloc_exact_cap.insert(inst.dst_val, (cap_k, 0));
                            } else if let Some(ValOrigin::Sum(s1, s2)) = state.origins.get(&eff_svid).cloned() {
                                let v1 = state.get_val(s1);
                                let v2 = state.get_val(s2);
                                if v1.iv.lo >= 0 && v2.iv.lo >= 0 {
                                    if let Some(k2) = state.origins.get(&s2).and_then(origin_key) {
                                        state.val_alloc_size.insert(inst.dst_val, k2.clone());
                                        if v1.iv.lo == v1.iv.hi && v1.iv.lo >= 0 {
                                            state.val_alloc_exact_cap.insert(inst.dst_val, (k2, v1.iv.lo));
                                        }
                                    } else if let Some(k1) = state.origins.get(&s1).and_then(origin_key) {
                                        state.val_alloc_size.insert(inst.dst_val, k1.clone());
                                        if v2.iv.lo == v2.iv.hi && v2.iv.lo >= 0 {
                                            state.val_alloc_exact_cap.insert(inst.dst_val, (k1, v2.iv.lo));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // Determine return value abstract state
                let is_cpp_nonnull_factory = sym == "make_unique"
                    || sym == "make_shared"
                    || sym.ends_with("::make_unique")
                    || sym.ends_with("::make_shared");
                let mut ret_val = if (inst.flags & SsaFlags::IS_NONNULL_ALLOC) != 0
                    || is_cpp_nonnull_factory
                    || summaries.map_or(false, |s| s.nonnull_returns.contains(sym))
                {
                    AbstractVal::nonnull_ptr()
                } else if (inst.flags & SsaFlags::IS_NULLABLE_ALLOC) != 0
                    || rel_summaries.alloc_wrappers.contains(sym)
                    || rel_summaries.alloc_fn_fields.contains(sym)
                    || rel_summaries.alloc_fn_fields.contains(sym.rsplit(['.', '>', ':']).next().unwrap_or(sym))
                {
                    AbstractVal::maybe_null_ptr()
                } else if let Some(&rv) = rel_summaries
                    .return_vals
                    .get(&tu_sym)
                    .or_else(|| rel_summaries.return_vals.get(sym))
                {
                    rv
                } else {
                    let mut base = if is_unsigned {
                        AbstractVal::unsigned_top()
                    } else {
                        AbstractVal::TOP
                    };
                    if is_ptr && summaries.map_or(false, |s| s.nonnull_returns.contains(sym)) {
                        base.ptr = PtrNullness::NonNull;
                    }
                    if summaries.map_or(false, |s| s.returns_nonzero.contains(sym)) {
                        base.nonzero = true;
                    }
                    base.reduce();
                    base
                };
                if is_unsigned && ret_val.iv.lo < 0 {
                    if ret_val.iv.hi < 0 {
                        let nz = ret_val.nonzero || ret_val.iv.hi < 0;
                        ret_val = AbstractVal::unsigned_top();
                        ret_val.nonzero = nz;
                        ret_val.reduce();
                    } else {
                        ret_val.iv.lo = 0;
                        ret_val.iv.hi = MAX_B;
                        ret_val.reduce();
                    }
                }

                // 1-CFA Context-Sensitive Callee Specialization (small intra-TU callees with refined call-site args)
                if !sym.is_empty() && !arg_vals.is_empty() && !ret_val.is_proven_nonzero() {
                    if let Some(ref mut cfa) = cfa_ctx {
                        if cfa.depth < 2 && cfa.cache.len() < 512 {
                            let target_id = cfa
                                .fn_name_to_id
                                .get(&tu_sym)
                                .or_else(|| cfa.fn_name_to_id.get(sym))
                                .copied();
                            if let Some(callee_id) = target_id {
                                if let Some(cblocks) = cfa.fn_blocks.get(&callee_id) {
                                    if !cblocks.is_empty() && cblocks.len() <= 24 {
                                        let mut ov_map: FxHashMap<u16, AbstractVal> = FxHashMap::default();
                                        let mut key_args: Vec<(u16, i64, i64, bool, u8)> = Vec::new();
                                        let mut has_refined = false;
                                        for &(aidx, avid) in &arg_vals {
                                            let av = state.get_val(avid);
                                            if av != AbstractVal::TOP && !av.is_bottom() {
                                                has_refined = true;
                                                ov_map.insert(aidx, av);
                                                key_args.push((aidx, av.iv.lo, av.iv.hi, av.nonzero, ptr_tag(av.ptr)));
                                            }
                                        }
                                        if has_refined {
                                            key_args.sort_unstable_by_key(|k| k.0);
                                            let ckey = (callee_id, key_args);
                                            let spec_ret = if let Some(&cached) = cfa.cache.get(&ckey) {
                                                cached
                                            } else {
                                                let cedges = cfa.fn_edges.get(&callee_id).map(|v| v.as_slice()).unwrap_or(&[]);
                                                cfa.depth += 1;
                                                let (_, rstates) = analyze_function_ssa_core(
                                                    shard,
                                                    callee_id,
                                                    cblocks,
                                                    cedges,
                                                    summaries,
                                                    rel_summaries,
                                                    Some(&ov_map),
                                                    Some(&mut **cfa),
                                                    None,
                                                    None,
                                                    None,
                                                );
                                                cfa.depth -= 1;
                                                let mut j = AbstractVal::BOTTOM;
                                                for (rv, _) in &rstates {
                                                    j = j.join(*rv);
                                                }
                                                let res_v = if j.is_bottom() { AbstractVal::TOP } else { j };
                                                cfa.cache.insert(ckey, res_v);
                                                res_v
                                            };
                                            if !spec_ret.is_bottom() && spec_ret != AbstractVal::TOP {
                                                if spec_ret.iv.lo > ret_val.iv.lo { ret_val.iv.lo = spec_ret.iv.lo; }
                                                if spec_ret.iv.hi < ret_val.iv.hi { ret_val.iv.hi = spec_ret.iv.hi; }
                                                if spec_ret.nonzero { ret_val.nonzero = true; }
                                                if spec_ret.ptr == PtrNullness::NonNull && matches!(ret_val.ptr, PtrNullness::Top | PtrNullness::MaybeNull) {
                                                    ret_val.ptr = PtrNullness::NonNull;
                                                }
                                                ret_val.reduce();
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if matches!(sym, "abs" | "labs" | "llabs") {
                    if let Some(&(_, a0)) = arg_vals.iter().find(|(idx, _)| *idx == 0) {
                        let av0 = state.get_val(a0);
                        ret_val = if av0.is_proven_nonzero() {
                            AbstractVal::from_interval(1, MAX_B)
                        } else {
                            AbstractVal::from_interval(0, MAX_B)
                        };
                    }
                }
                let cpp_recv = if inst.type_sym != SYM_NONE {
                    shard.symbol_str(inst.type_sym)
                } else {
                    ""
                };
                if !cpp_recv.is_empty() {
                    match sym {
                        "reset" => {
                            if arg_vals.is_empty()
                                || arg_vals.first().is_some_and(|&(_, av)| av == SYM_NONE || state.get_val(av).is_proven_null())
                            {
                                state.set_var(cpp_recv, AbstractVal::null_ptr());
                            } else if arg_vals.first().is_some_and(|&(_, av)| state.get_val(av).is_proven_nonnull()) {
                                state.set_var(cpp_recv, AbstractVal::nonnull_ptr());
                            }
                        }
                        "push_back" | "emplace_back" => {
                            let fkey = format!("{cpp_recv}::size");
                            let mut av = state.fields.get(&fkey).copied().unwrap_or(AbstractVal::unsigned_top());
                            av.iv.lo = av.iv.lo.max(1);
                            av.nonzero = true;
                            av.reduce();
                            state.fields.insert(fkey, av);
                        }
                        "clear" => {
                            state.fields.insert(format!("{cpp_recv}::size"), AbstractVal::from_const(0));
                        }
                        _ => {}
                    }
                }
                if inst.dst_val != SYM_NONE {
                    let mut final_ret = ret_val;
                    let mut cpp_handled = false;
                    if !cpp_recv.is_empty() {
                        match sym {
                            "size" | "length" => {
                                let fkey = format!("{cpp_recv}::size");
                                final_ret = state.fields.get(&fkey).copied().unwrap_or(AbstractVal::unsigned_top());
                                state.origins.insert(
                                    inst.dst_val,
                                    ValOrigin::Field {
                                        base_var: Some(cpp_recv.to_string()),
                                        field_key: "size".to_string(),
                                    },
                                );
                                cpp_handled = true;
                            }
                            "empty" => {
                                final_ret = AbstractVal::from_interval(0, 1);
                                state.origins.insert(inst.dst_val, ValOrigin::EmptyCall(cpp_recv.to_string()));
                                cpp_handled = true;
                            }
                            "get" => {
                                final_ret = state.vars.get(cpp_recv).copied().unwrap_or(ret_val);
                                state.origins.insert(inst.dst_val, ValOrigin::Var(cpp_recv.to_string()));
                                cpp_handled = true;
                            }
                            "has_value" => {
                                final_ret = AbstractVal::from_interval(0, 1);
                                state.origins.insert(inst.dst_val, ValOrigin::Var(cpp_recv.to_string()));
                                cpp_handled = true;
                            }
                            "c_str" => {
                                final_ret = AbstractVal::nonnull_ptr();
                                cpp_handled = true;
                            }
                            "release" => {
                                final_ret = state.vars.get(cpp_recv).copied().unwrap_or(ret_val);
                                state.vars.insert(cpp_recv.to_string(), AbstractVal::null_ptr());
                                cpp_handled = true;
                            }
                            _ => {}
                        }
                    }
                    let is_custom_alloc_wrap = rel_summaries.alloc_wrappers.contains(sym)
                        || rel_summaries.alloc_fn_fields.contains(sym);
                    let is_user_nullable = (inst.flags & SsaFlags::IS_NULLABLE_ALLOC) == 0
                        && !is_custom_alloc_wrap
                        && final_ret.ptr != PtrNullness::NonNull
                        && (final_ret.ptr == PtrNullness::MaybeNull
                            || summaries.map_or(false, |s| s.nullable_returns.contains(sym)));
                    if is_user_nullable {
                        if matches!(final_ret.ptr, PtrNullness::Top) {
                            final_ret.ptr = PtrNullness::MaybeNull;
                            final_ret.reduce();
                        }
                        state.val_nullable_ret.insert(inst.dst_val);
                    }
                    state.vals.insert(inst.dst_val, final_ret);
                    let _ = cpp_handled;
                    let track_calloc = matches!(sym, "calloc" | "zcalloc" | "xcalloc" | "ngx_pcalloc" | "ngx_calloc");
                    let has_ret_fields = rel_summaries.return_field_vals.contains_key(&tu_sym)
                        || rel_summaries.return_field_vals.contains_key(sym);
                    if !sym.is_empty() && (!out_args.is_empty() || track_calloc || has_ret_fields) {
                        let callee_key = if rel_summaries.ret_zero_nonnull_outs.contains_key(&tu_sym)
                            || rel_summaries.ret_nonzero_nonnull_outs.contains_key(&tu_sym)
                            || rel_summaries.ret_zero_unchanged_outs.contains_key(&tu_sym)
                            || rel_summaries.ret_nonzero_unchanged_outs.contains_key(&tu_sym)
                            || rel_summaries.ret_nonzero_param_vals.contains_key(&tu_sym)
                            || rel_summaries.ret_zero_param_vals.contains_key(&tu_sym)
                            || rel_summaries.ret_nonzero_param_fields.contains_key(&tu_sym)
                            || rel_summaries.ret_zero_param_fields.contains_key(&tu_sym)
                            || rel_summaries.return_field_vals.contains_key(&tu_sym)
                        {
                            tu_sym.clone()
                        } else {
                            sym.to_string()
                        };
                        state.origins.insert(
                            inst.dst_val,
                            ValOrigin::CallRet {
                                callee: callee_key,
                                out_args: out_args_with_prev,
                                var: None,
                            },
                        );
                    }
                }
            }
            x if x == SsaOp::Assume as u8 => {
                if inst.src1_val != SYM_NONE {
                    refine_branch(state, inst.src1_val, true, rel_summaries, 0);
                }
            }
            x if x == SsaOp::Branch as u8 || x == SsaOp::Switch as u8 => {
                term_cond = Some((op, inst.src1_val));
            }
            x if x == SsaOp::Return as u8 => {
                if let Some(ref mut rs) = return_states {
                    let rv = state.get_val(inst.src1_val);
                    let mut snap = state.vars.clone();
                    let ret_var_opt = if inst.src1_val != SYM_NONE {
                        match state.origins.get(&inst.src1_val) {
                            Some(ValOrigin::Var(rv_name)) => Some(rv_name.clone()),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    for (fk, &fv) in &state.fields {
                        if let Some((b, rest)) = fk.split_once("::") {
                            snap.insert(format!("__field::{b}::{rest}"), fv);
                            if ret_var_opt.as_deref() == Some(b) {
                                snap.insert(format!("__ret_field::{rest}"), fv);
                            }
                        }
                    }
                    rs.push((rv, snap));
                }
            }
            _ => {}
        }
    }

    term_cond
}

fn merge_verdict(map: &mut FxHashMap<u32, V2Verdict>, node: u32, v: V2Verdict) {
    match map.get(&node).copied() {
        None => {
            map.insert(node, v);
        }
        Some(V2Verdict::MustBug) => {}
        Some(V2Verdict::MayBug) => {
            if v == V2Verdict::MustBug {
                map.insert(node, V2Verdict::MustBug);
            }
        }
        Some(V2Verdict::MustSafe) => {
            if v != V2Verdict::MustSafe {
                map.insert(node, v);
            }
        }
    }
}

/// Runs V2 Reduced-Product Abstract Interpretation on a single function's SSA CFG.
pub fn analyze_function_ssa(
    shard: &TuShard,
    fn_id: u32,
    blocks: &[&SsaBlockMeta],
    edges: &[&SsaEdgeMeta],
    summaries: Option<&FunctionSummaries>,
    rel_summaries: &V2RelationalSummaries,
) -> (V2FunctionVerdicts, Vec<(AbstractVal, FxHashMap<String, AbstractVal>)>) {
    analyze_function_ssa_with_collector(shard, fn_id, blocks, edges, summaries, rel_summaries, None, None, None, None)
}

fn analyze_function_ssa_with_collector(
    shard: &TuShard,
    fn_id: u32,
    blocks: &[&SsaBlockMeta],
    edges: &[&SsaEdgeMeta],
    summaries: Option<&FunctionSummaries>,
    rel_summaries: &V2RelationalSummaries,
    cfa_ctx: Option<&mut OneCfaCtx<'_>>,
    call_arg_collector: Option<&mut FxHashMap<(String, u16), AbstractVal>>,
    call_arg_field_collector: Option<&mut FxHashMap<(String, u16, String), AbstractVal>>,
    field_write_collector: Option<&mut FxHashMap<String, AbstractVal>>,
) -> (V2FunctionVerdicts, Vec<(AbstractVal, FxHashMap<String, AbstractVal>)>) {
    analyze_function_ssa_core(
        shard,
        fn_id,
        blocks,
        edges,
        summaries,
        rel_summaries,
        None,
        cfa_ctx,
        call_arg_collector,
        call_arg_field_collector,
        field_write_collector,
    )
}

fn analyze_function_ssa_core(
    shard: &TuShard,
    fn_id: u32,
    blocks: &[&SsaBlockMeta],
    edges: &[&SsaEdgeMeta],
    summaries: Option<&FunctionSummaries>,
    rel_summaries: &V2RelationalSummaries,
    param_overrides: Option<&FxHashMap<u16, AbstractVal>>,
    mut cfa_ctx: Option<&mut OneCfaCtx<'_>>,
    mut call_arg_collector: Option<&mut FxHashMap<(String, u16), AbstractVal>>,
    mut call_arg_field_collector: Option<&mut FxHashMap<(String, u16, String), AbstractVal>>,
    mut field_write_collector: Option<&mut FxHashMap<String, AbstractVal>>,
) -> (V2FunctionVerdicts, Vec<(AbstractVal, FxHashMap<String, AbstractVal>)>) {
    let mut verdicts = V2FunctionVerdicts::default();
    let mut return_states = Vec::new();
    if blocks.is_empty() {
        return (verdicts, return_states);
    }
    verdicts.has_ssa_ir = true;

    let mut block_map: FxHashMap<u32, &SsaBlockMeta> = FxHashMap::default();
    let mut entry_bid: Option<u32> = None;
    for &b in blocks {
        block_map.insert(b.block_id, b);
        if b.is_entry != 0 {
            entry_bid = Some(b.block_id);
        }
    }
    let Some(entry_id) = entry_bid else {
        return (verdicts, return_states);
    };

    let mut adj: FxHashMap<u32, Vec<&SsaEdgeMeta>> = FxHashMap::default();
    for &e in edges {
        adj.entry(e.src_block).or_default().push(e);
    }

    // Detect CFG loop headers (targets of DFS back-edges) AND compute Reverse Post-Order (RPO)
    // so widening is ONLY applied at loop headers and chaotic iteration converges in O(loop_depth) passes.
    let mut loop_headers: FxHashSet<u32> = FxHashSet::default();
    let mut postorder: Vec<u32> = Vec::with_capacity(blocks.len());
    {
        let mut color: FxHashMap<u32, u8> = FxHashMap::default(); // 1=visiting, 2=done
        let mut stack: Vec<(u32, usize)> = vec![(entry_id, 0)];
        color.insert(entry_id, 1);
        while let Some((u, idx)) = stack.last_mut() {
            let u_id = *u;
            let nbrs = adj.get(&u_id).map(|v| v.as_slice()).unwrap_or(&[]);
            if *idx < nbrs.len() {
                let dst = nbrs[*idx].dst_block;
                *idx += 1;
                match color.get(&dst).copied().unwrap_or(0) {
                    0 => {
                        color.insert(dst, 1);
                        stack.push((dst, 0));
                    }
                    1 => {
                        loop_headers.insert(dst);
                    }
                    _ => {}
                }
            } else {
                color.insert(u_id, 2);
                postorder.push(u_id);
                stack.pop();
            }
        }
    }
    let mut rpo_rank: FxHashMap<u32, usize> = FxHashMap::default();
    for (i, &bid) in postorder.iter().rev().enumerate() {
        rpo_rank.insert(bid, i);
    }

    let mut in_states: FxHashMap<u32, AbstractState> = FxHashMap::default();
    in_states.insert(entry_id, AbstractState::top());

    let mut worklist: std::collections::BinaryHeap<std::cmp::Reverse<(usize, u32)>> =
        std::collections::BinaryHeap::new();
    let mut in_queue: FxHashSet<u32> = FxHashSet::default();
    worklist.push(std::cmp::Reverse((0, entry_id)));
    in_queue.insert(entry_id);

    let mut visit_count: FxHashMap<u32, u32> = FxHashMap::default();
    let max_steps = (blocks.len() * 32).clamp(128, 12000);
    let mut steps = 0usize;

    // Phase 1: Fixpoint iteration in RPO with loop-header-only widening
    while let Some(std::cmp::Reverse((_, bid))) = worklist.pop() {
        in_queue.remove(&bid);
        steps += 1;
        if steps > max_steps {
            break;
        }
        let Some(&blk) = block_map.get(&bid) else { continue };
        let Some(mut st) = in_states.get(&bid).cloned() else { continue };
        if st.is_bottom {
            continue;
        }
        // Clear per-block SSA temporary values before re-evaluating block
        st.vals.clear();
        st.val_alloc_size.clear();
        st.val_alloc_exact_cap.clear();
        st.val_array_cap.clear();
        st.val_is_sizeof.clear();
        st.val_is_addrof.clear();
        st.val_shifted_var.clear();
        st.val_log2_src.clear();
        st.val_msb_cond.clear();
        st.val_byte_mask.clear();
        st.val_select_implies.clear();
        st.origins.clear();
        st.pending_call_out_args.clear();
        st.pending_call_explicit_out_args.clear();
        st.pending_call_arg_vals.clear();
        st.val_narrow_cast_reason.clear();
        st.expr_keys.clear();

        let start = blk.inst_start as usize;
        let end = (start + blk.inst_count as usize).min(shard.ssa_insts.len());
        let insts = &shard.ssa_insts[start..end];

        let mut dummy_div = FxHashMap::default();
        let mut dummy_null = FxHashMap::default();
        let mut dummy_uaf = FxHashMap::default();
        let mut dummy_df = FxHashMap::default();
        let mut dummy_oob = FxHashMap::default();
        let mut dummy_null_ret = FxHashSet::default();
        let mut dummy_taint = FxHashSet::default();
    let mut dummy_bounded_args = FxHashSet::default();
        let term = step_block(
            shard,
            insts,
            &mut st,
            summaries,
            rel_summaries,
            false,
            &mut dummy_div,
            &mut dummy_null,
            &mut dummy_uaf,
            &mut dummy_df,
            &mut dummy_oob,
            &mut dummy_null_ret,
            &mut dummy_taint,
            &mut dummy_bounded_args,
            param_overrides,
            cfa_ctx.as_deref_mut(),
            None,
            None,
            None,
            None,
            None,
            None,
        );

        if st.is_bottom {
            continue;
        }

        if let Some(out_edges) = adj.get(&bid) {
            let sw_cases: Vec<i64> = if matches!(term, Some((top, _)) if top == SsaOp::Switch as u8) {
                out_edges.iter().filter(|e| e.edge_kind == 3 && e.case_val != NO_INT_VAL).map(|e| e.case_val).collect()
            } else {
                Vec::new()
            };
            for &edge in out_edges {
                let mut edge_st = st.clone();
                if let Some((top, cval)) = term {
                    if top == SsaOp::Branch as u8 {
                        if edge.edge_kind == 1 {
                            refine_branch(&mut edge_st, cval, true, rel_summaries, 0);
                        } else if edge.edge_kind == 2 {
                            refine_branch(&mut edge_st, cval, false, rel_summaries, 0);
                        }
                    } else if top == SsaOp::Switch as u8 {
                        if edge.edge_kind == 3 && edge.case_val != NO_INT_VAL {
                            if let Some(orig) = edge_st.origins.get(&cval).cloned() {
                                refine_origin_with_val(&mut edge_st, &orig, |av| {
                                    *av = AbstractVal::from_const(edge.case_val);
                                });
                            }
                        } else if !sw_cases.is_empty() {
                            if let Some(orig) = edge_st.origins.get(&cval).cloned() {
                                refine_origin_with_val(&mut edge_st, &orig, |av| {
                                    if sw_cases.contains(&0) {
                                        av.nonzero = true;
                                    }
                                    loop {
                                        let mut moved = false;
                                        if av.iv.lo <= av.iv.hi && sw_cases.contains(&av.iv.lo) {
                                            av.iv.lo = av.iv.lo.saturating_add(1);
                                            moved = true;
                                        }
                                        if av.iv.lo <= av.iv.hi && sw_cases.contains(&av.iv.hi) {
                                            av.iv.hi = av.iv.hi.saturating_sub(1);
                                            moved = true;
                                        }
                                        if !moved { break; }
                                    }
                                });
                            }
                        }
                    }
                }
                if edge_st.is_bottom {
                    continue;
                }
                let dst = edge.dst_block;
                let vc = visit_count.entry(dst).or_insert(0);
                let widen_delay = if blocks.len() <= 24 { 12 } else { 4 };
                let widen = loop_headers.contains(&dst) && *vc >= widen_delay;
                let changed = match in_states.get_mut(&dst) {
                    None => {
                        in_states.insert(dst, edge_st);
                        true
                    }
                    Some(existing) => existing.join_from(&edge_st, widen),
                };
                if changed {
                    *vc += 1;
                    if in_queue.insert(dst) {
                        let rk = rpo_rank.get(&dst).copied().unwrap_or(usize::MAX);
                        worklist.push(std::cmp::Reverse((rk, dst)));
                    }
                }
            }
        }
    }

    // Phase 1b: 1-Pass Sound Narrowing (Tarski descending iteration `X' = F(X)`)
    // Recovers tight loop-header & decrement-loop bounds lost during widening without losing soundness.
    if visit_count.values().any(|&c| c >= 3) {
        let mut narrow_in: FxHashMap<u32, AbstractState> = FxHashMap::default();
        narrow_in.insert(entry_id, AbstractState::top());
        for &blk in blocks {
            let Some(mut st) = in_states.get(&blk.block_id).cloned() else { continue };
            if st.is_bottom {
                continue;
            }
            st.vals.clear();
        st.val_alloc_size.clear();
        st.val_alloc_exact_cap.clear();
        st.val_array_cap.clear();
        st.val_is_sizeof.clear();
        st.val_is_addrof.clear();
        st.val_shifted_var.clear();
        st.val_log2_src.clear();
        st.val_msb_cond.clear();
        st.val_byte_mask.clear();
        st.val_select_implies.clear();
            st.origins.clear();
            st.pending_call_out_args.clear();
            st.pending_call_explicit_out_args.clear();
            st.pending_call_arg_vals.clear();
            st.val_narrow_cast_reason.clear();
        st.expr_keys.clear();
            let start = blk.inst_start as usize;
            let end = (start + blk.inst_count as usize).min(shard.ssa_insts.len());
            let insts = &shard.ssa_insts[start..end];
            let mut dummy_div = FxHashMap::default();
            let mut dummy_null = FxHashMap::default();
            let mut dummy_uaf = FxHashMap::default();
            let mut dummy_df = FxHashMap::default();
            let mut dummy_oob = FxHashMap::default();
            let mut dummy_null_ret = FxHashSet::default();
            let mut dummy_taint = FxHashSet::default();
            let mut dummy_bounded_args = FxHashSet::default();
            let term = step_block(
                shard,
                insts,
                &mut st,
                summaries,
                rel_summaries,
                false,
                &mut dummy_div,
                &mut dummy_null,
                &mut dummy_uaf,
                &mut dummy_df,
                &mut dummy_oob,
                &mut dummy_null_ret,
                &mut dummy_taint,
            &mut dummy_bounded_args,
                param_overrides,
                cfa_ctx.as_deref_mut(),
                None,
                None,
                None,
                None,
                None,
                None,
            );
            if st.is_bottom {
                continue;
            }
            if let Some(out_edges) = adj.get(&blk.block_id) {
                let sw_cases: Vec<i64> = if matches!(term, Some((top, _)) if top == SsaOp::Switch as u8) {
                    out_edges.iter().filter(|e| e.edge_kind == 3 && e.case_val != NO_INT_VAL).map(|e| e.case_val).collect()
                } else {
                    Vec::new()
                };
                for &edge in out_edges {
                    let mut edge_st = st.clone();
                    if let Some((top, cval)) = term {
                        if top == SsaOp::Branch as u8 {
                            if edge.edge_kind == 1 {
                                refine_branch(&mut edge_st, cval, true, rel_summaries, 0);
                            } else if edge.edge_kind == 2 {
                                refine_branch(&mut edge_st, cval, false, rel_summaries, 0);
                            }
                        } else if top == SsaOp::Switch as u8 {
                            if edge.edge_kind == 3 && edge.case_val != NO_INT_VAL {
                                if let Some(orig) = edge_st.origins.get(&cval).cloned() {
                                    refine_origin_with_val(&mut edge_st, &orig, |av| {
                                        *av = AbstractVal::from_const(edge.case_val);
                                    });
                                }
                            } else if !sw_cases.is_empty() {
                                if let Some(orig) = edge_st.origins.get(&cval).cloned() {
                                    refine_origin_with_val(&mut edge_st, &orig, |av| {
                                        if sw_cases.contains(&0) {
                                            av.nonzero = true;
                                        }
                                        loop {
                                            let mut moved = false;
                                            if av.iv.lo <= av.iv.hi && sw_cases.contains(&av.iv.lo) {
                                                av.iv.lo = av.iv.lo.saturating_add(1);
                                                moved = true;
                                            }
                                            if av.iv.lo <= av.iv.hi && sw_cases.contains(&av.iv.hi) {
                                                av.iv.hi = av.iv.hi.saturating_sub(1);
                                                moved = true;
                                            }
                                            if !moved { break; }
                                        }
                                    });
                                }
                            }
                        }
                    }
                    if edge_st.is_bottom {
                        continue;
                    }
                    let dst = edge.dst_block;
                    match narrow_in.get_mut(&dst) {
                        None => { narrow_in.insert(dst, edge_st); }
                        Some(existing) => { existing.join_from(&edge_st, false); }
                    }
                }
            }
        }
        for (bid, nst) in narrow_in {
            in_states.insert(bid, nst);
        }
    }

    // Phase 2: Final evaluation pass at the converged fixpoint to emit exact verdicts & return states
    let mut any_reachable_exit = false;
    let mut exit_freed_inter: Option<FxHashSet<String>> = None;
    let mut exit_states_for_cond_free: Vec<AbstractState> = Vec::new();
    let mut saw_any_exit_blk = false;
    for &blk in blocks {
        let is_exit_blk = blk.is_exit != 0 || adj.get(&blk.block_id).is_none_or(|v| v.is_empty());
        if is_exit_blk {
            saw_any_exit_blk = true;
        }
        let Some(mut st) = in_states.get(&blk.block_id).cloned() else { continue };
        if st.is_bottom {
            continue;
        }
        st.vals.clear();
        st.val_alloc_size.clear();
        st.val_alloc_exact_cap.clear();
        st.val_array_cap.clear();
        st.val_is_sizeof.clear();
        st.val_is_addrof.clear();
        st.val_shifted_var.clear();
        st.val_log2_src.clear();
        st.val_msb_cond.clear();
        st.val_byte_mask.clear();
        st.val_select_implies.clear();
        st.origins.clear();
        st.pending_call_out_args.clear();
        st.pending_call_explicit_out_args.clear();
        st.pending_call_arg_vals.clear();
        st.val_narrow_cast_reason.clear();
        st.expr_keys.clear();
        let start = blk.inst_start as usize;
        let end = (start + blk.inst_count as usize).min(shard.ssa_insts.len());
        let insts = &shard.ssa_insts[start..end];
        let _ = step_block(
            shard,
            insts,
            &mut st,
            summaries,
            rel_summaries,
            true,
            &mut verdicts.div_verdicts,
            &mut verdicts.null_verdicts,
            &mut verdicts.uaf_verdicts,
            &mut verdicts.df_verdicts,
            &mut verdicts.oob_verdicts,
            &mut verdicts.nullable_ret_verdicts,
            &mut verdicts.taint_safe_calls,
            &mut verdicts.taint_bounded_call_args,
            param_overrides,
            cfa_ctx.as_deref_mut(),
            Some(&mut return_states),
            call_arg_collector.as_deref_mut(),
            call_arg_field_collector.as_deref_mut(),
            field_write_collector.as_deref_mut(),
            Some(&mut verdicts.div_narrow_reasons),
            Some(&mut verdicts.div_zero_evidence),
        );
        let has_return = insts.iter().any(|i| i.op == SsaOp::Return as u8);
        if (is_exit_blk || has_return) && !st.is_bottom {
            any_reachable_exit = true;
            let freed_here: FxHashSet<String> = st
                .heap_vars
                .iter()
                .filter_map(|(k, &hs)| if hs == HeapState::Freed { Some(k.clone()) } else { None })
                .collect();
            exit_freed_inter = Some(match exit_freed_inter {
                None => freed_here,
                Some(prev) => prev.intersection(&freed_here).cloned().collect(),
            });
            exit_states_for_cond_free.push(st);
        }
    }
    verdicts.all_exits_unreachable = saw_any_exit_blk && !any_reachable_exit && return_states.is_empty();
    if let Some(fi) = exit_freed_inter {
        verdicts.freed_vars_at_exit = fi;
    }
    for es in &exit_states_for_cond_free {
        for (fv_name, &hs) in &es.heap_vars {
            if hs == HeapState::MaybeFreed && !verdicts.freed_vars_at_exit.contains(fv_name) {
                if let Some(conds) = es.freed_under_cond.get(fv_name) {
                    for (cv_name, free_when_nz) in conds {
                        let tup = (fv_name.clone(), cv_name.clone(), *free_when_nz);
                        if !verdicts.cond_freed_vars_at_exit.contains(&tup) {
                            verdicts.cond_freed_vars_at_exit.push(tup);
                        }
                    }
                }
            }
        }
    }
    if exit_states_for_cond_free.len() >= 2 {
        let mut all_freed: FxHashSet<String> = FxHashSet::default();
        for es in &exit_states_for_cond_free {
            for (k, &hs) in &es.heap_vars {
                if hs == HeapState::Freed {
                    all_freed.insert(k.clone());
                }
            }
        }
        for fv_name in all_freed {
            if verdicts.freed_vars_at_exit.contains(&fv_name) {
                continue;
            }
            let freed_exits: Vec<&AbstractState> = exit_states_for_cond_free
                .iter()
                .filter(|es| es.get_heap_var(&fv_name) == HeapState::Freed)
                .collect();
            let live_exits: Vec<&AbstractState> = exit_states_for_cond_free
                .iter()
                .filter(|es| es.get_heap_var(&fv_name) == HeapState::Live)
                .collect();
            if !freed_exits.is_empty() && !live_exits.is_empty() {
                if let Some(first_f) = freed_exits.first() {
                    for (cv_name, _) in &first_f.vars {
                        if cv_name == &fv_name { continue; }
                        let all_f_nz = freed_exits.iter().all(|es| es.vars.get(cv_name).copied().unwrap_or(AbstractVal::TOP).is_proven_nonzero());
                        let all_l_z = live_exits.iter().all(|es| es.vars.get(cv_name).copied().unwrap_or(AbstractVal::TOP).is_proven_zero());
                        if all_f_nz && all_l_z {
                            verdicts.cond_freed_vars_at_exit.push((fv_name.clone(), cv_name.clone(), true));
                        } else {
                            let all_f_z = freed_exits.iter().all(|es| es.vars.get(cv_name).copied().unwrap_or(AbstractVal::TOP).is_proven_zero());
                            let all_l_nz = live_exits.iter().all(|es| es.vars.get(cv_name).copied().unwrap_or(AbstractVal::TOP).is_proven_nonzero());
                            if all_f_z && all_l_nz {
                                verdicts.cond_freed_vars_at_exit.push((fv_name.clone(), cv_name.clone(), false));
                            }
                        }
                    }
                }
            }
        }
    }

    let _ = fn_id;
    (verdicts, return_states)
}

const KNOWN_READONLY_STDLIB: &[&str] = &[
    "strlen", "strnlen", "strcmp", "strncmp", "strcasecmp", "strncasecmp",
    "memcmp", "strchr", "strrchr", "strstr", "memchr", "strerror",
    "abs", "labs", "llabs", "fabs", "fabsf", "fabsl",
    "sqrt", "cbrt", "pow", "log", "log2", "log10", "exp", "floor", "ceil", "round",
    "sin", "cos", "tan", "atan", "atan2", "hypot", "isnan", "isinf", "isfinite",
    "rand", "random", "lrand48", "mrand48", "drand48", "arc4random",
    "time", "clock", "gettimeofday", "clock_gettime", "gmtime", "localtime",
    "gmtime_r", "localtime_r", "difftime", "mktime", "getrusage",
    "getpid", "getppid", "getuid", "geteuid", "pthread_self", "getpagesize", "sysconf",
    "ntohs", "ntohl", "htons", "htonl", "bswap_16", "bswap_32", "bswap_64",
    "__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64",
    "__builtin_clz", "__builtin_clzl", "__builtin_clzll",
    "__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll",
    "__builtin_popcount", "__builtin_popcountl", "__builtin_popcountll",
    "isdigit", "isalpha", "isalnum", "isspace", "isxdigit", "isupper", "islower",
    "tolower", "toupper",
    "printf", "fprintf", "vprintf", "vfprintf", "puts", "fputs", "putchar", "syslog",
    "malloc", "calloc", "free", "xmalloc", "xcalloc", "zmalloc", "zcalloc",
];

fn is_known_readonly_stdlib(name: &str) -> bool {
    KNOWN_READONLY_STDLIB.contains(&name)
}

/// Computes whole-program V2 interprocedural summaries:
/// 1. Transitive Mod/Ref modified field sets per function (`fn_mod_fields`)
/// 2. Multi-pass (3-hop) bottom-up relational summaries (`ret == 0 => *out != NULL`, `return_vals`)
/// 3. Top-down joined argument intervals for TU-local `static` functions (`static_param_vals`)
pub fn compute_v2_relational_summaries(
    shards: &[TuShard],
    summaries: Option<&FunctionSummaries>,
) -> V2RelationalSummaries {
    let mut rel = V2RelationalSummaries::default();

    // --- Step 1: Collect defined functions, direct FieldStore mods, direct call edges, and branched boolean fields ---
    let mut defined_fns: FxHashSet<String> = FxHashSet::default();
    let mut direct_mods: FxHashMap<String, Option<FxHashSet<String>>> = FxHashMap::default();
    let mut direct_callees: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut branched_fields: FxHashSet<String> = FxHashSet::default();

    for shard in shards {
        if !shard.init_bindings.is_empty() {
            let mut const_vars: FxHashSet<String> = FxHashSet::default();
            for (nid, &kind) in shard.node_kind.iter().enumerate() {
                if kind == cpg_core::NodeKind::VarDecl as u8 {
                    let sym_id = shard.node_sym[nid].0;
                    let ty_id = shard.node_type[nid];
                    let vname = shard.symbol_str(sym_id);
                    let ty_str = shard.symbol_str(ty_id.0);
                    if !vname.is_empty() && ty_str.contains("const") {
                        const_vars.insert(vname.to_string());
                    }
                }
            }
            let mut mutated_vars: FxHashSet<String> = FxHashSet::default();
            for inst in &shard.ssa_insts {
                if inst.op == SsaOp::Store as u8 {
                    let is_decl_init = (inst.cpg_node as usize) < shard.node_kind.len()
                        && shard.node_kind[inst.cpg_node as usize] == cpg_core::NodeKind::VarDecl as u8;
                    if !is_decl_init {
                        let s = shard.symbol_str(inst.sym_id);
                        if !s.is_empty() {
                            mutated_vars.insert(s.to_string());
                        }
                    }
                }
            }
            let mut tbl_entries: FxHashMap<String, Vec<(i64, i64)>> = FxHashMap::default();
            for ib in &shard.init_bindings {
                if ib.row_idx >= 0
                    && ib.row_idx < 4096
                    && ib.col_idx < 0
                    && ib.field_sym == SYM_NONE
                    && ib.val_int != NO_INT_VAL
                    && ib.is_func_ptr == 0
                {
                    let tname = shard.symbol_str(ib.table_sym);
                    if !tname.is_empty() && const_vars.contains(tname) && !mutated_vars.contains(tname) {
                        tbl_entries.entry(tname.to_string()).or_default().push((ib.row_idx, ib.val_int));
                    }
                }
            }
            for (tname, entries) in tbl_entries {
                if let Some(&max_idx) = entries.iter().map(|(r, _)| r).max() {
                    let len = (max_idx as usize) + 1;
                    if len <= 4096 {
                        let mut vec = vec![0i64; len];
                        for (r, v) in entries {
                            vec[r as usize] = v;
                        }
                        let is_log2 = vec.len() >= 2
                            && vec.iter().enumerate().skip(1).all(|(i, &v)| (0..31).contains(&v) && ((i as i64) >> v) >= 1);
                        let key = (shard.tu_name.clone(), tname);
                        if is_log2 {
                            rel.log2_tables.insert(key.clone());
                        }
                        rel.const_arrays.insert(key, vec);
                    }
                }
            }
        }
        if shard.ssa_blocks.is_empty() {
            continue;
        }
        // Track struct fields used directly as boolean branch/select conditions (so exact `[1, 1]` flag writes
        // on zero-initialized or caller-provided structs never unsafely prune the `false` branch).
        {
            let mut val_to_field: FxHashMap<u32, String> = FxHashMap::default();
            for inst in &shard.ssa_insts {
                if inst.op == SsaOp::FieldLoad as u8 && inst.dst_val != SYM_NONE && inst.sym_id != SYM_NONE {
                    let fs = shard.symbol_str(inst.sym_id);
                    if !fs.is_empty() {
                        val_to_field.insert(inst.dst_val, fs.to_string());
                    }
                } else if (inst.op == SsaOp::Copy as u8 || inst.op == SsaOp::LogNot as u8)
                    && inst.dst_val != SYM_NONE
                    && inst.src1_val != SYM_NONE
                {
                    if let Some(fs) = val_to_field.get(&inst.src1_val).cloned() {
                        val_to_field.insert(inst.dst_val, fs);
                    }
                } else if inst.op == SsaOp::Select as u8 && inst.sym_id != SYM_NONE {
                    if let Some(fs) = val_to_field.get(&inst.sym_id) {
                        branched_fields.insert(fs.clone());
                        if let Some((_, suf)) = fs.rsplit_once("::") {
                            branched_fields.insert(suf.to_string());
                        }
                    }
                } else if (inst.op == SsaOp::Branch as u8 || inst.op == SsaOp::Switch as u8)
                    && inst.src1_val != SYM_NONE
                {
                    if let Some(fs) = val_to_field.get(&inst.src1_val) {
                        branched_fields.insert(fs.clone());
                        if let Some((_, suf)) = fs.rsplit_once("::") {
                            branched_fields.insert(suf.to_string());
                        }
                    }
                }
            }
        }
        let mut fn_blocks: FxHashMap<u32, Vec<&SsaBlockMeta>> = FxHashMap::default();
        for b in &shard.ssa_blocks {
            fn_blocks.entry(b.enclosing_fn).or_default().push(b);
        }
        for (&fn_id, blocks) in &fn_blocks {
            let idx = fn_id as usize;
            if idx >= shard.node_sym.len() {
                continue;
            }
            let raw_fn_name = shard.symbol_str(shard.node_sym[idx].0);
            if raw_fn_name.is_empty() {
                continue;
            }
            let is_static = idx < shard.node_flags.len()
                && (shard.node_flags[idx] & cpg_core::NodeFlags::IS_STATIC) != 0;
            let fn_name_owned = if is_static {
                format!("{}::{raw_fn_name}", shard.tu_name)
            } else {
                raw_fn_name.to_string()
            };
            let fn_name = fn_name_owned.as_str();
            defined_fns.insert(fn_name.to_string());
            let mut mods = FxHashSet::default();
            let mut unknown = false;
            let mut callees = FxHashSet::default();
            for &b in blocks {
                let st = b.inst_start as usize;
                let en = (st + b.inst_count as usize).min(shard.ssa_insts.len());
                for inst in &shard.ssa_insts[st..en] {
                    if inst.op == SsaOp::FieldStore as u8 {
                        let fsym = shard.symbol_str(inst.sym_id);
                        if !fsym.is_empty() {
                            mods.insert(fsym.to_string());
                        } else {
                            unknown = true;
                        }
                    } else if inst.op == SsaOp::Call as u8 {
                        let cname = shard.symbol_str(inst.sym_id);
                        if cname.is_empty() {
                            unknown = true; // indirect call
                        } else if !is_known_readonly_stdlib(cname) {
                            callees.insert(format!("{}::{cname}", shard.tu_name));
                            callees.insert(cname.to_string());
                        }
                    }
                }
            }
            direct_mods
                .entry(fn_name.to_string())
                .and_modify(|cur| match cur {
                    None => {}
                    Some(set) => {
                        if unknown {
                            *cur = None;
                        } else {
                            set.extend(mods.iter().cloned());
                        }
                    }
                })
                .or_insert_with(|| if unknown { None } else { Some(mods) });
            direct_callees
                .entry(fn_name.to_string())
                .or_default()
                .extend(callees);
        }
    }

    // Seed known readonly stdlib functions with empty mod set
    for &ro in KNOWN_READONLY_STDLIB {
        rel.fn_mod_fields.insert(ro.to_string(), Some(FxHashSet::default()));
    }
    for (f, m) in direct_mods {
        rel.fn_mod_fields.insert(f, m);
    }

    // 6-hop Mod/Ref fixpoint closure
    for _ in 0..6 {
        let mut changed = false;
        let snapshot = rel.fn_mod_fields.clone();
        for (caller, callees) in &direct_callees {
            let Some(Some(cur_mods)) = rel.fn_mod_fields.get_mut(caller) else {
                continue;
            };
            let mut becomes_unknown = false;
            for callee in callees {
                if callee.contains("::") && !defined_fns.contains(callee) {
                    continue;
                }
                if !defined_fns.contains(callee) && !is_known_readonly_stdlib(callee) {
                    // Check if TU-local static version exists for this caller
                    if let Some((tu_pref, _)) = caller.split_once("::") {
                        let local_c = format!("{tu_pref}::{callee}");
                        if defined_fns.contains(&local_c) {
                            continue;
                        }
                    }
                    becomes_unknown = true;
                    break;
                }
                match snapshot.get(callee) {
                    Some(Some(cmods)) => {
                        for mf in cmods {
                            if cur_mods.insert(mf.clone()) {
                                changed = true;
                            }
                        }
                    }
                    _ => {
                        becomes_unknown = true;
                        break;
                    }
                }
            }
            if becomes_unknown {
                rel.fn_mod_fields.insert(caller.clone(), None);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // --- Step 1.5: Discover function-pointer struct fields bound to known allocators / deallocators ---
    for shard in shards {
        for ib in &shard.init_bindings {
            let target = shard.symbol_str(ib.val_sym);
            let table = shard.symbol_str(ib.table_sym);
            let field = shard.symbol_str(ib.field_sym);
            let is_alloc_fn = matches!(
                target,
                "malloc" | "calloc" | "realloc" | "strdup" | "strndup" | "aligned_alloc" | "valloc" | "memalign"
            );
            let is_free_fn = matches!(target, "free" | "cfree");
            if is_alloc_fn && !field.is_empty() {
                rel.alloc_fn_fields.insert(field.to_string());
                if !table.is_empty() {
                    rel.alloc_fn_fields.insert(format!("{table}.{field}"));
                    rel.alloc_fn_fields.insert(format!("{table}::{field}"));
                    if table.contains("::") { rel.alloc_fn_fields.insert(table.to_string()); }
                }
            }
            if is_free_fn && !field.is_empty() {
                rel.free_fn_fields.insert(field.to_string());
                if !table.is_empty() {
                    rel.free_fn_fields.insert(format!("{table}.{field}"));
                    rel.free_fn_fields.insert(format!("{table}::{field}"));
                    if table.contains("::") { rel.free_fn_fields.insert(table.to_string()); }
                }
            }
        }
    }
    // Seed direct/indirect single-hop allocator & deallocator wrappers (e.g. `hi_malloc` -> `hiredisAllocFns.mallocFn`)
    for shard in shards {
        let mut fn_name_by_id: FxHashMap<u32, &str> = FxHashMap::default();
        for (nid, &k) in shard.node_kind.iter().enumerate() {
            if k == cpg_core::NodeKind::FunctionDecl.as_u8() || k == cpg_core::NodeKind::MethodDecl.as_u8() {
                let nm = shard.symbol_str(shard.node_sym[nid].0);
                if !nm.is_empty() {
                    fn_name_by_id.insert(nid as u32, nm);
                }
            }
        }
        for cs in &shard.call_sites {
            let Some(&caller) = fn_name_by_id.get(&cs.enclosing_fn) else { continue };
            let callee = shard.symbol_str(cs.callee_sym);
            let field_tail = callee.rsplit(['.', '>', ':']).next().unwrap_or(callee);
            if rel.alloc_fn_fields.contains(callee) || rel.alloc_fn_fields.contains(field_tail) {
                rel.alloc_wrappers.insert(caller.to_string());
            }
            if rel.free_fn_fields.contains(callee) || rel.free_fn_fields.contains(field_tail) {
                rel.frees_arg.entry(caller.to_string()).or_default().insert(0);
            }
        }
    }

    for shard in shards {
        for inst in &shard.ssa_insts {
            if inst.op == SsaOp::Call as u8 && (inst.flags & SsaFlags::IS_NORETURN) != 0 && inst.sym_id != SYM_NONE {
                let cn = shard.symbol_str(inst.sym_id);
                if !cn.is_empty() {
                    rel.v2_noreturn_fns.insert(cn.to_string());
                }
            }
        }
    }

    rel.branched_fields = branched_fields.clone();

    // --- Step 2: 8-pass Bottom-Up + 2-hop Top-Down Relational Summary Propagation ---
    let mut global_field_writes: FxHashMap<String, AbstractVal> = FxHashMap::default();
    let mut global_call_args: FxHashMap<(String, u16), AbstractVal> = FxHashMap::default();
    for pass in 0..8 {
        let prev_rel = rel.clone();
        let mut pass_changed = false;
        if pass >= 2 {
            global_field_writes.clear();
            global_call_args.clear();
        }

        for shard in shards {
            if shard.ssa_blocks.is_empty() {
                continue;
            }
            let mut fn_blocks: FxHashMap<u32, Vec<&SsaBlockMeta>> = FxHashMap::default();
            let mut fn_edges: FxHashMap<u32, Vec<&SsaEdgeMeta>> = FxHashMap::default();
            for b in &shard.ssa_blocks {
                fn_blocks.entry(b.enclosing_fn).or_default().push(b);
            }
            for e in &shard.ssa_edges {
                fn_edges.entry(e.enclosing_fn).or_default().push(e);
            }

            let mut fn_name_to_id: FxHashMap<String, u32> = FxHashMap::default();
            for &fid in fn_blocks.keys() {
                let idx = fid as usize;
                if idx < shard.node_sym.len() {
                    let raw = shard.symbol_str(shard.node_sym[idx].0);
                    if !raw.is_empty() {
                        let is_static = idx < shard.node_flags.len()
                            && (shard.node_flags[idx] & cpg_core::NodeFlags::IS_STATIC) != 0;
                        if is_static {
                            fn_name_to_id.insert(format!("{}::{raw}", shard.tu_name), fid);
                        } else {
                            fn_name_to_id.insert(raw.to_string(), fid);
                        }
                    }
                }
            }
            let mut cfa = OneCfaCtx {
                fn_name_to_id: &fn_name_to_id,
                fn_blocks: &fn_blocks,
                fn_edges: &fn_edges,
                cache: FxHashMap::default(),
                depth: 0,
            };
            let mut tu_call_args: FxHashMap<(String, u16), AbstractVal> = FxHashMap::default();
            let mut tu_call_arg_fields: FxHashMap<(String, u16, String), AbstractVal> = FxHashMap::default();
            let collect_topdown = pass >= 2;

            for (&fn_id, blocks) in &fn_blocks {
                let idx = fn_id as usize;
                if idx >= shard.node_sym.len() {
                    continue;
                }
                let raw_fn_name = shard.symbol_str(shard.node_sym[idx].0);
                if raw_fn_name.is_empty() {
                    continue;
                }
                let is_static = idx < shard.node_flags.len()
                    && (shard.node_flags[idx] & cpg_core::NodeFlags::IS_STATIC) != 0;
                let fn_name_owned = if is_static {
                    format!("{}::{raw_fn_name}", shard.tu_name)
                } else {
                    raw_fn_name.to_string()
                };
                let fn_name = fn_name_owned.as_str();
                let edges = fn_edges.get(&fn_id).map(|v| v.as_slice()).unwrap_or(&[]);

                let mut param_indices: Vec<(u16, String)> = Vec::new();
                for &b in blocks {
                    if b.is_entry != 0 {
                        let st = b.inst_start as usize;
                        let en = (st + b.inst_count as usize).min(shard.ssa_insts.len());
                        for inst in &shard.ssa_insts[st..en] {
                            if inst.op == SsaOp::Param as u8 && inst.sym_id != SYM_NONE && inst.const_val >= 0 {
                                let pname = shard.symbol_str(inst.sym_id);
                                if !pname.is_empty() {
                                    param_indices.push((inst.const_val as u16, pname.to_string()));
                                }
                            }
                        }
                        break;
                    }
                }

                let mut fn_field_writes: FxHashMap<String, AbstractVal> = FxHashMap::default();
                let (fv_sum, ret_states) = analyze_function_ssa_with_collector(
                    shard,
                    fn_id,
                    blocks,
                    edges,
                    summaries,
                    &prev_rel,
                    Some(&mut cfa),
                    if collect_topdown { Some(&mut tu_call_args) } else { None },
                    if collect_topdown { Some(&mut tu_call_arg_fields) } else { None },
                    if collect_topdown { Some(&mut fn_field_writes) } else { None },
                );
                if collect_topdown && !fn_field_writes.is_empty() {
                    let lower_fn = raw_fn_name.to_ascii_lowercase();
                    let is_teardown_name = raw_fn_name.starts_with('~')
                        || lower_fn.contains("free")
                        || lower_fn.contains("destroy")
                        || lower_fn.contains("cleanup")
                        || lower_fn.contains("deinit")
                        || lower_fn.contains("dispose")
                        || lower_fn.contains("teardown");
                    let has_free_call = is_teardown_name && blocks.iter().any(|b| {
                        let st = b.inst_start as usize;
                        let en = (st + b.inst_count as usize).min(shard.ssa_insts.len());
                        shard.ssa_insts[st..en].iter().any(|i| {
                            if i.op == SsaOp::Call as u8 && i.sym_id != SYM_NONE {
                                let cn = shard.symbol_str(i.sym_id).to_ascii_lowercase();
                                cn == "free" || cn.contains("free") || cn.contains("delete") || cn.contains("dealloc")
                            } else {
                                false
                            }
                        })
                    });
                    for (fkey, fval) in fn_field_writes {
                        if has_free_call && fval.is_proven_zero() {
                            // Teardown zero-clear right after freeing a sibling buffer should not poison live-object invariants.
                            continue;
                        }
                        global_field_writes
                            .entry(fkey)
                            .and_modify(|cur| *cur = cur.join(fval))
                            .or_insert(fval);
                    }
                }
                rel.analyzed_fns.insert(fn_name.to_string());
                if fv_sum.all_exits_unreachable {
                    if rel.v2_noreturn_fns.insert(fn_name.to_string()) {
                        pass_changed = true;
                    }
                }
                for (fv_name, cv_name, free_when_nz) in &fv_sum.cond_freed_vars_at_exit {
                    if let (Some((fidx, _)), Some((cidx, _))) = (
                        param_indices.iter().find(|(_, pn)| pn == fv_name),
                        param_indices.iter().find(|(_, pn)| pn == cv_name),
                    ) {
                        let entry = rel.cond_frees_arg.entry(fn_name.to_string()).or_default();
                        let tup = (*fidx, *cidx, *free_when_nz);
                        if !entry.contains(&tup) {
                            entry.push(tup);
                            pass_changed = true;
                        }
                    }
                }
                if !fv_sum.freed_vars_at_exit.is_empty() {
                    for (pidx, pname) in &param_indices {
                        if fv_sum.freed_vars_at_exit.contains(pname) {
                            if rel.frees_arg.entry(fn_name.to_string()).or_default().insert(*pidx) {
                                pass_changed = true;
                            }
                        }
                    }
                }
                if ret_states.is_empty() {
                    continue;
                }

                let mut joined_ret = AbstractVal::BOTTOM;
                let mut ret_field_joined: FxHashMap<String, (AbstractVal, usize)> = FxHashMap::default();
                let mut zero_ret_count = 0usize;
                let mut nonzero_ret_count = 0usize;
                let mut zero_nonnull_counts: FxHashMap<u16, usize> = FxHashMap::default();
                let mut nonzero_nonnull_counts: FxHashMap<u16, usize> = FxHashMap::default();
                let mut zero_unchanged_counts: FxHashMap<u16, usize> = FxHashMap::default();
                let mut nonzero_unchanged_counts: FxHashMap<u16, usize> = FxHashMap::default();
                let mut zero_param_joined: FxHashMap<u16, AbstractVal> = FxHashMap::default();
                let mut nonzero_param_joined: FxHashMap<u16, AbstractVal> = FxHashMap::default();
                let mut zero_param_field_joined: FxHashMap<(u16, String), AbstractVal> = FxHashMap::default();
                let mut nonzero_param_field_joined: FxHashMap<(u16, String), AbstractVal> = FxHashMap::default();

                for (rv, vars) in &ret_states {
                    joined_ret = joined_ret.join(*rv);
                    for (vk, &fv) in vars {
                        if let Some(fsuf) = vk.strip_prefix("__ret_field::") {
                            ret_field_joined
                                .entry(fsuf.to_string())
                                .and_modify(|(cur, cnt)| { *cur = cur.join(fv); *cnt += 1; })
                                .or_insert((fv, 1));
                        }
                    }
                    if rv.is_proven_zero() {
                        zero_ret_count += 1;
                        for (pidx, pname) in &param_indices {
                            let dkey = format!("*{pname}");
                            match vars.get(&dkey) {
                                Some(v) if v.is_proven_nonnull() => {
                                    *zero_nonnull_counts.entry(*pidx).or_insert(0) += 1;
                                }
                                None => {
                                    *zero_unchanged_counts.entry(*pidx).or_insert(0) += 1;
                                }
                                _ => {}
                            }
                            if let Some(&pv) = vars.get(pname) {
                                zero_param_joined
                                    .entry(*pidx)
                                    .and_modify(|cur| *cur = cur.join(pv))
                                    .or_insert(pv);
                            }
                            let fprefix = format!("__field::{pname}::");
                            for (vk, &fv) in vars {
                                if let Some(fsuf) = vk.strip_prefix(&fprefix) {
                                    zero_param_field_joined
                                        .entry((*pidx, fsuf.to_string()))
                                        .and_modify(|cur| *cur = cur.join(fv))
                                        .or_insert(fv);
                                }
                            }
                        }
                    } else if rv.is_proven_nonzero() {
                        nonzero_ret_count += 1;
                        for (pidx, pname) in &param_indices {
                            let dkey = format!("*{pname}");
                            match vars.get(&dkey) {
                                Some(v) if v.is_proven_nonnull() => {
                                    *nonzero_nonnull_counts.entry(*pidx).or_insert(0) += 1;
                                }
                                None => {
                                    *nonzero_unchanged_counts.entry(*pidx).or_insert(0) += 1;
                                }
                                _ => {}
                            }
                            if let Some(&pv) = vars.get(pname) {
                                nonzero_param_joined
                                    .entry(*pidx)
                                    .and_modify(|cur| *cur = cur.join(pv))
                                    .or_insert(pv);
                            }
                            let fprefix = format!("__field::{pname}::");
                            for (vk, &fv) in vars {
                                if let Some(fsuf) = vk.strip_prefix(&fprefix) {
                                    nonzero_param_field_joined
                                        .entry((*pidx, fsuf.to_string()))
                                        .and_modify(|cur| *cur = cur.join(fv))
                                        .or_insert(fv);
                                }
                            }
                        }
                    }
                }

                let total_rets = ret_states.len();
                for (fsuf, (fv, cnt)) in ret_field_joined {
                    if cnt == total_rets && !fv.is_bottom() && fv != AbstractVal::TOP && (fv.is_proven_nonzero() || fv.is_proven_nonnull()) {
                        let entry = rel.return_field_vals.entry(fn_name.to_string()).or_default();
                        if entry.get(&fsuf).copied() != Some(fv) {
                            entry.insert(fsuf, fv);
                            pass_changed = true;
                        }
                    }
                }
                if !joined_ret.is_bottom() && joined_ret != AbstractVal::TOP {
                    let prev_v = rel.return_vals.get(fn_name).copied();
                    // Allow tightening across passes when callees become proven noreturn or refined;
                    // only join within the same pass if multiple TUs define the same symbol.
                    let next_v = if pass == 0 {
                        match prev_v {
                            Some(p) => p.join(joined_ret),
                            None => joined_ret,
                        }
                    } else {
                        joined_ret
                    };
                    if prev_v != Some(next_v) {
                        rel.return_vals.insert(fn_name.to_string(), next_v);
                        pass_changed = true;
                    }
                }
                if zero_ret_count > 0 {
                    for (pidx, cnt) in zero_nonnull_counts {
                        if cnt == zero_ret_count
                            && rel.ret_zero_nonnull_outs.entry(fn_name.to_string()).or_default().insert(pidx)
                        {
                            pass_changed = true;
                        }
                    }
                    for (pidx, cnt) in zero_unchanged_counts {
                        if cnt == zero_ret_count
                            && rel.ret_zero_unchanged_outs.entry(fn_name.to_string()).or_default().insert(pidx)
                        {
                            pass_changed = true;
                        }
                    }
                    for (pidx, pv) in zero_param_joined {
                        if !pv.is_bottom() && pv != AbstractVal::TOP && (pv.is_proven_nonzero() || pv.is_proven_nonnull()) {
                            let entry = rel.ret_zero_param_vals.entry(fn_name.to_string()).or_default();
                            if entry.get(&pidx).copied() != Some(pv) {
                                entry.insert(pidx, pv);
                                pass_changed = true;
                            }
                        }
                    }
                    for ((pidx, fsuf), fv) in zero_param_field_joined {
                        if !fv.is_bottom() && fv != AbstractVal::TOP && (fv.is_proven_nonzero() || fv.is_proven_nonnull()) {
                            let entry = rel.ret_zero_param_fields.entry(fn_name.to_string()).or_default();
                            if entry.get(&(pidx, fsuf.clone())).copied() != Some(fv) {
                                entry.insert((pidx, fsuf), fv);
                                pass_changed = true;
                            }
                        }
                    }
                }
                if nonzero_ret_count > 0 {
                    for (pidx, cnt) in nonzero_nonnull_counts {
                        if cnt == nonzero_ret_count
                            && rel.ret_nonzero_nonnull_outs.entry(fn_name.to_string()).or_default().insert(pidx)
                        {
                            pass_changed = true;
                        }
                    }
                    for (pidx, cnt) in nonzero_unchanged_counts {
                        if cnt == nonzero_ret_count
                            && rel.ret_nonzero_unchanged_outs.entry(fn_name.to_string()).or_default().insert(pidx)
                        {
                            pass_changed = true;
                        }
                    }
                    for (pidx, pv) in nonzero_param_joined {
                        if !pv.is_bottom() && pv != AbstractVal::TOP && (pv.is_proven_nonzero() || pv.is_proven_nonnull()) {
                            let entry = rel.ret_nonzero_param_vals.entry(fn_name.to_string()).or_default();
                            if entry.get(&pidx).copied() != Some(pv) {
                                entry.insert(pidx, pv);
                                pass_changed = true;
                            }
                        }
                    }
                    for ((pidx, fsuf), fv) in nonzero_param_field_joined {
                        if !fv.is_bottom() && fv != AbstractVal::TOP && (fv.is_proven_nonzero() || fv.is_proven_nonnull()) {
                            let entry = rel.ret_nonzero_param_fields.entry(fn_name.to_string()).or_default();
                            if entry.get(&(pidx, fsuf.clone())).copied() != Some(fv) {
                                entry.insert((pidx, fsuf), fv);
                                pass_changed = true;
                            }
                        }
                    }
                }
            }

            // Step 3 (on final pass): Populate top-down static & whole-program parameter intervals
            if collect_topdown {
                for (k, &av) in &tu_call_args {
                    global_call_args
                        .entry(k.clone())
                        .and_modify(|cur| *cur = cur.join(av))
                        .or_insert(av);
                }
                for (&fn_id, _) in &fn_blocks {
                    let idx = fn_id as usize;
                    if idx >= shard.node_flags.len() {
                        continue;
                    }
                    if (shard.node_flags[idx] & cpg_core::NodeFlags::IS_STATIC) == 0 {
                        continue;
                    }
                    let fn_name = shard.symbol_str(shard.node_sym[idx].0);
                    if fn_name.is_empty() {
                        continue;
                    }
                    for ((cname, aidx), &aval) in &tu_call_args {
                        if cname == fn_name && !aval.is_bottom() && aval != AbstractVal::TOP {
                            rel.static_param_vals.insert(
                                (shard.tu_name.clone(), fn_name.to_string(), *aidx),
                                aval,
                            );
                        }
                    }
                    for ((cname, aidx, fsuf), &fval) in &tu_call_arg_fields {
                        if cname == fn_name && !fval.is_bottom() && fval != AbstractVal::TOP {
                            rel.static_param_field_vals.insert(
                                (shard.tu_name.clone(), fn_name.to_string(), *aidx, fsuf.clone()),
                                fval,
                            );
                        }
                    }
                }
            }
        }
        if pass >= 2 {
            for ((cname, aidx), aval) in &global_call_args {
                if !aval.is_bottom()
                    && *aval != AbstractVal::TOP
                    && *aval != AbstractVal::unsigned_top()
                    && (aval.iv.lo > MIN_B
                        || aval.iv.hi < MAX_B
                        || aval.is_proven_nonzero()
                        || aval.is_proven_nonnull())
                {
                    rel.whole_prog_param_vals.insert((cname.clone(), *aidx), *aval);
                }
            }
        }
        if pass >= 2 {
            rel.field_invariants.clear();
            for (fkey, &fval) in &global_field_writes {
                let is_bool_flag_one = fval.iv.lo == 1
                    && fval.iv.hi == 1
                    && (branched_fields.contains(fkey)
                        || fkey.rsplit_once("::").is_some_and(|(_, suf)| branched_fields.contains(suf)));
                if !is_bool_flag_one
                    && !fval.is_bottom()
                    && fval != AbstractVal::TOP
                    && (fval.is_proven_nonzero() || fval.is_proven_nonnull())
                {
                    rel.field_invariants.insert(fkey.clone(), fval);
                }
            }
        }
        if pass == 1 && !pass_changed {
            // Still run pass 2 & 3 to collect 2-hop top-down static/whole-prog param vals
        }
    }

    rel
}

/// Runs V2 abstract interpretation across all functions in a `TuShard`.
pub fn analyze_shard_v2(
    shard: &TuShard,
    summaries: Option<&FunctionSummaries>,
    rel_summaries: &V2RelationalSummaries,
) -> FxHashMap<u32, V2FunctionVerdicts> {
    let mut out = FxHashMap::default();
    if shard.ssa_blocks.is_empty() {
        return out;
    }
    let mut fn_blocks: FxHashMap<u32, Vec<&SsaBlockMeta>> = FxHashMap::default();
    let mut fn_edges: FxHashMap<u32, Vec<&SsaEdgeMeta>> = FxHashMap::default();
    for b in &shard.ssa_blocks {
        fn_blocks.entry(b.enclosing_fn).or_default().push(b);
    }
    for e in &shard.ssa_edges {
        fn_edges.entry(e.enclosing_fn).or_default().push(e);
    }
    let mut fn_name_to_id: FxHashMap<String, u32> = FxHashMap::default();
    for &fn_id in fn_blocks.keys() {
        let idx = fn_id as usize;
        if idx < shard.node_sym.len() {
            let raw = shard.symbol_str(shard.node_sym[idx].0);
            if !raw.is_empty() {
                let is_static = idx < shard.node_flags.len()
                    && (shard.node_flags[idx] & cpg_core::NodeFlags::IS_STATIC) != 0;
                if is_static {
                    fn_name_to_id.insert(format!("{}::{raw}", shard.tu_name), fn_id);
                } else {
                    fn_name_to_id.insert(raw.to_string(), fn_id);
                }
            }
        }
    }
    let mut cfa = OneCfaCtx {
        fn_name_to_id: &fn_name_to_id,
        fn_blocks: &fn_blocks,
        fn_edges: &fn_edges,
        cache: FxHashMap::default(),
        depth: 0,
    };
    for (&fn_id, blocks) in &fn_blocks {
        let edges = fn_edges.get(&fn_id).map(|v| v.as_slice()).unwrap_or(&[]);
        let (verdicts, _) = analyze_function_ssa_core(
            shard,
            fn_id,
            blocks,
            edges,
            summaries,
            rel_summaries,
            None,
            Some(&mut cfa),
            None,
            None,
            None,
        );
        out.insert(fn_id, verdicts);
    }
    out
}

/// Computes whole-program V2 SSA IR taint-bounds proofs (both direct safe sinks and 1-CFA bounded call arguments).
pub fn compute_v2_taint_proofs(
    shards: &[TuShard],
    summaries: Option<&FunctionSummaries>,
) -> V2TaintProofs {
    let mut proofs = V2TaintProofs::default();
    let rel = compute_v2_relational_summaries(shards, summaries);
    let mut node_base = 0u32;
    for shard in shards {
        let by_fn = analyze_shard_v2(shard, summaries, &rel);
        for fv in by_fn.values() {
            for &local_nid in &fv.taint_safe_calls {
                proofs.safe_sinks.insert(node_base + local_nid);
            }
            for &(local_nid, arg_idx) in &fv.taint_bounded_call_args {
                proofs.bounded_call_args.insert((node_base + local_nid, arg_idx));
            }
        }
        node_base = node_base.saturating_add(shard.node_span.len() as u32);
    }
    proofs
}

/// Computes global NodeIds (`node_base + cpg_node`) of memory/alloc sink calls proven upper-bounded by V2 SSA IR.
pub fn compute_v2_taint_safe_sinks(
    shards: &[TuShard],
    summaries: Option<&FunctionSummaries>,
) -> FxHashSet<u32> {
    compute_v2_taint_proofs(shards, summaries).safe_sinks
}
