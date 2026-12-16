//! Direct zero-overhead C FFI to system `libz3` (`/usr/lib/x86_64-linux-gnu/libz3.so`)
//! + Interval Abstract Interpretation for mathematical path feasibility (`SAT` / `UNSAT`).

#[cfg(feature = "z3-ffi")]
use std::cell::RefCell;
#[cfg(feature = "z3-ffi")]
use std::ffi::CString;
#[cfg(feature = "z3-ffi")]
use std::os::raw::{c_char, c_int, c_uint, c_void};

#[cfg(feature = "z3-ffi")]
#[repr(C)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Z3Lbool {
    False = -1, // UNSAT
    Undef = 0,
    True = 1,   // SAT
}

#[cfg(feature = "z3-ffi")]
#[link(name = "z3")]
#[allow(dead_code)]
extern "C" {
    fn Z3_mk_config() -> *mut c_void;
    fn Z3_del_config(c: *mut c_void);
    fn Z3_set_param_value(c: *mut c_void, param_id: *const c_char, param_value: *const c_char);
    fn Z3_mk_context(c: *mut c_void) -> *mut c_void;
    fn Z3_del_context(ctx: *mut c_void);
    fn Z3_mk_solver(ctx: *mut c_void) -> *mut c_void;
    fn Z3_solver_inc_ref(ctx: *mut c_void, s: *mut c_void);
    fn Z3_solver_dec_ref(ctx: *mut c_void, s: *mut c_void);
    fn Z3_solver_push(ctx: *mut c_void, s: *mut c_void);
    fn Z3_solver_pop(ctx: *mut c_void, s: *mut c_void, n: c_uint);
    fn Z3_mk_int_sort(ctx: *mut c_void) -> *mut c_void;
    fn Z3_mk_string_symbol(ctx: *mut c_void, s: *const c_char) -> *mut c_void;
    fn Z3_mk_const(ctx: *mut c_void, s: *mut c_void, ty: *mut c_void) -> *mut c_void;
    fn Z3_mk_int64(ctx: *mut c_void, v: i64, ty: *mut c_void) -> *mut c_void;
    fn Z3_mk_sub(ctx: *mut c_void, num_args: c_uint, args: *const *mut c_void) -> *mut c_void;
    fn Z3_mk_lt(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_le(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_gt(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_ge(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_eq(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_not(ctx: *mut c_void, t: *mut c_void) -> *mut c_void;
    fn Z3_solver_assert(ctx: *mut c_void, s: *mut c_void, a: *mut c_void);
    fn Z3_solver_check(ctx: *mut c_void, s: *mut c_void) -> c_int;
    // QF_BV BitVector C FFI for exact 32/64-bit arithmetic, bitmasks, shifts & overflow proofs
    fn Z3_mk_bv_sort(ctx: *mut c_void, sz: c_uint) -> *mut c_void;
    fn Z3_mk_unsigned_int64(ctx: *mut c_void, v: u64, ty: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvadd(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvsub(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvmul(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvand(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvor(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvlshr(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvslt(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvsle(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvsgt(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvsge(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvult(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvule(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvugt(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvuge(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void) -> *mut c_void;
    fn Z3_mk_bvmul_no_overflow(ctx: *mut c_void, t1: *mut c_void, t2: *mut c_void, is_signed: bool) -> *mut c_void;
}

#[cfg(feature = "z3-ffi")]
struct ThreadLocalZ3 {
    ctx: *mut c_void,
    solver: *mut c_void,
    int_sort: *mut c_void,
}

#[cfg(feature = "z3-ffi")]
impl ThreadLocalZ3 {
    unsafe fn new() -> Self {
        let cfg = Z3_mk_config();
        let k_to = CString::new("timeout").unwrap();
        let v_to = CString::new("50").unwrap();
        Z3_set_param_value(cfg, k_to.as_ptr(), v_to.as_ptr());
        let ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        let solver = Z3_mk_solver(ctx);
        Z3_solver_inc_ref(ctx, solver);
        let int_sort = Z3_mk_int_sort(ctx);
        Self { ctx, solver, int_sort }
    }
}

#[cfg(feature = "z3-ffi")]
impl Drop for ThreadLocalZ3 {
    fn drop(&mut self) {
        unsafe {
            Z3_solver_dec_ref(self.ctx, self.solver);
            Z3_del_context(self.ctx);
        }
    }
}

#[cfg(feature = "z3-ffi")]
thread_local! {
    static Z3_TLS: RefCell<Option<ThreadLocalZ3>> = const { RefCell::new(None) };
}

#[cfg(feature = "z3-ffi")]
fn sanitize_c_name(name: &str) -> CString {
    CString::new(name).unwrap_or_else(|_| {
        let cleaned: String = name.chars().map(|c| if c == '\0' { '_' } else { c }).collect();
        CString::new(cleaned).expect("cleaned CString has no NUL bytes")
    })
}

/// Abstract numerical interval `[lo, hi]`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Interval {
    pub lo: i64,
    pub hi: i64,
}

impl Interval {
    pub const TOP: Self = Self { lo: i64::MIN, hi: i64::MAX };
    pub const EMPTY: Self = Self { lo: 1, hi: 0 };

    pub const fn singleton(v: i64) -> Self {
        Self { lo: v, hi: v }
    }

    pub fn contains(&self, v: i64) -> bool {
        v >= self.lo && v <= self.hi
    }

    pub fn refine_lt(self, bound: i64) -> Self {
        if bound == i64::MIN {
            return Self::EMPTY;
        }
        Self { lo: self.lo, hi: self.hi.min(bound - 1) }
    }

    pub fn refine_gt(self, bound: i64) -> Self {
        if bound == i64::MAX {
            return Self::EMPTY;
        }
        Self { lo: self.lo.max(bound + 1), hi: self.hi }
    }

    pub fn refine_ge(self, bound: i64) -> Self {
        Self { lo: self.lo.max(bound), hi: self.hi }
    }

    pub fn refine_le(self, bound: i64) -> Self {
        Self { lo: self.lo, hi: self.hi.min(bound) }
    }

    pub fn is_empty(&self) -> bool {
        self.lo > self.hi
    }
}

#[derive(Copy, Clone, Debug)]
pub enum LinearConstraint {
    Lt(i64),
    Le(i64),
    Gt(i64),
    Ge(i64),
    Eq(i64),
    Ne(i64),
}

/// Multi-variable relational constraint for Stage-2 SMT / DBM feasibility checking.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum RelConstraint {
    VarLtConst(String, i64),
    VarLeConst(String, i64),
    VarGtConst(String, i64),
    VarGeConst(String, i64),
    VarEqConst(String, i64),
    VarNeConst(String, i64),
    /// `lhs - rhs <= bound` (e.g. `i < len` is `VarSubVarLe("i", "len", -1)`).
    VarSubVarLe(String, String, i64),
    /// Bitmask range: `0 <= var <= (mask as i64)` (e.g., `y = x & 0xFF` -> `BitMaskBound("y", 0xFF)`).
    BitMaskBound(String, u64),
    /// Unsigned right-shift range: `0 <= var <= ((1 << (bits - shift)) - 1)`.
    RightShiftBound(String, u32, u32),
    /// Unsigned integer bit-width range: `0 <= var <= (2^bits - 1)` (clamped to `i64::MAX`).
    UnsignedRange(String, u32),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FeasibilityResult {
    Sat,
    Unsat,
    Unknown,
}

/// For a single difference d = x - y, all constraints are upper or lower
/// bounds on d. Widen before negation so i64::MIN remains exact.
fn single_difference(cs: &[RelConstraint]) -> Option<FeasibilityResult> {
    use RelConstraint::VarSubVarLe;
    let VarSubVarLe(x, y, _) = cs.first()? else { return None };
    let (mut lo, mut hi) = if x == y { (0, 0) } else { (i128::MIN, i128::MAX) };
    for c in cs {
        match c {
            VarSubVarLe(a, b, k) if a == x && b == y => hi = hi.min(i128::from(*k)),
            VarSubVarLe(a, b, k) if a == y && b == x => lo = lo.max(-i128::from(*k)),
            _ => return None,
        }
    }
    Some(if lo <= hi { FeasibilityResult::Sat } else { FeasibilityResult::Unsat })
}

/// Stage-2 multi-variable path feasibility checker:
/// 1. Runs exact Difference-Bound Matrix (Zone) closure in O(V^3) to detect UNSAT relational cycles.
/// 2. When `z3-ffi` feature is enabled, invokes a reused thread-local Z3 LIA solver with a 50ms timeout.
pub fn check_path_feasible(constraints: &[RelConstraint]) -> FeasibilityResult {
    if constraints.is_empty() {
        return FeasibilityResult::Sat;
    }

    if let Some(result) = single_difference(constraints) {
        return result;
    }
    let mut zone = crate::abstract_interp::ZoneDomain::new();
    let mut neq_checks: Vec<(&str, i64)> = Vec::new();
    for c in constraints {
        match c {
            RelConstraint::VarLtConst(v, k) => zone.refine_cond(v, None, *k, 0),
            RelConstraint::VarLeConst(v, k) => zone.refine_cond(v, None, *k, 1),
            RelConstraint::VarGtConst(v, k) => zone.refine_cond(v, None, *k, 2),
            RelConstraint::VarGeConst(v, k) => zone.refine_cond(v, None, *k, 3),
            RelConstraint::VarEqConst(v, k) => zone.refine_cond(v, None, *k, 4),
            RelConstraint::VarNeConst(v, k) => neq_checks.push((v.as_str(), *k)),
            RelConstraint::VarSubVarLe(l, r, b) => {
                let li = zone.get_or_insert_var(l);
                let ri = zone.get_or_insert_var(r);
                if li != 0 && ri != 0 {
                    zone.add_diff_constraint(li, ri, *b);
                }
            }
            RelConstraint::BitMaskBound(v, mask) => {
                let hi = (*mask).min(i64::MAX as u64) as i64;
                zone.refine_cond(v, None, 0, 3);  // v >= 0
                zone.refine_cond(v, None, hi, 1); // v <= mask
            }
            RelConstraint::RightShiftBound(v, bits, shift) => {
                let rem = bits.saturating_sub(*shift).min(63);
                let hi = if rem == 63 { i64::MAX } else { (1i64 << rem) - 1 };
                zone.refine_cond(v, None, 0, 3);
                zone.refine_cond(v, None, hi, 1);
            }
            RelConstraint::UnsignedRange(v, bits) => {
                let b = (*bits).min(63);
                let hi = if b == 63 { i64::MAX } else { (1i64 << b) - 1 };
                zone.refine_cond(v, None, 0, 3);
                zone.refine_cond(v, None, hi, 1);
            }
        }
        if zone.is_bottom {
            return FeasibilityResult::Unsat;
        }
    }
    for (v, k) in neq_checks {
        let iv = zone.interval_of(v);
        if iv.lo == iv.hi && iv.lo == k {
            return FeasibilityResult::Unsat;
        }
    }

    #[cfg(feature = "z3-ffi")]
    {
        return Z3_TLS.with(|cell| unsafe {
            let mut slot = cell.borrow_mut();
            let z3 = slot.get_or_insert_with(|| ThreadLocalZ3::new());
            let ctx = z3.ctx;
            let solver = z3.solver;
            let int_sort = z3.int_sort;

            Z3_solver_push(ctx, solver);

            let mut vars: rustc_hash::FxHashMap<&str, *mut c_void> =
                rustc_hash::FxHashMap::default();
            let mut get_var = |name| -> *mut c_void {
                if let Some(&v) = vars.get(name) {
                    return v;
                }
                let cs = sanitize_c_name(name);
                let sym = Z3_mk_string_symbol(ctx, cs.as_ptr());
                let c = Z3_mk_const(ctx, sym, int_sort);
                vars.insert(name, c);
                c
            };

            for c in constraints {
                let expr = match c {
                    RelConstraint::VarLtConst(v, k) => {
                        Z3_mk_lt(ctx, get_var(v), Z3_mk_int64(ctx, *k, int_sort))
                    }
                    RelConstraint::VarLeConst(v, k) => {
                        Z3_mk_le(ctx, get_var(v), Z3_mk_int64(ctx, *k, int_sort))
                    }
                    RelConstraint::VarGtConst(v, k) => {
                        Z3_mk_gt(ctx, get_var(v), Z3_mk_int64(ctx, *k, int_sort))
                    }
                    RelConstraint::VarGeConst(v, k) => {
                        Z3_mk_ge(ctx, get_var(v), Z3_mk_int64(ctx, *k, int_sort))
                    }
                    RelConstraint::VarEqConst(v, k) => {
                        Z3_mk_eq(ctx, get_var(v), Z3_mk_int64(ctx, *k, int_sort))
                    }
                    RelConstraint::VarNeConst(v, k) => {
                        let eq = Z3_mk_eq(ctx, get_var(v), Z3_mk_int64(ctx, *k, int_sort));
                        Z3_mk_not(ctx, eq)
                    }
                    RelConstraint::VarSubVarLe(l, r, b) => {
                        let args = [get_var(l), get_var(r)];
                        let diff = Z3_mk_sub(ctx, 2, args.as_ptr());
                        Z3_mk_le(ctx, diff, Z3_mk_int64(ctx, *b, int_sort))
                    }
                    RelConstraint::BitMaskBound(v, mask) => {
                        let hi = (*mask).min(i64::MAX as u64) as i64;
                        let vv = get_var(v);
                        Z3_solver_assert(ctx, solver, Z3_mk_ge(ctx, vv, Z3_mk_int64(ctx, 0, int_sort)));
                        Z3_mk_le(ctx, vv, Z3_mk_int64(ctx, hi, int_sort))
                    }
                    RelConstraint::RightShiftBound(v, bits, shift) => {
                        let rem = bits.saturating_sub(*shift).min(63);
                        let hi = if rem == 63 { i64::MAX } else { (1i64 << rem) - 1 };
                        let vv = get_var(v);
                        Z3_solver_assert(ctx, solver, Z3_mk_ge(ctx, vv, Z3_mk_int64(ctx, 0, int_sort)));
                        Z3_mk_le(ctx, vv, Z3_mk_int64(ctx, hi, int_sort))
                    }
                    RelConstraint::UnsignedRange(v, bits) => {
                        let b = (*bits).min(63);
                        let hi = if b == 63 { i64::MAX } else { (1i64 << b) - 1 };
                        let vv = get_var(v);
                        Z3_solver_assert(ctx, solver, Z3_mk_ge(ctx, vv, Z3_mk_int64(ctx, 0, int_sort)));
                        Z3_mk_le(ctx, vv, Z3_mk_int64(ctx, hi, int_sort))
                    }
                };
                Z3_solver_assert(ctx, solver, expr);
            }

            let res = Z3_solver_check(ctx, solver);
            Z3_solver_pop(ctx, solver, 1);
            match res {
                x if x == Z3Lbool::False as c_int => FeasibilityResult::Unsat,
                x if x == Z3Lbool::True as c_int => FeasibilityResult::Sat,
                _ => FeasibilityResult::Unknown,
            }
        });
    }

    #[cfg(not(feature = "z3-ffi"))]
    {
        FeasibilityResult::Sat
    }
}

/// On-demand Z3 SMT path feasibility checker with a strict 50ms timeout.
/// Returns `true` if the conjunction of `constraints` on integer variable `x` is SAT (feasible),
/// or `false` if UNSAT (mathematically impossible path -> suppress false positive).
pub fn z3_check_feasible(constraints: &[LinearConstraint]) -> bool {
    if constraints.is_empty() {
        return true;
    }
    #[cfg(feature = "z3-ffi")]
    {
        return Z3_TLS.with(|cell| unsafe {
            let mut slot = cell.borrow_mut();
            let z3 = slot.get_or_insert_with(|| ThreadLocalZ3::new());
            let ctx = z3.ctx;
            let solver = z3.solver;
            let int_sort = z3.int_sort;

            Z3_solver_push(ctx, solver);

            let x_name = CString::new("x").unwrap();
            let x_sym = Z3_mk_string_symbol(ctx, x_name.as_ptr());
            let x = Z3_mk_const(ctx, x_sym, int_sort);
            let min = Z3_mk_int64(ctx, i64::MIN, int_sort);
            let max = Z3_mk_int64(ctx, i64::MAX, int_sort);
            Z3_solver_assert(ctx, solver, Z3_mk_ge(ctx, x, min));
            Z3_solver_assert(ctx, solver, Z3_mk_le(ctx, x, max));

            for &c in constraints {
                let expr = match c {
                    LinearConstraint::Lt(v) => Z3_mk_lt(ctx, x, Z3_mk_int64(ctx, v, int_sort)),
                    LinearConstraint::Le(v) => Z3_mk_le(ctx, x, Z3_mk_int64(ctx, v, int_sort)),
                    LinearConstraint::Gt(v) => Z3_mk_gt(ctx, x, Z3_mk_int64(ctx, v, int_sort)),
                    LinearConstraint::Ge(v) => Z3_mk_ge(ctx, x, Z3_mk_int64(ctx, v, int_sort)),
                    LinearConstraint::Eq(v) => Z3_mk_eq(ctx, x, Z3_mk_int64(ctx, v, int_sort)),
                    LinearConstraint::Ne(v) => {
                        let eq = Z3_mk_eq(ctx, x, Z3_mk_int64(ctx, v, int_sort));
                        Z3_mk_not(ctx, eq)
                    }
                };
                Z3_solver_assert(ctx, solver, expr);
            }

            let res = Z3_solver_check(ctx, solver);
            Z3_solver_pop(ctx, solver, 1);
            res != (Z3Lbool::False as c_int)
        });
    }

    #[cfg(not(feature = "z3-ffi"))]
    {
        let mut iv = Interval::TOP;
        let mut neqs: Vec<i64> = Vec::new();
        for &c in constraints {
            match c {
                LinearConstraint::Lt(v) => iv = iv.refine_lt(v),
                LinearConstraint::Le(v) => iv = iv.refine_le(v),
                LinearConstraint::Gt(v) => iv = iv.refine_gt(v),
                LinearConstraint::Ge(v) => iv = iv.refine_ge(v),
                LinearConstraint::Eq(v) => {
                    iv = iv.refine_ge(v).refine_le(v);
                }
                LinearConstraint::Ne(v) => neqs.push(v),
            }
            if iv.is_empty() {
                return false;
            }
        }
        if iv.lo == iv.hi && neqs.contains(&iv.lo) {
            return false;
        }
        true
    }
}


/// Infers sound integer interval `[lo, hi]` for bitmask / bitwise-OR / shift expressions:
/// - `(x & 0xFF)` -> `[0, 255]`
/// - `(x & 0xFF) + 1` -> `[1, 256]`
/// - `(x | 1)` -> `[1, i64::MAX]` (proven non-zero!)
/// - `(1 << n)` / `(1U << n)` -> `[1, i64::MAX]` (proven non-zero for valid shift)
/// - `(x >> 24)` (for 32-bit) -> `[0, 255]`
pub fn infer_bitmask_or_shift_bounds(expr: &str) -> Option<(i64, i64)> {
    let t = expr.trim().trim_matches('(').trim_matches(')').trim();
    if t.is_empty() {
        return None;
    }
    // Check `(expr) + K` where K > 0
    if let Some((l, r)) = t.rsplit_once('+') {
        if let Some(k) = parse_int_lit(r.trim()) {
            if let Some((lo, hi)) = infer_bitmask_or_shift_bounds(l.trim()) {
                return Some((lo.saturating_add(k), hi.saturating_add(k)));
            }
        }
    }
    // Bitwise OR with non-zero constant: `x | K` (K > 0) -> always != 0 (at least 1 if unsigned/non-neg)
    if let Some((_, r)) = t.rsplit_once('|') {
        if !t.contains("||") {
            if let Some(k) = parse_int_lit(r.trim()) {
                if k > 0 {
                    return Some((k, i64::MAX));
                }
            }
        }
    }
    // Bitwise AND with constant mask: `x & mask` -> `[0, mask]`
    if let Some((_, r)) = t.rsplit_once('&') {
        if !t.contains("&&") {
            if let Some(mask) = parse_int_lit(r.trim()) {
                if mask >= 0 {
                    return Some((0, mask));
                }
            }
        }
    }
    // Left shift of positive constant: `1 << n`, `1U << n`, `1UL << n`
    if let Some((l, _)) = t.split_once("<<") {
        if let Some(base) = parse_int_lit(l.trim()) {
            if base > 0 {
                return Some((base, i64::MAX));
            }
        }
    }
    // Right shift by constant: `x >> k` (assuming up to 64-bit unsigned)
    if let Some((_, r)) = t.rsplit_once(">>") {
        if let Some(sh) = parse_int_lit(r.trim()) {
            if sh > 0 && sh < 63 {
                let hi = (1i64 << (63 - sh)) - 1;
                return Some((0, hi));
            }
        }
    }
    None
}

fn parse_int_lit(s: &str) -> Option<i64> {
    let t = s
        .trim()
        .trim_matches('(')
        .trim_matches(')')
        .trim()
        .trim_end_matches(|c| matches!(c, 'u' | 'U' | 'l' | 'L'));
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        i64::from_str_radix(bin, 2).ok()
    } else {
        t.parse::<i64>().ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn z3_proves_oob_unsat_when_guarded_and_sat_when_unguarded() {
        // Guarded: `x < 8` AND OOB condition `x >= 8` -> UNSAT (infeasible!)
        assert!(!z3_check_feasible(&[
            LinearConstraint::Lt(8),
            LinearConstraint::Ge(8),
        ]));
        // Unguarded: `x < 32` AND OOB condition `x >= 8` -> SAT (reachable bug!)
        assert!(z3_check_feasible(&[
            LinearConstraint::Lt(32),
            LinearConstraint::Ge(8),
        ]));
        // Div-by-zero guarded: `x > 0` AND `x == 0` -> UNSAT!
        assert!(!z3_check_feasible(&[
            LinearConstraint::Gt(0),
            LinearConstraint::Eq(0),
        ]));
    }

    #[test]
    fn exact_difference_handles_reversal_and_falls_back_on_mixed_inputs() {
        use FeasibilityResult::{Sat, Unsat};
        let d = |a: &str, b: &str, k| RelConstraint::VarSubVarLe(a.into(), b.into(), k);
        assert_eq!(single_difference(&[d("a", "a", -1)]), Some(Unsat));
        assert_eq!(single_difference(&[d("a", "a", 0)]), Some(Sat));
        assert_eq!(single_difference(&[d("a", "b", i64::MAX), d("b", "a", i64::MIN)]), Some(Unsat));
        assert_eq!(single_difference(&[d("a", "b", 1), d("b", "c", 0)]), None);
        assert_eq!(single_difference(&[d("a", "b", 1), RelConstraint::VarGeConst("a".into(), 0)]), None);
    }

    #[test]
    fn interval_handles_extreme_i64_bounds_and_rel_offset() {
        assert!(z3_check_feasible(&[LinearConstraint::Eq(i64::MAX)]));
        assert!(z3_check_feasible(&[LinearConstraint::Eq(i64::MIN)]));
        assert!(!z3_check_feasible(&[LinearConstraint::Lt(i64::MIN)]));
        assert!(!z3_check_feasible(&[LinearConstraint::Gt(i64::MAX)]));

        // l - r <= 5 AND r - l <= -6 -> 0 <= -1 -> UNSAT
        assert_eq!(
            check_path_feasible(&[
                RelConstraint::VarSubVarLe("l".into(), "r".into(), 5),
                RelConstraint::VarSubVarLe("r".into(), "l".into(), -6),
            ]),
            FeasibilityResult::Unsat
        );
        // l - r <= 5 AND r - l <= -5 -> l - r == 5 -> SAT
        assert_eq!(
            check_path_feasible(&[
                RelConstraint::VarSubVarLe("l".into(), "r".into(), 5),
                RelConstraint::VarSubVarLe("r".into(), "l".into(), -5),
            ]),
            FeasibilityResult::Sat
        );
    }

    #[test]
    fn smt_proves_bitmask_shift_and_unsigned_bounds() {
        // `y = x & 0xFF` AND `y > 255` -> UNSAT!
        assert_eq!(
            check_path_feasible(&[
                RelConstraint::BitMaskBound("y".into(), 0xFF),
                RelConstraint::VarGtConst("y".into(), 255),
            ]),
            FeasibilityResult::Unsat
        );
        // `z = (u32)x >> 24` AND `z >= 256` -> UNSAT!
        assert_eq!(
            check_path_feasible(&[
                RelConstraint::RightShiftBound("z".into(), 32, 24),
                RelConstraint::VarGeConst("z".into(), 256),
            ]),
            FeasibilityResult::Unsat
        );
        // `u` is uint8_t AND `u < 0` -> UNSAT!
        assert_eq!(
            check_path_feasible(&[
                RelConstraint::UnsignedRange("u".into(), 8),
                RelConstraint::VarLtConst("u".into(), 0),
            ]),
            FeasibilityResult::Unsat
        );
        assert_eq!(infer_bitmask_or_shift_bounds("(x & 0xFF) + 1"), Some((1, 256)));
        assert_eq!(infer_bitmask_or_shift_bounds("flags | 1"), Some((1, i64::MAX)));
        assert_eq!(infer_bitmask_or_shift_bounds("1U << n"), Some((1, i64::MAX)));
    }
}


/// Exact BitVector (`QF_BV`) symbolic constraint for Stage-2 demand-driven refutation.
#[derive(Clone, Debug)]
pub enum BvConstraint {
    /// `dst == (src & mask)`
    MaskEq(String, String, u64),
    /// `dst == (src | bits)`
    OrConstEq(String, String, u64),
    /// `dst == (src >> shift)` (logical unsigned right shift)
    LShrEq(String, String, u32),
    /// `dst == src + c`
    AddConstEq(String, String, i64),
    /// Signed comparisons against constant
    SltConst(String, i64),
    SleConst(String, i64),
    SgtConst(String, i64),
    SgeConst(String, i64),
    /// Unsigned comparisons against constant
    UltConst(String, u64),
    UleConst(String, u64),
    UgtConst(String, u64),
    UgeConst(String, u64),
    /// Exact bitvector equality / inequality
    EqConst(String, u64),
    NeConst(String, u64),
    /// Asserts that `var * factor` DOES overflow `bitwidth`-bit arithmetic (`!bvmul_no_overflow`).
    MulOverflows(String, u64, bool),
}

/// Stage-2 Demand-Driven Z3 `QF_BV` BitVector Path Feasibility Refuter.
/// Solves exact 32-bit or 64-bit bitmask, shift, bitwise-OR, wrap-around, and multiplication
/// overflow constraints with a 50ms timeout.
pub fn check_bv_path_feasible(constraints: &[BvConstraint], bitwidth: u32) -> FeasibilityResult {
    if constraints.is_empty() {
        return FeasibilityResult::Sat;
    }
    let bw = bitwidth.clamp(8, 64);
    let max_u: u64 = if bw >= 64 { u64::MAX } else { (1u64 << bw) - 1 };

    // Fast O(1) sound bitvector pre-check (also serves as exact fallback when z3-ffi is disabled):
    // 1. `(x | bits) == 0` where `(bits & max_u) != 0` is mathematically UNSAT.
    // 2. `var <= hi` AND `var * factor` overflows `bw`-bit unsigned when `hi <= max_u / factor` is UNSAT.
    {
        let mut eq_zero_vars: rustc_hash::FxHashSet<&str> = rustc_hash::FxHashSet::default();
        let mut ule_bounds: rustc_hash::FxHashMap<&str, u64> = rustc_hash::FxHashMap::default();
        for c in constraints {
            match c {
                BvConstraint::EqConst(v, 0) => { eq_zero_vars.insert(v.as_str()); }
                BvConstraint::UleConst(v, hi) => {
                    ule_bounds
                        .entry(v.as_str())
                        .and_modify(|e| *e = (*e).min(*hi))
                        .or_insert(*hi);
                }
                BvConstraint::UltConst(v, hi) => {
                    let eff = hi.saturating_sub(1);
                    ule_bounds
                        .entry(v.as_str())
                        .and_modify(|e| *e = (*e).min(eff))
                        .or_insert(eff);
                }
                _ => {}
            }
        }
        for c in constraints {
            match c {
                BvConstraint::OrConstEq(dst, _, bits) if (*bits & max_u) != 0 => {
                    if eq_zero_vars.contains(dst.as_str()) {
                        return FeasibilityResult::Unsat;
                    }
                }
                BvConstraint::MulOverflows(v, factor, is_signed) => {
                    let limit = if *is_signed {
                        (max_u >> 1) / (*factor).max(1)
                    } else {
                        max_u / (*factor).max(1)
                    };
                    if ule_bounds.get(v.as_str()).is_some_and(|&hi| hi <= limit) {
                        return FeasibilityResult::Unsat;
                    }
                }
                _ => {}
            }
        }
    }

    #[cfg(feature = "z3-ffi")]
    {
        return Z3_TLS.with(|cell| unsafe {
            let mut slot = cell.borrow_mut();
            let z3 = slot.get_or_insert_with(|| ThreadLocalZ3::new());
            let ctx = z3.ctx;
            let solver = z3.solver;
            let bv_sort = Z3_mk_bv_sort(ctx, bw);

            Z3_solver_push(ctx, solver);

            let mut vars: rustc_hash::FxHashMap<String, *mut c_void> =
                rustc_hash::FxHashMap::default();
            let mut get_bv = |name: &str| -> *mut c_void {
                if let Some(&v) = vars.get(name) {
                    return v;
                }
                let cs = sanitize_c_name(name);
                let sym = Z3_mk_string_symbol(ctx, cs.as_ptr());
                let c = Z3_mk_const(ctx, sym, bv_sort);
                vars.insert(name.to_string(), c);
                c
            };

            for c in constraints {
                let expr = match c {
                    BvConstraint::MaskEq(dst, src, mask) => {
                        let m = Z3_mk_unsigned_int64(ctx, *mask, bv_sort);
                        let and_e = Z3_mk_bvand(ctx, get_bv(src), m);
                        Z3_mk_eq(ctx, get_bv(dst), and_e)
                    }
                    BvConstraint::OrConstEq(dst, src, bits) => {
                        let b = Z3_mk_unsigned_int64(ctx, *bits, bv_sort);
                        let or_e = Z3_mk_bvor(ctx, get_bv(src), b);
                        Z3_mk_eq(ctx, get_bv(dst), or_e)
                    }
                    BvConstraint::LShrEq(dst, src, shift) => {
                        let sh = Z3_mk_unsigned_int64(ctx, *shift as u64, bv_sort);
                        let shr_e = Z3_mk_bvlshr(ctx, get_bv(src), sh);
                        Z3_mk_eq(ctx, get_bv(dst), shr_e)
                    }
                    BvConstraint::AddConstEq(dst, src, k) => {
                        let kv = Z3_mk_unsigned_int64(ctx, *k as u64, bv_sort);
                        let add_e = Z3_mk_bvadd(ctx, get_bv(src), kv);
                        Z3_mk_eq(ctx, get_bv(dst), add_e)
                    }
                    BvConstraint::SltConst(v, k) => {
                        Z3_mk_bvslt(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k as u64, bv_sort))
                    }
                    BvConstraint::SleConst(v, k) => {
                        Z3_mk_bvsle(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k as u64, bv_sort))
                    }
                    BvConstraint::SgtConst(v, k) => {
                        Z3_mk_bvsgt(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k as u64, bv_sort))
                    }
                    BvConstraint::SgeConst(v, k) => {
                        Z3_mk_bvsge(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k as u64, bv_sort))
                    }
                    BvConstraint::UltConst(v, k) => {
                        Z3_mk_bvult(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k, bv_sort))
                    }
                    BvConstraint::UleConst(v, k) => {
                        Z3_mk_bvule(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k, bv_sort))
                    }
                    BvConstraint::UgtConst(v, k) => {
                        Z3_mk_bvugt(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k, bv_sort))
                    }
                    BvConstraint::UgeConst(v, k) => {
                        Z3_mk_bvuge(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k, bv_sort))
                    }
                    BvConstraint::EqConst(v, k) => {
                        Z3_mk_eq(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k, bv_sort))
                    }
                    BvConstraint::NeConst(v, k) => {
                        let eq = Z3_mk_eq(ctx, get_bv(v), Z3_mk_unsigned_int64(ctx, *k, bv_sort));
                        Z3_mk_not(ctx, eq)
                    }
                    BvConstraint::MulOverflows(v, factor, is_signed) => {
                        let max_u: u64 = if bw >= 64 { u64::MAX } else { (1u64 << bw) - 1 };
                        let limit = if *is_signed { (max_u >> 1) / (*factor).max(1) } else { max_u / (*factor).max(1) };
                        let lim_ast = Z3_mk_unsigned_int64(ctx, limit, bv_sort);
                        if *is_signed {
                            Z3_mk_bvsgt(ctx, get_bv(v), lim_ast)
                        } else {
                            Z3_mk_bvugt(ctx, get_bv(v), lim_ast)
                        }
                    }
                };
                Z3_solver_assert(ctx, solver, expr);
            }

            let res = Z3_solver_check(ctx, solver);
            Z3_solver_pop(ctx, solver, 1);
            match res {
                x if x == Z3Lbool::False as c_int => FeasibilityResult::Unsat,
                x if x == Z3Lbool::True as c_int => FeasibilityResult::Sat,
                _ => FeasibilityResult::Unknown,
            }
        });
    }
    #[cfg(not(feature = "z3-ffi"))]
    {
        let _ = bw;
        FeasibilityResult::Sat
    }
}

/// Checks via Z3 `QF_BV` whether `var * factor` can overflow `bitwidth`-bit unsigned arithmetic
/// given the known interval `[lo, hi]` for `var`. Returns `FeasibilityResult::Unsat` if
/// mathematically proven overflow-free, or `Sat` if an overflowing input exists.
pub fn check_bvmul_can_overflow(
    var: &str,
    factor: u64,
    lo: Option<i64>,
    hi: Option<i64>,
    bitwidth: u32,
) -> FeasibilityResult {
    if factor <= 1 {
        return FeasibilityResult::Unsat;
    }
    let mut cs = Vec::new();
    if let Some(l) = lo {
        if l >= 0 {
            cs.push(BvConstraint::UgeConst(var.to_string(), l as u64));
        }
    }
    if let Some(h) = hi {
        if h >= 0 {
            cs.push(BvConstraint::UleConst(var.to_string(), h as u64));
        }
    }
    cs.push(BvConstraint::MulOverflows(var.to_string(), factor, false));
    check_bv_path_feasible(&cs, bitwidth)
}
