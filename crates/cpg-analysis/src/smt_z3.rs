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
#[derive(Clone, Debug)]
pub enum RelConstraint {
    VarLtConst(String, i64),
    VarLeConst(String, i64),
    VarGtConst(String, i64),
    VarGeConst(String, i64),
    VarEqConst(String, i64),
    VarNeConst(String, i64),
    /// `lhs - rhs <= bound` (e.g. `i < len` is `VarSubVarLe("i", "len", -1)`).
    VarSubVarLe(String, String, i64),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FeasibilityResult {
    Sat,
    Unsat,
    Unknown,
}

/// Stage-2 multi-variable path feasibility checker:
/// 1. Runs exact Difference-Bound Matrix (Zone) closure in O(V^3) to detect UNSAT relational cycles.
/// 2. When `z3-ffi` feature is enabled, invokes a reused thread-local Z3 LIA solver with a 50ms timeout.
pub fn check_path_feasible(constraints: &[RelConstraint]) -> FeasibilityResult {
    if constraints.is_empty() {
        return FeasibilityResult::Sat;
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
}
