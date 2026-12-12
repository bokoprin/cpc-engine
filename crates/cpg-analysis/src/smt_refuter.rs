//! Lightweight Delayed Z3 SMT-LIB2 Refuter (`QF_NIA` + `QF_BV`) for V2 SSA IR.
//!
//! Only invoked lazily when V2 Reduced-Product Abstract Interpretation yields `MayBug`
//! on a division/modulo or array bounds site (so `MustSafe` and `MustBug` incur zero overhead).
//! Soundness: upgrades `MayBug -> MustSafe` **only** when Z3 proves the bug condition
//! is strictly `unsat` under the sound abstract invariants + exact SSA backward slice.

use cpg_builder::{SsaInstMeta, SsaOp, TuShard};
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};

const SYM_NONE: u32 = u32::MAX;
const MIN_B: i64 = -(1i64 << 50);
const MAX_B: i64 = 1i64 << 50;

static Z3_AVAILABLE: OnceLock<bool> = OnceLock::new();
static SMT_CACHE: OnceLock<Mutex<FxHashMap<String, bool>>> = OnceLock::new();

/// Returns true iff Z3 delayed SMT refutation is enabled and `z3` is callable.
pub fn is_smt_enabled() -> bool {
    if std::env::var("CPG_DISABLE_SMT").ok().as_deref() == Some("1") {
        return false;
    }
    *Z3_AVAILABLE.get_or_init(|| {
        Command::new("z3")
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
    })
}

/// Snapshot of sound abstract invariants at the point of a candidate `MayBug` check.
pub struct SmtQueryContext<'a> {
    pub shard: &'a TuShard,
    pub block_insts: &'a [SsaInstMeta],
    pub div_inst_idx: usize,
    pub div_val_id: u32,
    /// `var_name -> (lo, hi, nonzero)`
    pub var_bounds: &'a FxHashMap<String, (i64, i64, bool)>,
    /// `(a, b) -> c` meaning `a - b <= c`
    pub diffs: &'a FxHashMap<(String, String), i64>,
    /// `(a, b) -> c` meaning `a + b >= c`
    pub sum_lb: &'a FxHashMap<(String, String), i64>,
}

fn smt_int(v: i64) -> String {
    if v < 0 {
        format!("(- {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}

fn smt_bv64(v: i64) -> String {
    format!("#x{:016x}", v as u64)
}

fn run_z3_unsat(script: String) -> bool {
    let cache = SMT_CACHE.get_or_init(|| Mutex::new(FxHashMap::default()));
    if let Ok(guard) = cache.lock() {
        if let Some(&cached) = guard.get(&script) {
            return cached;
        }
    }

    let is_unsat = (|| -> Option<bool> {
        let mut child = Command::new("z3")
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .ok()?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(script.as_bytes());
        }
        let output = child.wait_with_output().ok()?;
        if !output.status.success() {
            return Some(false);
        }
        let out_str = std::str::from_utf8(&output.stdout).ok()?.trim();
        Some(out_str.lines().next().map(str::trim) == Some("unsat"))
    })()
    .unwrap_or(false);

    if let Ok(mut guard) = cache.lock() {
        if guard.len() < 4096 {
            guard.insert(script, is_unsat);
        }
    }
    is_unsat
}

fn build_block_maps<'a>(
    ctx: &'a SmtQueryContext<'a>,
) -> (FxHashMap<u32, &'a SsaInstMeta>, FxHashMap<u32, u32>) {
    let mut def_map: FxHashMap<u32, &'a SsaInstMeta> = FxHashMap::default();
    let mut latest_store: FxHashMap<String, u32> = FxHashMap::default();
    let mut load_alias: FxHashMap<u32, u32> = FxHashMap::default();
    for inst in &ctx.block_insts[..=ctx.div_inst_idx.min(ctx.block_insts.len().saturating_sub(1))] {
        if inst.dst_val != SYM_NONE {
            def_map.insert(inst.dst_val, inst);
        }
        if inst.op == SsaOp::Store as u8 && inst.sym_id != SYM_NONE && inst.src2_val != SYM_NONE {
            let vname = ctx.shard.symbol_str(inst.sym_id);
            if !vname.is_empty() {
                latest_store.insert(vname.to_string(), inst.src2_val);
            }
        } else if inst.op == SsaOp::Load as u8 && inst.sym_id != SYM_NONE && inst.dst_val != SYM_NONE {
            let vname = ctx.shard.symbol_str(inst.sym_id);
            if let Some(&rhs_vid) = latest_store.get(vname) {
                load_alias.insert(inst.dst_val, rhs_vid);
            }
        }
    }
    (def_map, load_alias)
}

fn intern_var(var_ids: &mut FxHashMap<String, usize>, name: &str) -> String {
    let next = var_ids.len();
    let id = *var_ids.entry(name.to_string()).or_insert(next);
    format!("v_{}", id)
}

fn build_nia_expr(
    val_id: u32,
    def_map: &FxHashMap<u32, &SsaInstMeta>,
    load_alias: &FxHashMap<u32, u32>,
    shard: &TuShard,
    var_ids: &mut FxHashMap<String, usize>,
    fresh_counter: &mut usize,
    depth: u8,
) -> Option<String> {
    if val_id == SYM_NONE || depth > 10 {
        return None;
    }
    if let Some(&aliased) = load_alias.get(&val_id) {
        if aliased != val_id {
            if let Some(e) = build_nia_expr(aliased, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1) {
                return Some(e);
            }
        }
    }
    let Some(&inst) = def_map.get(&val_id) else {
        return None;
    };
    let op = inst.op;
    let sym = if inst.sym_id != SYM_NONE {
        shard.symbol_str(inst.sym_id)
    } else {
        ""
    };
    match op {
        x if x == SsaOp::ConstInt as u8 => Some(smt_int(inst.const_val)),
        x if x == SsaOp::Load as u8 || x == SsaOp::Param as u8 || x == SsaOp::FieldLoad as u8 => {
            if !sym.is_empty() {
                Some(intern_var(var_ids, sym))
            } else {
                *fresh_counter += 1;
                Some(format!("u_{}", *fresh_counter))
            }
        }
        x if x == SsaOp::Copy as u8 => {
            let is_narrow = (inst.flags & cpg_builder::SsaFlags::HAS_CONST_VAL) == 0
                && inst.const_val != cpg_builder::NO_INT_VAL
                && inst.const_val > 0;
            if is_narrow {
                let src_bits = (inst.const_val >> 16) as u32;
                let dst_bits = (inst.const_val & 0xFFFF) as u32;
                if dst_bits > 0 && dst_bits < src_bits && dst_bits < 64 {
                    let a = build_nia_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
                    let is_unsigned = (inst.flags & cpg_builder::SsaFlags::IS_UNSIGNED) != 0;
                    if is_unsigned && dst_bits <= 60 {
                        let modulus = 1i64 << dst_bits;
                        return Some(format!("(mod {} {})", a, smt_int(modulus)));
                    }
                    *fresh_counter += 1;
                    return Some(format!("u_{}", *fresh_counter));
                }
            }
            build_nia_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)
        }
        x if x == SsaOp::Neg as u8 => {
            let a = build_nia_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(- {})", a))
        }
        x if x == SsaOp::Add as u8 => {
            let a = build_nia_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_nia_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(+ {} {})", a, b))
        }
        x if x == SsaOp::Sub as u8 => {
            let a = build_nia_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_nia_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(- {} {})", a, b))
        }
        x if x == SsaOp::Mul as u8 => {
            let a = build_nia_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_nia_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(* {} {})", a, b))
        }
        x if x == SsaOp::Div as u8 => {
            let a = build_nia_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_nia_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(div {} {})", a, b))
        }
        _ => None,
    }
}

/// Builds a 64-bit `QF_BV` bit-vector SMT-LIB2 expression (handles bitwise masks, shifts, and wrap-around).
fn build_bv_expr(
    val_id: u32,
    def_map: &FxHashMap<u32, &SsaInstMeta>,
    load_alias: &FxHashMap<u32, u32>,
    shard: &TuShard,
    var_ids: &mut FxHashMap<String, usize>,
    fresh_counter: &mut usize,
    depth: u8,
) -> Option<String> {
    if val_id == SYM_NONE || depth > 10 {
        return None;
    }
    if let Some(&aliased) = load_alias.get(&val_id) {
        if aliased != val_id {
            if let Some(e) = build_bv_expr(aliased, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1) {
                return Some(e);
            }
        }
    }
    let Some(&inst) = def_map.get(&val_id) else {
        return None;
    };
    let op = inst.op;
    let is_unsigned = (inst.flags & cpg_builder::SsaFlags::IS_UNSIGNED) != 0;
    let sym = if inst.sym_id != SYM_NONE {
        shard.symbol_str(inst.sym_id)
    } else {
        ""
    };
    match op {
        x if x == SsaOp::ConstInt as u8 => Some(smt_bv64(inst.const_val)),
        x if x == SsaOp::Load as u8 || x == SsaOp::Param as u8 || x == SsaOp::FieldLoad as u8 => {
            if !sym.is_empty() {
                Some(intern_var(var_ids, sym))
            } else {
                *fresh_counter += 1;
                Some(format!("u_{}", *fresh_counter))
            }
        }
        x if x == SsaOp::Copy as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let is_narrow = (inst.flags & cpg_builder::SsaFlags::HAS_CONST_VAL) == 0
                && inst.const_val != cpg_builder::NO_INT_VAL
                && inst.const_val > 0;
            if is_narrow {
                let src_bits = (inst.const_val >> 16) as u32;
                let dst_bits = (inst.const_val & 0xFFFF) as u32;
                if dst_bits > 0 && dst_bits < src_bits && dst_bits < 64 {
                    if is_unsigned {
                        let mask = (1u64 << dst_bits) - 1;
                        return Some(format!("(bvand {} #x{:016x})", a, mask));
                    } else {
                        let hi = dst_bits - 1;
                        let ext = 64 - dst_bits;
                        return Some(format!("((_ sign_extend {}) ((_ extract {} 0) {}))", ext, hi, a));
                    }
                }
            }
            Some(a)
        }
        x if x == SsaOp::Neg as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(bvneg {})", a))
        }
        x if x == SsaOp::Add as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_bv_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(bvadd {} {})", a, b))
        }
        x if x == SsaOp::Sub as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_bv_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(bvsub {} {})", a, b))
        }
        x if x == SsaOp::Mul as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_bv_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(bvmul {} {})", a, b))
        }
        x if x == SsaOp::BitAnd as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_bv_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(bvand {} {})", a, b))
        }
        x if x == SsaOp::BitOr as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_bv_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(bvor {} {})", a, b))
        }
        x if x == SsaOp::BitXor as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_bv_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(bvxor {} {})", a, b))
        }
        x if x == SsaOp::Shl as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_bv_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            Some(format!("(bvshl {} {})", a, b))
        }
        x if x == SsaOp::Shr as u8 => {
            let a = build_bv_expr(inst.src1_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            let b = build_bv_expr(inst.src2_val, def_map, load_alias, shard, var_ids, fresh_counter, depth + 1)?;
            if is_unsigned {
                Some(format!("(bvlshr {} {})", a, b))
            } else {
                Some(format!("(bvashr {} {})", a, b))
            }
        }
        _ => None,
    }
}

fn emit_nia_invariants(
    script: &mut String,
    ctx: &SmtQueryContext<'_>,
    var_ids: &FxHashMap<String, usize>,
    fresh_counter: usize,
) {
    let mut vars_sorted: Vec<(&String, &usize)> = var_ids.iter().collect();
    vars_sorted.sort_by_key(|(_, &id)| id);
    let mut mentioned_vars: FxHashSet<&str> = FxHashSet::default();
    for &(vname, &vid) in &vars_sorted {
        mentioned_vars.insert(vname.as_str());
        script.push_str(&format!("(declare-const v_{} Int)\n", vid));
        if let Some(&(lo, hi, nonzero)) = ctx.var_bounds.get(vname.as_str()) {
            if lo > MIN_B {
                script.push_str(&format!("(assert (>= v_{} {}))\n", vid, smt_int(lo)));
            }
            if hi < MAX_B {
                script.push_str(&format!("(assert (<= v_{} {}))\n", vid, smt_int(hi)));
            }
            if nonzero {
                script.push_str(&format!("(assert (not (= v_{} 0)))\n", vid));
            }
        }
    }
    for u in 1..=fresh_counter {
        script.push_str(&format!("(declare-const u_{} Int)\n", u));
    }
    for ((a, b), &c) in ctx.diffs {
        if let (Some(&ia), Some(&ib)) = (var_ids.get(a.as_str()), var_ids.get(b.as_str())) {
            if c > MIN_B && c < MAX_B {
                script.push_str(&format!("(assert (<= (- v_{} v_{}) {}))\n", ia, ib, smt_int(c)));
            }
        }
    }
    for ((a, b), &c) in ctx.sum_lb {
        if let (Some(&ia), Some(&ib)) = (var_ids.get(a.as_str()), var_ids.get(b.as_str())) {
            if c > MIN_B && c < MAX_B {
                script.push_str(&format!("(assert (>= (+ v_{} v_{}) {}))\n", ia, ib, smt_int(c)));
            }
        }
    }
}

fn emit_bv_invariants(
    script: &mut String,
    ctx: &SmtQueryContext<'_>,
    var_ids: &FxHashMap<String, usize>,
    fresh_counter: usize,
) {
    let mut vars_sorted: Vec<(&String, &usize)> = var_ids.iter().collect();
    vars_sorted.sort_by_key(|(_, &id)| id);
    for &(vname, &vid) in &vars_sorted {
        script.push_str(&format!("(declare-const v_{} (_ BitVec 64))\n", vid));
        if let Some(&(lo, hi, nonzero)) = ctx.var_bounds.get(vname.as_str()) {
            if lo > MIN_B {
                script.push_str(&format!("(assert (bvsge v_{} {}))\n", vid, smt_bv64(lo)));
            }
            if hi < MAX_B {
                script.push_str(&format!("(assert (bvsle v_{} {}))\n", vid, smt_bv64(hi)));
            }
            if nonzero {
                script.push_str(&format!("(assert (not (= v_{} #x0000000000000000)))\n", vid));
            }
        }
    }
    for u in 1..=fresh_counter {
        script.push_str(&format!("(declare-const u_{} (_ BitVec 64))\n", u));
    }
}

/// Attempts to refute `divisor == 0` using Z3 (`QF_NIA` first, then `QF_BV` bit-vector fallback, 50ms timeout).
/// Returns `true` ONLY when Z3 mathematically proves `unsat` (division by zero is impossible).
pub fn refute_div_zero_with_z3(ctx: &SmtQueryContext<'_>) -> bool {
    if !is_smt_enabled() {
        return false;
    }
    let (def_map, load_alias) = build_block_maps(ctx);

    // 1. Try QF_NIA (fast & handles relational diffs/sum_lb + nonlinear products)
    let mut var_ids: FxHashMap<String, usize> = FxHashMap::default();
    let mut fresh_counter: usize = 0;
    if let Some(div_expr) = build_nia_expr(
        ctx.div_val_id,
        &def_map,
        &load_alias,
        ctx.shard,
        &mut var_ids,
        &mut fresh_counter,
        0,
    ) {
        if !var_ids.is_empty() || div_expr.starts_with('(') {
            let mut script = String::with_capacity(512);
            script.push_str("(set-option :timeout 50)\n(set-logic QF_NIA)\n");
            emit_nia_invariants(&mut script, ctx, &var_ids, fresh_counter);
            script.push_str(&format!("(assert (= {} 0))\n(check-sat)\n", div_expr));
            if run_z3_unsat(script) {
                return true;
            }
        }
    }

    // 2. Try QF_BV (64-bit bit-vector fallback for bitwise masks, shifts, and wrap-around)
    let mut bv_var_ids: FxHashMap<String, usize> = FxHashMap::default();
    let mut bv_fresh: usize = 0;
    if let Some(bv_expr) = build_bv_expr(
        ctx.div_val_id,
        &def_map,
        &load_alias,
        ctx.shard,
        &mut bv_var_ids,
        &mut bv_fresh,
        0,
    ) {
        if bv_expr.contains("(bv") {
            let mut script = String::with_capacity(512);
            script.push_str("(set-option :timeout 50)\n(set-logic QF_BV)\n");
            emit_bv_invariants(&mut script, ctx, &bv_var_ids, bv_fresh);
            script.push_str(&format!("(assert (= {} #x0000000000000000))\n(check-sat)\n", bv_expr));
            if run_z3_unsat(script) {
                return true;
            }
        }
    }

    false
}

/// Attempts to refute array out-of-bounds (`idx < 0 || idx >= cap`) using Z3 (`QF_NIA` + `QF_BV`).
/// Returns `true` ONLY when Z3 mathematically proves `unsat` (index is strictly in `[0, cap)`).
pub fn refute_oob_with_z3(ctx: &SmtQueryContext<'_>, cap: i64) -> bool {
    if !is_smt_enabled() || cap <= 0 || cap >= MAX_B {
        return false;
    }
    let (def_map, load_alias) = build_block_maps(ctx);

    // 1. Try QF_NIA
    let mut var_ids: FxHashMap<String, usize> = FxHashMap::default();
    let mut fresh_counter: usize = 0;
    if let Some(idx_expr) = build_nia_expr(
        ctx.div_val_id,
        &def_map,
        &load_alias,
        ctx.shard,
        &mut var_ids,
        &mut fresh_counter,
        0,
    ) {
        if !var_ids.is_empty() || idx_expr.starts_with('(') {
            let mut script = String::with_capacity(512);
            script.push_str("(set-option :timeout 50)\n(set-logic QF_NIA)\n");
            emit_nia_invariants(&mut script, ctx, &var_ids, fresh_counter);
            script.push_str(&format!(
                "(assert (or (< {} 0) (>= {} {})))\n(check-sat)\n",
                idx_expr,
                idx_expr,
                smt_int(cap)
            ));
            if run_z3_unsat(script) {
                return true;
            }
        }
    }

    // 2. Try QF_BV (e.g. `arr[x & 7]` where cap == 8)
    let mut bv_var_ids: FxHashMap<String, usize> = FxHashMap::default();
    let mut bv_fresh: usize = 0;
    if let Some(bv_expr) = build_bv_expr(
        ctx.div_val_id,
        &def_map,
        &load_alias,
        ctx.shard,
        &mut bv_var_ids,
        &mut bv_fresh,
        0,
    ) {
        if bv_expr.contains("(bv") {
            let mut script = String::with_capacity(512);
            script.push_str("(set-option :timeout 50)\n(set-logic QF_BV)\n");
            emit_bv_invariants(&mut script, ctx, &bv_var_ids, bv_fresh);
            script.push_str(&format!(
                "(assert (or (bvslt {} #x0000000000000000) (bvsge {} {})))\n(check-sat)\n",
                bv_expr,
                bv_expr,
                smt_bv64(cap)
            ));
            if run_z3_unsat(script) {
                return true;
            }
        }
    }

    false
}
