//! V2 Unified SSA IR + Reduced-Product Abstract Interpretation Suite (30 Paired TP/TN Cases).
//! Verifies:
//! 1. Loop-invariant widening (`for (int i = 1; ...)`, `s = s + 2`)
//! 2. Relational difference constraints (`if (hi > lo) x / (hi - lo)`)
//! 3. Signed/unsigned interval arithmetic (`unsigned n + 1`, `n >= 0 => n + 1`)
//! 4. Disjunctive non-zero bitwise ops (`raw | 1` vs `raw & 1`)
//! 5. Branch refinement & ternary join (`flag ? 4 : 8`, `d < 0`, `switch` case constants)
//! 6. Soundness under address-of mutation (`mutate(&d)`)
//! 7. Bottom-up relational interprocedural summaries (`int rc = init(&p); if (rc == 0) *p`)
//! 8. Return-interval interprocedural propagation (`get_stride()` -> `[4, 8]`)
//! 9. Field-sensitive symbolic heap & short-circuit `||` vs `&&` combined proof

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;

struct Case {
    name: &'static str,
    code: &'static str,
    expected_rule: Option<&'static str>,
}

fn eval_case(c: &Case) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("cpg_v2ai_{}_{}", std::process::id(), c.name));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let file = dir.join("test.c");
    std::fs::write(&file, c.code).expect("write");

    let cmd = CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec!["clang".into(), file.to_string_lossy().into_owned()],
    };
    let clang_bin = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tools/cpg-clang-extract/cpg-clang-extract");
    let shard = ClangNativeExtractor::new(&clang_bin)
        .extract(&cmd, 0)
        .expect("clang extract must succeed");
    assert!(
        !shard.ssa_blocks.is_empty(),
        "case `{}` produced no V2 SSA blocks",
        c.name
    );

    let shards = vec![shard];
    let lib_db = LibraryModelDb::builtin();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let tu_names = vec!["test.c".to_string()];
    let rules: Vec<String> =
        run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect();
    let _ = std::fs::remove_dir_all(&dir);
    rules
}

#[test]
fn v2_ssa_ai_30_paired_suite_100_percent_f1() {
    let cases = vec![
        // 1. Loop-invariant widening: i = 1; i < n; i++
        Case {
            name: "01_loop_inc_safe",
            code: r#"
int f(int x, int n) {
    int sum = 0;
    for (int i = 1; i < n; i++) {
        sum += x / i;
    }
    return sum;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "02_loop_inc_zero_bug",
            code: r#"
int f(int x, int n) {
    int sum = 0;
    for (int i = 0; i < n; i++) {
        sum += x / i;
    }
    return sum;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 2. Loop step +2 from positive vs crossing zero
        Case {
            name: "03_loop_step2_safe",
            code: r#"
int f(int x, int limit) {
    int total = 0;
    for (int s = 2; s < limit; s = s + 2) {
        total += x / s;
    }
    return total;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "04_loop_step2_cross_zero_bug",
            code: r#"
int f(int x, int limit) {
    int total = 0;
    for (int s = -2; s < limit; s = s + 2) {
        total += x / s;
    }
    return total;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 3. Relational difference: hi > lo => hi - lo >= 1
        Case {
            name: "05_rel_diff_gt_safe",
            code: r#"
int f(int x, int hi, int lo) {
    if (hi > lo) {
        int span = hi - lo;
        return x / span;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "06_rel_diff_ge_bug",
            code: r#"
int f(int x, int hi, int lo) {
    if (hi >= lo) {
        int span = hi - lo;
        return x / span;
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 4. Unsigned + 1 vs Signed + 1
        Case {
            name: "07_unsigned_plus1_safe",
            code: r#"
unsigned int f(unsigned int x, unsigned int n) {
    unsigned int d = n + 1u;
    return x / d;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "08_signed_plus1_bug",
            code: r#"
int f(int x, int n) {
    int d = n + 1;
    return x / d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 5. Bitwise OR non-zero vs Bitwise AND maybe-zero
        Case {
            name: "09_bitor_nonzero_safe",
            code: r#"
int f(int x, int raw) {
    int d = raw | 1;
    return x / d;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "10_bitand_maybezero_bug",
            code: r#"
int f(int x, int raw) {
    int d = raw & 1;
    return x / d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 6. Ternary join preserving non-zero vs zero branch
        Case {
            name: "11_ternary_nonzero_safe",
            code: r#"
int f(int x, int flag) {
    int d = flag ? 4 : 8;
    return x / d;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "12_ternary_zero_bug",
            code: r#"
int f(int x, int flag) {
    int d = flag ? 4 : 0;
    return x / d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 7. Negative branch refinement: d < 0 vs d <= 0
        Case {
            name: "13_neg_branch_safe",
            code: r#"
int f(int x, int d) {
    if (d < 0) {
        return x / d;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "14_le_zero_branch_bug",
            code: r#"
int f(int x, int d) {
    if (d <= 0) {
        return x / d;
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 8. Soundness under address-of mutation
        Case {
            name: "15_byval_call_preserves_safe",
            code: r#"
extern void observe(int v);
int f(int x) {
    int d = 4;
    observe(d);
    return x / d;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "16_addrof_call_kills_bug",
            code: r#"
extern void mutate(int *v);
int f(int x) {
    int d = 4;
    mutate(&d);
    return x / d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 9. Bottom-up relational summary via return-code variable
        Case {
            name: "17_rel_summary_rc_var_safe",
            code: r#"
#include <stdlib.h>
static int alloc_out(int **out) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return -1;
    *p = 42;
    *out = p;
    return 0;
}
int f(void) {
    int *p = NULL;
    int rc = alloc_out(&p);
    if (rc == 0) {
        int v = *p;
        free(p);
        return v;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "18_rel_summary_rc_var_bug",
            code: r#"
#include <stdlib.h>
static int alloc_out(int **out) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return -1;
    *p = 42;
    *out = p;
    return 0;
}
int f(void) {
    int *p = NULL;
    int rc = alloc_out(&p);
    if (rc != 0) {
        return *p;
    }
    free(p);
    return 0;
}
"#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 10. Direct call condition relational summary
        Case {
            name: "19_rel_summary_direct_safe",
            code: r#"
#include <stdlib.h>
static int alloc_buf(int **out) {
    int *q = (int *)malloc(sizeof(int));
    if (!q) return -1;
    *out = q;
    return 0;
}
int f(void) {
    int *p = NULL;
    if (alloc_buf(&p) == 0) {
        *p = 7;
        free(p);
        return 1;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "20_rel_summary_unchecked_bug",
            code: r#"
#include <stdlib.h>
int f(void) {
    int *p = (int *)malloc(sizeof(int));
    *p = 7;
    free(p);
    return 1;
}
"#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 11. Field-sensitive symbolic heap
        Case {
            name: "21_field_heap_nonnull_safe",
            code: r#"
#include <stdlib.h>
struct Box { int *p; };
int f(struct Box *b) {
    if (!b) return 0;
    int local = 9;
    b->p = &local;
    return *(b->p);
}
"#,
            expected_rule: None,
        },
        Case {
            name: "22_field_heap_unchecked_alloc_bug",
            code: r#"
#include <stdlib.h>
struct Box { int *p; };
int f(void) {
    struct Box *b = (struct Box *)malloc(sizeof(struct Box));
    return *(b->p);
}
"#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 12. Switch case constant refinement
        Case {
            name: "23_switch_nonzero_case_safe",
            code: r#"
int f(int x, int d) {
    switch (d) {
        case 2:
        case 4:
            return x / d;
        default:
            return 0;
    }
}
"#,
            expected_rule: None,
        },
        Case {
            name: "24_switch_zero_case_bug",
            code: r#"
int f(int x, int d) {
    switch (d) {
        case 0:
            return x / d;
        default:
            return 0;
    }
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 13. Interprocedural return-interval propagation
        Case {
            name: "25_ret_interval_safe",
            code: r#"
static int get_stride(int flag) {
    return flag ? 4 : 8;
}
int f(int x, int flag) {
    int s = get_stride(flag);
    return x / s;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "26_ret_interval_maybezero_bug",
            code: r#"
static int get_maybe_zero(int flag) {
    return flag ? 4 : 0;
}
int f(int x, int flag) {
    int s = get_maybe_zero(flag);
    return x / s;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 14. Short-circuit || vs && combined Null + Div0 proof
        Case {
            name: "27_shortcircuit_or_safe",
            code: r#"
#include <stdlib.h>
int f(int x, int d) {
    int *p = (int *)malloc(sizeof(int));
    if (!p || d == 0) return -1;
    *p = x / d;
    int r = *p;
    free(p);
    return r;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "28_shortcircuit_and_bug",
            code: r#"
#include <stdlib.h>
int f(int x, int d) {
    int *p = (int *)malloc(sizeof(int));
    if (!p && d == 0) return -1;
    *p = x / d;
    int r = *p;
    free(p);
    return r;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 15. Signed non-negative + 1 vs >= -1 + 1
        Case {
            name: "29_ge0_plus1_safe",
            code: r#"
int f(int x, int n) {
    if (n >= 0) {
        int d = n + 1;
        return x / d;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "30_ge_neg1_plus1_bug",
            code: r#"
int f(int x, int n) {
    if (n >= -1) {
        int d = n + 1;
        return x / d;
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 16. Condition-embedded assignment in do-while loop (dict.c idiom)
        Case {
            name: "31_dowhile_assign_nonzero_safe",
            code: r#"
extern int next_len(void);
int f(int x) {
    int listlen = 0;
    do {
    } while ((listlen = next_len()) == 0);
    return x % listlen;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "32_dowhile_assign_zero_bug",
            code: r#"
extern int next_len(void);
int f(int x) {
    int listlen = 0;
    do {
    } while ((listlen = next_len()) == 1);
    return x % listlen;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 17. Trace Partitioning correlated flag implication (bitops.c idiom)
        Case {
            name: "33_trace_part_flag_div_safe",
            code: r#"
int f(int x, int bits, int cond) {
    int usehash = 0;
    if (cond && bits > 0) usehash = 1;
    if (usehash) {
        return x / bits;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "34_trace_part_flag_div_bug",
            code: r#"
int f(int x, int bits, int cond) {
    int usehash = 0;
    if (cond && bits > 0) usehash = 1;
    if (!usehash) {
        return x / bits;
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 18. Sound heap field invalidation on pointer-arg call (ngx_resolver.c idiom)
        Case {
            name: "35_call_invalidates_null_field_safe",
            code: r#"
#include <stdlib.h>
struct Conn { int *udp; };
extern int connect_udp(struct Conn *rec);
int f(struct Conn *rec) {
    if (!rec) return -1;
    if (rec->udp == NULL) {
        if (connect_udp(rec) != 0) return -1;
        return *(rec->udp);
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "36_direct_null_field_deref_bug",
            code: r#"
#include <stdlib.h>
struct Conn { int *udp; };
int f(struct Conn *rec) {
    if (!rec) return -1;
    if (rec->udp == NULL) {
        return *(rec->udp);
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 19. Mod/Ref selective field preservation across non-modifying callee
        Case {
            name: "37_modref_preserve_field_safe",
            code: r#"
struct Box { int d; int tag; };
void set_tag(struct Box *b) { b->tag = 7; }
int f(struct Box *b, int x) {
    if (!b || b->d == 0) return 0;
    set_tag(b);
    return x / b->d;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "38_modref_clobber_field_bug",
            code: r#"
struct Box { int d; int tag; };
void clear_d(struct Box *b) { b->d = 0; }
int f(struct Box *b, int x) {
    if (!b || b->d == 0) return 0;
    clear_d(b);
    return x / b->d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 20. 3-hop bottom-up relational summary propagation
        Case {
            name: "39_multihop_rel_summary_safe",
            code: r#"
#include <stdlib.h>
int leaf_alloc(int **out) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return -1;
    *p = 42;
    *out = p;
    return 0;
}
int mid_alloc(int **out) {
    int *tmp = NULL;
    if (leaf_alloc(&tmp) != 0) return -1;
    *out = tmp;
    return 0;
}
int f(void) {
    int *q = NULL;
    if (mid_alloc(&q) != 0) return -1;
    return *q;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "40_multihop_rel_summary_bug",
            code: r#"
#include <stdlib.h>
int leaf_alloc(int **out) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return -1;
    *p = 42;
    *out = p;
    return 0;
}
int mid_alloc(int **out) {
    int *tmp = NULL;
    if (leaf_alloc(&tmp) != 0) return -1;
    *out = tmp;
    return 0;
}
int f(void) {
    int *q = NULL;
    if (mid_alloc(&q) != 0) return *q;
    return 0;
}
"#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 21. Top-down static function parameter interval propagation
        Case {
            name: "41_topdown_static_param_safe",
            code: r#"
static int div_helper(int x, int d) {
    return x / d;
}
int caller(int x, int c) {
    if (c) return div_helper(x, 10);
    return div_helper(x, 20);
}
"#,
            expected_rule: None,
        },
        Case {
            name: "42_topdown_static_param_bug",
            code: r#"
static int div_helper(int x, int d) {
    return x / d;
}
int caller(int x, int c) {
    if (c) return div_helper(x, 0);
    return div_helper(x, 20);
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 22. Whole-program field positive-clamp invariant + calloc soundness guard
        Case {
            name: "43_field_clamp_invariant_safe",
            code: r#"
struct Cfg { int hz; };
void set_hz(struct Cfg *c, int v) {
    if (v < 1) v = 1;
    if (v > 500) v = 500;
    c->hz = v;
}
int period_ms(struct Cfg *c) {
    if (!c) return 0;
    int hz_ms = 1000 / c->hz;
    return 10000 / hz_ms;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "44_fresh_calloc_field_zero_bug",
            code: r#"
#include <stdlib.h>
struct Cfg { int hz; };
void set_hz(struct Cfg *c, int v) {
    if (v < 1) v = 1;
    c->hz = v;
}
int f(void) {
    struct Cfg *c = (struct Cfg *)calloc(1, sizeof(struct Cfg));
    if (!c) return 0;
    return 1000 / c->hz;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 23. Relational integer division: `a >= b && b > 0 => a / b >= 1`
        Case {
            name: "45_relational_div_ge_one_safe",
            code: r#"
struct RL { int step_us; };
int f(struct RL *r, int elapsed) {
    if (!r || r->step_us <= 0) return 0;
    if (elapsed < r->step_us) return 0;
    int steps = elapsed / r->step_us;
    return 100000 / steps;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "46_relational_div_lt_one_bug",
            code: r#"
struct RL { int step_us; };
int f(struct RL *r, int elapsed) {
    if (!r || r->step_us <= 0 || elapsed <= 0) return 0;
    if (elapsed >= r->step_us) return 0;
    int steps = elapsed / r->step_us;
    return 100000 / steps;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 24. Unnamed SSA temporary MAX(expr, 1) refinement
        Case {
            name: "47_max_temp_expr_one_safe",
            code: r#"
int f(int a, int b) {
    if (b <= 0) return 0;
    int step = ((a / b) > 1 ? (a / b) : 1);
    return 100 / step;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "48_max_temp_expr_zero_bug",
            code: r#"
int f(int a, int b) {
    if (b <= 0) return 0;
    int step = ((a / b) > 0 ? (a / b) : 0);
    return 100 / step;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 25. Transitive relational difference closure: `a > b && b >= c => a - c >= 1`
        Case {
            name: "49_transitive_diff_closure_safe",
            code: r#"
int f(int a, int b, int c) {
    if (a > b && b >= c) {
        int d = a - c;
        return 100 / d;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "50_transitive_diff_closure_bug",
            code: r#"
int f(int a, int b, int c) {
    if (a >= b && b >= c) {
        int d = a - c;
        return 100 / d;
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 26. 1-Pass Sound Narrowing on decrement loop
        Case {
            name: "51_decrement_loop_narrowing_safe",
            code: r#"
int f(int n) {
    int sum = 0;
    for (int i = n; i > 0; i--) {
        sum += 100 / i;
    }
    return sum;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "52_decrement_loop_zero_bug",
            code: r#"
int f(int n) {
    int sum = 0;
    for (int i = n; i >= 0; i--) {
        sum += 100 / i;
    }
    return sum;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 27. V2 Symbolic Heap: free + NULL reset before cleanup (safe) vs missing NULL reset (DF bug)
        Case {
            name: "53_v2_heap_free_null_reset_safe",
            code: r#"
#include <stdlib.h>
void f(int cond) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return;
    if (cond) {
        free(p);
        p = NULL;
    }
    free(p);
}
"#,
            expected_rule: None,
        },
        Case {
            name: "54_v2_heap_double_free_bug",
            code: r#"
#include <stdlib.h>
void f(int cond) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return;
    if (cond) {
        free(p);
    }
    free(p);
}
"#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
        },
        // 28. V2 Symbolic Heap: loop early-return after free (safe) vs loop without return (DF bug)
        Case {
            name: "55_v2_heap_loop_return_free_safe",
            code: r#"
#include <stdlib.h>
int f(int n, int mode) {
    int *buf = (int *)malloc(64);
    if (!buf) return -1;
    while (n-- > 0) {
        if (mode) {
            free(buf);
            return 0;
        }
    }
    free(buf);
    return 1;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "56_v2_heap_loop_double_free_bug",
            code: r#"
#include <stdlib.h>
int f(int n, int mode) {
    int *buf = (int *)malloc(64);
    if (!buf) return -1;
    while (n-- > 0) {
        if (mode) {
            free(buf);
        }
    }
    free(buf);
    return 1;
}
"#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
        },
        // 29. V2 Symbolic Heap: free then reassign before deref (safe) vs UAF without reassign (bug)
        Case {
            name: "57_v2_heap_free_reassign_deref_safe",
            code: r#"
#include <stdlib.h>
struct Node { int val; struct Node *next; };
int f(struct Node *p, struct Node *q) {
    if (!p || !q) return 0;
    free(p);
    p = q;
    return p->val;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "58_v2_heap_uaf_deref_bug",
            code: r#"
#include <stdlib.h>
struct Node { int val; struct Node *next; };
int f(struct Node *p) {
    if (!p) return 0;
    free(p);
    return p->val;
}
"#,
            expected_rule: Some("CWE-416-UAF"),
        },
        // 30. V2 Symbolic Heap: disjoint alias guard `if (p != q) free(q); free(p);` (safe) vs unguarded alias DF (bug)
        Case {
            name: "59_v2_heap_disjoint_alias_free_safe",
            code: r#"
#include <stdlib.h>
void f(int cond) {
    int *p = (int *)malloc(sizeof(int));
    int *q = cond ? p : (int *)malloc(sizeof(int));
    if (!p || !q) return;
    if (p != q) {
        free(q);
    }
    free(p);
}
"#,
            expected_rule: None,
        },
        Case {
            name: "60_v2_heap_alias_double_free_bug",
            code: r#"
#include <stdlib.h>
void f(void) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return;
    int *q = p;
    free(q);
    free(p);
}
"#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
        },
    ];

    let mut tp = 0usize;
    let mut tn = 0usize;
    let mut fp = 0usize;
    let mut fn_cnt = 0usize;
    let mut failures = Vec::new();

    for c in &cases {
        let rules = eval_case(c);
        match c.expected_rule {
            Some(exp) => {
                if rules.iter().any(|r| r == exp) {
                    tp += 1;
                } else {
                    fn_cnt += 1;
                    failures.push(format!("FN `{}`: expected `{}`, got {:?}", c.name, exp, rules));
                }
            }
            None => {
                if rules.is_empty() {
                    tn += 1;
                } else {
                    fp += 1;
                    failures.push(format!("FP `{}`: expected clean, got {:?}", c.name, rules));
                }
            }
        }
    }

    assert!(
        failures.is_empty(),
        "V2 SSA AI Suite failed (TP={}, TN={}, FP={}, FN={}):\n{}",
        tp,
        tn,
        fp,
        fn_cnt,
        failures.join("\n")
    );
    assert_eq!(tp, 30);
    assert_eq!(tn, 30);
}

fn eval_full_pipeline_case(c: &Case) -> Vec<String> {
    use cpg_analysis::{
        link_whole_program, run_audit_with_ifds, run_concurrency_analysis, run_ifds_taint,
        AnalysisConfig, Svfg,
    };
    use cpg_builder::merge_and_write_slab_with_extras;
    use cpg_core::MmapGraph;

    let dir = std::env::temp_dir().join(format!("cpg_v2full_{}_{}", std::process::id(), c.name));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let file = dir.join("test.c");
    std::fs::write(&file, c.code).expect("write");

    let cmd = CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec!["clang".into(), file.to_string_lossy().into_owned()],
    };
    let clang_bin = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tools/cpg-clang-extract/cpg-clang-extract");
    let shard = ClangNativeExtractor::new(&clang_bin)
        .extract(&cmd, 0)
        .expect("clang extract must succeed");
    assert!(
        !shard.ssa_blocks.is_empty(),
        "case `{}` produced no V2 SSA blocks",
        c.name
    );

    let shards = vec![shard];
    let lib_db = LibraryModelDb::builtin();
    let cfg = AnalysisConfig::default();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let svfg = Svfg::build(&shards, &andersen, &lib_db);
    let ifds_taint = run_ifds_taint(&shards, &svfg, &cfg, &lib_db);
    let linked = link_whole_program(&shards, &cfg, &andersen);
    let tu_names = vec!["test.c".to_string()];

    let path_rep =
        run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names);
    let slab = dir.join("test.cpgslab");
    merge_and_write_slab_with_extras(&shards, &linked.extra_nodes, &linked.extra_edges, &slab)
        .expect("slab write");
    let graph = MmapGraph::open(&slab).expect("slab open");
    let conc_rep = run_concurrency_analysis(&shards, &graph, &summaries, &tu_names);
    let audit_rep =
        run_audit_with_ifds(&graph, &cfg, &linked.summary, Some(&ifds_taint), &tu_names);

    let mut rules: Vec<String> = Vec::new();
    for f in path_rep.findings {
        rules.push(f.rule_id);
    }
    for f in conc_rep.findings {
        rules.push(f.rule_id);
    }
    for f in audit_rep.findings {
        if f.rule_id == "CPP-TAINT-FLOW" {
            rules.push(f.rule_id);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    rules
}

#[test]
fn v2_cfa_taint_mhp_paired_suite_100_percent_f1() {
    let cases = vec![
        // 31. 1-CFA Context-Sensitive Specialization: same callee called with (0, 0) elsewhere vs (10, 5) at div site
        Case {
            name: "61_v2_1cfa_context_safe",
            code: r#"
static int add_vals(int a, int b) {
    return a + b;
}
int caller_zero(void) {
    return add_vals(0, 0);
}
int caller_safe(int x) {
    int d = add_vals(10, 5);
    return x / d;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "62_v2_1cfa_context_zero_bug",
            code: r#"
static int add_vals(int a, int b) {
    return a + b;
}
int caller_safe(void) {
    return add_vals(10, 5);
}
int caller_bug(int x) {
    int d = add_vals(0, 0);
    return x / d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 32. V2 Taint Bounds Verification: upper-bounded memcpy (safe) vs unbounded memcpy (taint bug)
        Case {
            name: "63_v2_taint_bounded_memcpy_safe",
            code: r#"
#include <string.h>
#include <stdlib.h>
void handle(const char *src) {
    char buf[64];
    int n = atoi(getenv("LEN"));
    if (n < 0 || n > 64) return;
    memcpy(buf, src, (size_t)n);
}
"#,
            expected_rule: None,
        },
        Case {
            name: "64_v2_taint_unbounded_memcpy_bug",
            code: r#"
#include <string.h>
#include <stdlib.h>
void handle(const char *src) {
    char buf[64];
    int n = atoi(getenv("LEN"));
    memcpy(buf, src, (size_t)n);
}
"#,
            expected_rule: Some("CPP-TAINT-FLOW"),
        },
        // 33. V2 Taint Constant sizeof copy (safe) vs unbounded malloc (taint bug)
        Case {
            name: "65_v2_taint_const_sizeof_safe",
            code: r#"
#include <string.h>
#include <stdlib.h>
#include <stdint.h>
uint64_t read_u64(void) {
    char *p = getenv("DATA");
    uint64_t v = 0;
    if (p) {
        memcpy(&v, p, sizeof(uint64_t));
    }
    return v;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "66_v2_taint_unbounded_malloc_bug",
            code: r#"
#include <stdlib.h>
void *alloc_req(void) {
    int n = atoi(getenv("ALLOC_SZ"));
    return malloc((size_t)n);
}
"#,
            expected_rule: Some("CPP-TAINT-FLOW"),
        },
        // 34. V2 Happens-Before MHP DataRace: pre-spawn init + concurrent read-only (safe) vs concurrent write+read (race bug)
        Case {
            name: "67_v2_mhp_prespawn_init_readonly_safe",
            code: r#"
#include <pthread.h>
static int g_cfg = 0;
static void *worker1(void *arg) {
    (void)arg;
    return (void *)(long)g_cfg;
}
static void *worker2(void *arg) {
    (void)arg;
    return (void *)(long)(g_cfg + 1);
}
int main(void) {
    pthread_t t1, t2;
    g_cfg = 42;
    pthread_create(&t1, 0, worker1, 0);
    pthread_create(&t2, 0, worker2, 0);
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "68_v2_mhp_concurrent_write_race_bug",
            code: r#"
#include <pthread.h>
static int g_cnt = 0;
static void *worker1(void *arg) {
    (void)arg;
    g_cnt = g_cnt + 1;
    return 0;
}
static void *worker2(void *arg) {
    (void)arg;
    return (void *)(long)g_cnt;
}
int main(void) {
    pthread_t t1, t2;
    pthread_create(&t1, 0, worker1, 0);
    pthread_create(&t2, 0, worker2, 0);
    return 0;
}
"#,
            expected_rule: Some("CWE-362-DATA-RACE"),
        },
        // 35. 1-CFA Interprocedural Wrapper Taint Bounds: caller bounds `n <= 64` before wrapper (safe) vs unbounded (bug)
        Case {
            name: "69_v2_wrapper_bounded_taint_safe",
            code: r#"
#include <string.h>
#include <stdlib.h>
static void copy_wrap(char *dst, const char *src, size_t len) {
    memcpy(dst, src, len);
}
void handle(const char *src) {
    char buf[64];
    int n = atoi(getenv("LEN"));
    if (n < 0 || n > 64) return;
    copy_wrap(buf, src, (size_t)n);
}
"#,
            expected_rule: None,
        },
        Case {
            name: "70_v2_wrapper_unbounded_taint_bug",
            code: r#"
#include <string.h>
#include <stdlib.h>
static void copy_wrap(char *dst, const char *src, size_t len) {
    memcpy(dst, src, len);
}
void handle(const char *src) {
    char buf[64];
    int n = atoi(getenv("LEN"));
    copy_wrap(buf, src, (size_t)n);
}
"#,
            expected_rule: Some("CPP-TAINT-FLOW"),
        },
        // 36. V2 Buffer-Allocation-Size Matching: `p = malloc(n); if (p) memset(p, 0, n);` (memset safe) vs fixed buf (bug)
        Case {
            name: "71_v2_alloc_matched_memset_safe",
            code: r#"
#include <string.h>
#include <stdlib.h>
void *alloc_zero(size_t n) {
    void *p = malloc(n);
    if (p) {
        memset(p, 0, n);
    }
    return p;
}
void *entry(void) {
    int n = atoi(getenv("N"));
    if (n < 0 || n > 1024) return 0;
    void *r = alloc_zero((size_t)n);
    return r;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "72_v2_fixed_buf_unbounded_memset_bug",
            code: r#"
#include <string.h>
#include <stdlib.h>
void zero_fixed(void) {
    char buf[64];
    int n = atoi(getenv("N"));
    memset(buf, 0, (size_t)n);
}
"#,
            expected_rule: Some("CPP-TAINT-FLOW"),
        },
        // 37. Bottom-up V2 noreturn inference: custom panic calling abort() refines d != 0 (safe) vs returning warn (Div0 bug)
        Case {
            name: "73_v2_custom_noreturn_assert_safe",
            code: r#"
#include <stdlib.h>
static void my_fatal(void) {
    abort();
}
int f(int x, int d) {
    if (d == 0) my_fatal();
    return x / d;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "74_v2_returning_log_div0_bug",
            code: r#"
static void my_warn(int *c) {
    *c += 1;
}
int f(int x, int d, int *c) {
    if (!c) return 0;
    if (d == 0) my_warn(c);
    return x / d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 38. Interprocedural Heap Ownership Summary (`frees_arg`): custom free wrapper + NULL reset (safe) vs double free (bug)
        Case {
            name: "75_v2_custom_free_null_reset_safe",
            code: r#"
#include <stdlib.h>
static void release_buf(int *q) {
    free(q);
}
void f(int cond) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return;
    if (cond) {
        release_buf(p);
        p = NULL;
    }
    release_buf(p);
}
"#,
            expected_rule: None,
        },
        Case {
            name: "76_v2_custom_free_double_free_bug",
            code: r#"
#include <stdlib.h>
static void release_buf(int *q) {
    free(q);
}
void f(void) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return;
    release_buf(p);
    release_buf(p);
}
"#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
        },
        // 39. Octagon Sum Lower-Bound Domain: `!(a == 0 && b == 0)` with unsigned/non-neg => `a + b >= 1` (safe) vs unguarded (bug)
        Case {
            name: "77_v2_octagon_sum_disj_safe",
            code: r#"
unsigned f(unsigned x, unsigned a, unsigned b) {
    if (a + b == 0) return 0;
    unsigned s = a + b;
    return x / s;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "78_v2_octagon_sum_zero_bug",
            code: r#"
unsigned f(unsigned x, unsigned a, unsigned b) {
    unsigned s = a + b;
    return x / s;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 40. Cousot & Cousot Delayed Widening: fixed 5-step decrement loop keeps `x == 50 > 0` (safe) vs 6-step decay hitting 0 (bug)
        Case {
            name: "79_v2_delayed_widen_contraction_safe",
            code: r#"
int f(int k) {
    int x = 100;
    for (int n = 0; n < k; n++) {
        x = (x + 10) / 2;
    }
    return 1000 / x;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "80_v2_delayed_widen_decay_zero_bug",
            code: r#"
int f(void) {
    int x = 5;
    for (int n = 0; n < 6; n++) {
        x -= 1;
    }
    return 100 / x;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 41. Z3 Delayed QF_NIA SMT Refutation: nonlinear `a*a + 1 != 0` (unsat -> safe) vs `a*a - 1 == 0` (sat at a=1 -> bug)
        Case {
            name: "81_v2_z3_nonlinear_square_plus_one_safe",
            code: r#"
int f(int x, int a) {
    int d = a * a + 1;
    return x / d;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "82_v2_z3_nonlinear_square_minus_one_bug",
            code: r#"
int f(int x, int a) {
    int d = a * a - 1;
    return x / d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 42. Correlated Guard-Pointer Join Synthesis: `flag == 0` joined with `flag != 0 && p != NULL` => `if (flag) *p` is safe
        Case {
            name: "83_v2_correlated_guard_ptr_join_safe",
            code: r#"
#include <stdlib.h>
int f(int cond) {
    int *p = NULL;
    int ok = 0;
    if (cond) {
        p = (int *)malloc(sizeof(int));
        if (p) {
            *p = 42;
            ok = 1;
        }
    }
    if (ok) {
        int v = *p;
        free(p);
        return v;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "84_v2_uncorrelated_guard_ptr_null_bug",
            code: r#"
#include <stdlib.h>
int f(int cond) {
    int *p = NULL;
    int ok = 0;
    if (cond) {
        ok = 1;
    }
    if (ok) {
        return *p;
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 43. V2 SSA AI Constant-Capacity Stack Array OOB: `0 <= i < 10` (safe) vs off-by-one `0 <= i <= 10` (OOB bug)
        Case {
            name: "85_v2_stack_array_oob_guarded_safe",
            code: r#"
int f(int i) {
    int a[10] = {0};
    if (i >= 0 && i < 10) {
        return a[i];
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "86_v2_stack_array_oob_off_by_one_bug",
            code: r#"
int f(int i) {
    int a[10] = {0};
    if (i >= 0 && i <= 10) {
        return a[i];
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-119-OOB"),
        },
        // 44. V2 SSA AI Array Write OOB: `for (i = 0; i < 8; i++) a[i] = i` (safe) vs `a[8] = 1` (MustBug OOB)
        Case {
            name: "87_v2_stack_array_write_loop_safe",
            code: r#"
void f(void) {
    int a[8];
    for (int i = 0; i < 8; i++) {
        a[i] = i;
    }
}
"#,
            expected_rule: None,
        },
        Case {
            name: "88_v2_stack_array_write_const_oob_bug",
            code: r#"
void f(void) {
    int a[8];
    a[8] = 42;
}
"#,
            expected_rule: Some("CWE-119-OOB"),
        },
        // 45. Loop-Header-Only Widening: acyclic `if (t > 26) t = 26;` clamp inside loop preserves `36 - t >= 10` (safe) vs `36 - t` with `t <= 36` (bug)
        Case {
            name: "89_v2_loop_clamp_preserves_sub_safe",
            code: r#"
unsigned f(unsigned q, unsigned bias) {
    unsigned k, t, x, y;
    for (k = 36; ; k += 36) {
        t = 1;
        if (k > bias) t = k - bias;
        if (t > 26) t = 26;
        if (q < t) break;
        x = q - t;
        y = 36 - t;
        q = x / y;
    }
    return q;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "90_v2_loop_clamp_zero_sub_bug",
            code: r#"
unsigned f(unsigned q, unsigned bias) {
    unsigned k, t, x, y;
    for (k = 36; ; k += 36) {
        t = 1;
        if (k > bias) t = k - bias;
        if (t > 36) t = 36;
        if (q < t) break;
        x = q - t;
        y = 36 - t;
        q = x / y;
    }
    return q;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 46. Boolean-Cached Null Guard: `int ok = (p != NULL); if (ok) *p` (safe) vs `int ok = (p == NULL); if (ok) *p` (bug)
        Case {
            name: "91_v2_bool_cached_nonnull_guard_safe",
            code: r#"
#include <stdlib.h>
int f(int *p) {
    int ok = (p != NULL);
    if (ok) {
        return *p;
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "92_v2_bool_cached_null_guard_bug",
            code: r#"
#include <stdlib.h>
int f(int *p) {
    int ok = (p == NULL);
    if (ok) {
        return *p;
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
    ];

    let mut tp = 0usize;
    let mut tn = 0usize;
    let mut fp = 0usize;
    let mut fn_cnt = 0usize;
    let mut failures = Vec::new();

    for c in &cases {
        let rules = eval_full_pipeline_case(c);
        match c.expected_rule {
            Some(exp) => {
                if rules.iter().any(|r| r == exp) {
                    tp += 1;
                } else {
                    fn_cnt += 1;
                    failures.push(format!("FN `{}`: expected `{}`, got {:?}", c.name, exp, rules));
                }
            }
            None => {
                if rules.is_empty() {
                    tn += 1;
                } else {
                    fp += 1;
                    failures.push(format!("FP `{}`: expected clean, got {:?}", c.name, rules));
                }
            }
        }
    }

    assert!(
        failures.is_empty(),
        "V2 1-CFA/Taint/MHP Suite failed (TP={}, TN={}, FP={}, FN={}):\n{}",
        tp,
        tn,
        fp,
        fn_cnt,
        failures.join("\n")
    );
    assert_eq!(tp, 16);
    assert_eq!(tn, 16);
}

#[test]
fn v2_mhp_multi_binary_isolation_paired_100_percent_f1() {
    use cpg_analysis::{link_whole_program, run_concurrency_analysis, AnalysisConfig};
    use cpg_builder::merge_and_write_slab_with_extras;
    use cpg_core::MmapGraph;

    let run_pair = |tag: &str, files: &[(&str, &str)]| -> Vec<String> {
        let dir = std::env::temp_dir().join(format!("cpg_v2mb_{}_{}", std::process::id(), tag));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let clang_bin = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tools/cpg-clang-extract/cpg-clang-extract");
        let extractor = ClangNativeExtractor::new(&clang_bin);
        let mut shards = Vec::new();
        let mut tu_names = Vec::new();
        for (i, (fname, code)) in files.iter().enumerate() {
            let fpath = dir.join(fname);
            std::fs::write(&fpath, code).expect("write");
            let cmd = CompileCommand {
                directory: dir.clone(),
                file: fpath.clone(),
                arguments: vec!["clang".into(), fpath.to_string_lossy().into_owned()],
            };
            shards.push(extractor.extract(&cmd, i).expect("extract"));
            tu_names.push((*fname).to_string());
        }
        let lib_db = LibraryModelDb::builtin();
        let cfg = AnalysisConfig::default();
        let summaries = compute_function_summaries_with_db(&shards, &lib_db);
        let andersen = solve_andersen_points_to(&shards);
        let linked = link_whole_program(&shards, &cfg, &andersen);
        let slab = dir.join("mb.cpgslab");
        merge_and_write_slab_with_extras(&shards, &linked.extra_nodes, &linked.extra_edges, &slab)
            .expect("slab");
        let graph = MmapGraph::open(&slab).expect("open");
        let conc = run_concurrency_analysis(&shards, &graph, &summaries, &tu_names);
        let _ = std::fs::remove_dir_all(&dir);
        conc.findings.into_iter().map(|f| f.rule_id).collect()
    };

    // TN: Two separate executables (`server.c::main` vs `bench.c::main`) in the same directory NEVER MHP
    let tn_rules = run_pair(
        "disjoint_bins_safe",
        &[
            (
                "server.c",
                r#"
#include <pthread.h>
int g_shared = 0;
static void *srv_worker(void *arg) { (void)arg; g_shared = 1; return 0; }
int main(void) { pthread_t t; pthread_create(&t, 0, srv_worker, 0); return 0; }
"#,
            ),
            (
                "bench.c",
                r#"
#include <pthread.h>
extern int g_shared;
static void *bench_worker(void *arg) { (void)arg; return (void *)(long)g_shared; }
int main(void) { pthread_t t; pthread_create(&t, 0, bench_worker, 0); return 0; }
"#,
            ),
        ],
    );
    assert!(
        tn_rules.is_empty(),
        "Expected 0 races across disjoint main() binaries, got {:?}",
        tn_rules
    );

    // TP: Same executable (`server.c::main` calls `start_bg()` in `bg.c`) DOES MHP -> DataRace
    let tp_rules = run_pair(
        "same_bin_race_bug",
        &[
            (
                "server.c",
                r#"
#include <pthread.h>
int g_shared = 0;
extern void start_bg(void);
static void *srv_worker(void *arg) { (void)arg; g_shared = 1; return 0; }
int main(void) { pthread_t t; pthread_create(&t, 0, srv_worker, 0); start_bg(); return 0; }
"#,
            ),
            (
                "bg.c",
                r#"
#include <pthread.h>
extern int g_shared;
static void *bg_worker(void *arg) { (void)arg; return (void *)(long)g_shared; }
void start_bg(void) { pthread_t t; pthread_create(&t, 0, bg_worker, 0); }
"#,
            ),
        ],
    );
    assert!(
        tp_rules.iter().any(|r| r == "CWE-362-DATA-RACE"),
        "Expected CWE-362-DATA-RACE within same executable, got {:?}",
        tp_rules
    );
}

fn eval_full_pipeline_ext(name: &str, code: &str, is_cpp: bool) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("cpg_v2ext_{}_{}", std::process::id(), name));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let fname = if is_cpp { "test.cpp" } else { "test.c" };
    let file = dir.join(fname);
    std::fs::write(&file, code).expect("write");

    let args = if is_cpp {
        vec![
            "clang++".into(),
            "-std=c++17".into(),
            file.to_string_lossy().into_owned(),
        ]
    } else {
        vec!["clang".into(), file.to_string_lossy().into_owned()]
    };
    let cmd = CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: args,
    };
    let clang_bin = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tools/cpg-clang-extract/cpg-clang-extract");
    let shard = ClangNativeExtractor::new(&clang_bin)
        .extract(&cmd, 0)
        .expect("clang extract must succeed");
    assert!(
        !shard.ssa_blocks.is_empty(),
        "case `{}` produced no V2 SSA blocks",
        name
    );

    let shards = vec![shard];
    let lib_db = LibraryModelDb::builtin();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let tu_names = vec![fname.to_string()];
    let rules: Vec<String> =
        run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect();
    let _ = std::fs::remove_dir_all(&dir);
    rules
}

#[test]
fn v2_heap_oob_and_cpp_stl_paired_suite_100_percent_f1() {
    struct ExtCase {
        name: &'static str,
        is_cpp: bool,
        code: &'static str,
        expected_rule: Option<&'static str>,
    }

    let cases = vec![
        // Pair 1: Symbolic heap malloc(n * sizeof(int)) loop safe vs p[n] OOB bug
        ExtCase {
            name: "93_sym_heap_malloc_loop_safe",
            is_cpp: false,
            code: r#"
#include <stdlib.h>
int f(int n) {
    if (n <= 0) return 0;
    int *p = (int *)malloc(n * sizeof(int));
    if (!p) return 0;
    int sum = 0;
    for (int i = 0; i < n; i++) {
        p[i] = i;
        sum += p[i];
    }
    free(p);
    return sum;
}
"#,
            expected_rule: None,
        },
        ExtCase {
            name: "94_sym_heap_malloc_oob_bug",
            is_cpp: false,
            code: r#"
#include <stdlib.h>
int f(int n) {
    if (n <= 0) return 0;
    int *p = (int *)malloc(n * sizeof(int));
    if (!p) return 0;
    p[n] = 42;
    free(p);
    return 0;
}
"#,
            expected_rule: Some("CWE-119-OOB"),
        },
        // Pair 2: Constant heap calloc(8, sizeof(int)) p[7] safe vs p[8] OOB bug
        ExtCase {
            name: "95_const_heap_calloc_safe",
            is_cpp: false,
            code: r#"
#include <stdlib.h>
int f(void) {
    int *p = (int *)calloc(8, sizeof(int));
    if (!p) return 0;
    p[7] = 1;
    int v = p[7];
    free(p);
    return v;
}
"#,
            expected_rule: None,
        },
        ExtCase {
            name: "96_const_heap_calloc_oob_bug",
            is_cpp: false,
            code: r#"
#include <stdlib.h>
int f(void) {
    int *p = (int *)calloc(8, sizeof(int));
    if (!p) return 0;
    p[8] = 1;
    free(p);
    return 0;
}
"#,
            expected_rule: Some("CWE-119-OOB"),
        },
        // Pair 3: Constant heap malloc(16) char* p[15] safe vs p[16] OOB bug
        ExtCase {
            name: "97_const_heap_malloc_char_safe",
            is_cpp: false,
            code: r#"
#include <stdlib.h>
char f(void) {
    char *p = (char *)malloc(16);
    if (!p) return 0;
    p[15] = 'a';
    char c = p[15];
    free(p);
    return c;
}
"#,
            expected_rule: None,
        },
        ExtCase {
            name: "98_const_heap_malloc_char_oob_bug",
            is_cpp: false,
            code: r#"
#include <stdlib.h>
char f(void) {
    char *p = (char *)malloc(16);
    if (!p) return 0;
    p[16] = 'a';
    free(p);
    return 0;
}
"#,
            expected_rule: Some("CWE-119-OOB"),
        },
        // Pair 4: C++ std::vector !v.empty() => x / v.size() safe vs v.empty() => x / v.size() bug
        ExtCase {
            name: "99_cpp_vector_empty_guard_safe",
            is_cpp: true,
            code: r#"
#include <vector>
int f(const std::vector<int>& v, int total) {
    if (!v.empty()) {
        return total / (int)v.size();
    }
    return 0;
}
"#,
            expected_rule: None,
        },
        ExtCase {
            name: "100_cpp_vector_empty_div0_bug",
            is_cpp: true,
            code: r#"
#include <vector>
int f(const std::vector<int>& v, int total) {
    if (v.empty()) {
        return total / (int)v.size();
    }
    return 0;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // Pair 5: C++ std::vector push_back() => size >= 1 safe vs clear() => size == 0 bug
        ExtCase {
            name: "101_cpp_vector_push_back_safe",
            is_cpp: true,
            code: r#"
#include <vector>
int f(std::vector<int>& v, int total) {
    v.push_back(1);
    return total / (int)v.size();
}
"#,
            expected_rule: None,
        },
        ExtCase {
            name: "102_cpp_vector_clear_div0_bug",
            is_cpp: true,
            code: r#"
#include <vector>
int f(std::vector<int>& v, int total) {
    v.clear();
    return total / (int)v.size();
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // Pair 6: C++ std::unique_ptr make_unique + *u.get() safe vs u.reset() + *u.get() NULL deref bug
        ExtCase {
            name: "103_cpp_unique_ptr_make_unique_safe",
            is_cpp: true,
            code: r#"
#include <memory>
int f() {
    auto u = std::make_unique<int>(42);
    return *u.get();
}
"#,
            expected_rule: None,
        },
        ExtCase {
            name: "104_cpp_unique_ptr_reset_null_bug",
            is_cpp: true,
            code: r#"
#include <memory>
int f() {
    auto u = std::make_unique<int>(42);
    u.reset();
    return *u.get();
}
"#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
    ];

    let mut tp = 0usize;
    let mut tn = 0usize;
    let mut fp = 0usize;
    let mut fn_cnt = 0usize;
    let mut failures = Vec::new();

    for c in &cases {
        let rules = eval_full_pipeline_ext(c.name, c.code, c.is_cpp);
        match c.expected_rule {
            Some(exp) => {
                if rules.iter().any(|r| r == exp) {
                    tp += 1;
                } else {
                    fn_cnt += 1;
                    failures.push(format!("FN `{}`: expected `{}`, got {:?}", c.name, exp, rules));
                }
            }
            None => {
                if rules.is_empty() {
                    tn += 1;
                } else {
                    fp += 1;
                    failures.push(format!("FP `{}`: expected clean, got {:?}", c.name, rules));
                }
            }
        }
    }

    assert!(
        failures.is_empty(),
        "V2 Heap OOB & C++ STL Suite failed (TP={}, TN={}, FP={}, FN={}):\n{}",
        tp,
        tn,
        fp,
        fn_cnt,
        failures.join("\n")
    );
    assert_eq!(tp, 6);
    assert_eq!(tn, 6);
}
