//! 12-Case Paired Deep Semantic Verification Suite (`deep_verify_suite.rs`).
//! Validates v13 pillars:
//! 1. Compile-time `constexpr` / `static const` integral constant evaluation (OOB + DivZero precision)
//! 2. Uninitialized local variable read (`CWE-457-UNINIT-VAR`) with Disjunctive Z3 Path-Splitting
//! 3. Signed-to-unsigned negative size conversion (`CWE-195-SIGN-CONV`) with Z3 QF_LIA
//! 4. Format string vulnerability (`CWE-134-FORMAT-STRING`)
//! 5. Multi-hop Guarded Bi-Abduction correlated return-code propagation across wrappers
//! 6. Correlated-branch Double-Free (`CWE-415-DOUBLE-FREE`) Z3 pruning

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_fuzzy::FuzzyExtractor;
use std::sync::atomic::{AtomicU64, Ordering};

static DV_COUNTER: AtomicU64 = AtomicU64::new(1);

struct DeepCase {
    name: &'static str,
    expect_rule: Option<&'static str>,
    code: &'static str,
}

fn run_case(name: &str, code: &str) -> Vec<String> {
    let id = DV_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cpc_dv_{}_{}", name, id));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join(format!("{}.cpp", name));
    std::fs::write(&file, code).expect("write source");

    let cmds = vec![CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec!["clang++".into(), "-std=c++17".into(), format!("-I{}", dir.display())],
    }];
    let shard = FuzzyExtractor::new(&dir, &cmds)
        .extract(&cmds[0], 0)
        .expect("fuzzy extract");
    let shards = vec![shard];
    let lib_db = LibraryModelDb::builtin();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let tu_files = vec![format!("{}.cpp", name)];
    let rep = run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_files);
    let _ = std::fs::remove_dir_all(&dir);
    rep.findings.into_iter().map(|f| f.rule_id).collect()
}

#[test]
fn deep_verify_12_case_paired_suite() {
    let cases = vec![
        // 1. Compile-time constexpr integral constant evaluator (OOB Bad vs DivZero Safe)
        DeepCase {
            name: "dv1_constexpr_oob_bad",
            expect_rule: Some("CWE-119-OOB"),
            code: r#"
constexpr int kBufLen = 8;
char bad_constexpr_oob() {
    char buf[kBufLen];
    return *(buf + 12);
}
"#,
        },
        DeepCase {
            name: "dv1_constexpr_div_safe",
            expect_rule: None,
            code: r#"
static const int kShardBits = 4;
static const int kNumShards = 1 << kShardBits;
int safe_constexpr_div(int x) {
    return x % kNumShards;
}
"#,
        },
        // 2. Uninitialized local variable read with Disjunctive Z3 Path-Splitting
        DeepCase {
            name: "dv2_uninit_bad",
            expect_rule: Some("CWE-457-UNINIT-VAR"),
            code: r#"
int bad_uninit(int flag) {
    int val;
    if (flag) {
        val = 42;
    }
    return val;
}
"#,
        },
        DeepCase {
            name: "dv2_uninit_corr_safe",
            expect_rule: None,
            code: r#"
int safe_uninit(int flag) {
    int val;
    if (flag) {
        val = 42;
    }
    if (flag) {
        return val;
    }
    return 0;
}
"#,
        },
        // 3. Signed-to-Unsigned Negative Size Conversion (CWE-195-SIGN-CONV)
        DeepCase {
            name: "dv3_sign_conv_bad",
            expect_rule: Some("CWE-195-SIGN-CONV"),
            code: r#"
#include <string.h>
void bad_copy(char* dst, const char* src, int len) {
    if (len < 64) {
        memcpy(dst, src, len);
    }
}
"#,
        },
        DeepCase {
            name: "dv3_sign_conv_safe",
            expect_rule: None,
            code: r#"
#include <string.h>
void safe_copy(char* dst, const char* src, int len) {
    if (len >= 0 && len < 64) {
        memcpy(dst, src, len);
    }
}
"#,
        },
        // 4. Format String Vulnerability (CWE-134-FORMAT-STRING)
        DeepCase {
            name: "dv4_fmt_str_bad",
            expect_rule: Some("CWE-134-FORMAT-STRING"),
            code: r#"
#include <stdio.h>
void bad_log(char* user_msg) {
    printf(user_msg);
}
"#,
        },
        DeepCase {
            name: "dv4_fmt_str_safe",
            expect_rule: None,
            code: r#"
#include <stdio.h>
void safe_log(char* user_msg) {
    printf("%s", user_msg);
}
"#,
        },
        // 5. Multi-hop Guarded Bi-Abduction Wrapper Propagation
        DeepCase {
            name: "dv5_multihop_biabduction_bad",
            expect_rule: Some("CWE-476-NULL-DEREF"),
            code: r#"
#include <stdlib.h>
struct Obj { int v; };
int init_core(Obj** out) {
    *out = (Obj*)malloc(sizeof(Obj));
    if (!*out) return -1;
    return 0;
}
int init_wrap(Obj** out) {
    return init_core(out);
}
int caller_bad() {
    Obj* p = nullptr;
    init_wrap(&p);
    return p->v;
}
"#,
        },
        DeepCase {
            name: "dv5_multihop_biabduction_safe",
            expect_rule: None,
            code: r#"
#include <stdlib.h>
struct Obj { int v; };
int init_core(Obj** out) {
    *out = (Obj*)malloc(sizeof(Obj));
    if (!*out) return -1;
    return 0;
}
int init_wrap(Obj** out) {
    return init_core(out);
}
int caller_safe() {
    Obj* p = nullptr;
    int rc = init_wrap(&p);
    if (rc == 0) {
        return p->v;
    }
    return 0;
}
"#,
        },
        // 6. Correlated-Branch Double-Free Z3 Pruning
        DeepCase {
            name: "dv6_corr_df_bad",
            expect_rule: Some("CWE-415-DOUBLE-FREE"),
            code: r#"
void bad_df(int flag) {
    int* p = new int(1);
    if (flag) {
        delete p;
    }
    if (flag) {
        delete p;
    }
}
"#,
        },
        DeepCase {
            name: "dv6_corr_df_safe",
            expect_rule: None,
            code: r#"
void safe_df(int flag) {
    int* p = new int(1);
    if (flag) {
        delete p;
    }
    if (!flag) {
        delete p;
    }
}
"#,
        },
    ];

    let mut tp = 0usize;
    let mut fp = 0usize;
    let mut tn = 0usize;
    let mut fn_cnt = 0usize;
    let mut failures = Vec::new();

    for c in &cases {
        let got = run_case(c.name, c.code);
        match c.expect_rule {
            Some(exp) => {
                if got.iter().any(|r| r == exp) {
                    tp += 1;
                } else {
                    fn_cnt += 1;
                    failures.push(format!("FN [{}]: expected {}, got {:?}", c.name, exp, got));
                }
            }
            None => {
                if got.is_empty() {
                    tn += 1;
                } else {
                    fp += 1;
                    failures.push(format!("FP [{}]: expected clean, got {:?}", c.name, got));
                }
            }
        }
    }

    let prec = if tp + fp == 0 { 1.0 } else { tp as f64 / (tp + fp) as f64 };
    let rec = if tp + fn_cnt == 0 { 1.0 } else { tp as f64 / (tp + fn_cnt) as f64 };
    let f1 = if prec + rec == 0.0 { 0.0 } else { 2.0 * prec * rec / (prec + rec) };
    println!(
        "[deep_verify_suite] TP={} FP={} TN={} FN={} | Precision={:.1}% Recall={:.1}% F1={:.1}%",
        tp, fp, tn, fn_cnt, prec * 100.0, rec * 100.0, f1 * 100.0
    );
    assert!(
        failures.is_empty(),
        "deep_verify_suite failures:\n{}",
        failures.join("\n")
    );
}
