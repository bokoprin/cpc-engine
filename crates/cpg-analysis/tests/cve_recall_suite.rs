//! 20-Case Paired Real-World CVE/CWE Recall & Precision Benchmark Suite.
//! Tests 10 vulnerable C patterns (TP) paired with 10 fixed/safe counterparts (TN)
//! across Phases 1–4 upgrades:
//! - Path-sensitive correlated-branch Z3 feasibility pruning (UAF & Double-Free)
//! - Flow-sensitive copy-alias & Andersen-unified pointer tracking (UAF & Double-Free)
//! - Interprocedural Bi-abduction Pre/Post summaries (`frees_param`, `nullable_returns`, `div_params`, `out_param_inits`)
//! - NULL function pointer call (`libuv/stream.c:1096` pattern) & default-callback guard
//! - Fixed-buffer OOB (`memcpy` vs `sizeof(buf)`)

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, AnalysisConfig, PathCheckReport,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_fuzzy::FuzzyExtractor;
use std::sync::atomic::{AtomicU64, Ordering};

static SUITE_COUNTER: AtomicU64 = AtomicU64::new(1);

fn analyze_c_source(name: &str, code: &str) -> PathCheckReport {
    let id = SUITE_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cpc_cve_suite_{}_{}", name, id));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join(format!("{}.c", name));
    std::fs::write(&file, code).expect("write c source");

    let cmds = vec![CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec!["clang".into(), format!("-I{}", dir.display())],
    }];
    let fuzzy = FuzzyExtractor::new(&dir, &cmds);
    let shard = fuzzy.extract(&cmds[0], 0).expect("fuzzy extract");
    let shards = vec![shard];
    let tu_names = vec![format!("{}.c", name)];

    let cfg = AnalysisConfig::default();
    let lib_db = cfg.build_library_db();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let rep = run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names);
    let _ = std::fs::remove_dir_all(&dir);
    rep
}

#[test]
fn cve_20_case_paired_recall_and_precision_benchmark() {
    struct Case {
        name: &'static str,
        expect_bug: bool,
        rule_prefix: &'static str,
        code: &'static str,
    }

    let cases = vec![
        // Pair 1: Correlated-branch UAF (Phase 2 Z3 feasibility)
        Case {
            name: "p1_corr_uaf_vuln",
            expect_bug: true,
            rule_prefix: "CWE-416",
            code: r#"
                #include <stdlib.h>
                void f(int *p, int err) {
                    if (err != 0) {
                        free(p);
                    }
                    if (err != 0) {
                        *p = 1;
                    }
                }
            "#,
        },
        Case {
            name: "p1_corr_uaf_safe",
            expect_bug: false,
            rule_prefix: "CWE-416",
            code: r#"
                #include <stdlib.h>
                void f(int *p, int err) {
                    if (err != 0) {
                        free(p);
                    }
                    if (err == 0) {
                        *p = 1;
                    }
                }
            "#,
        },
        // Pair 2: Correlated-branch Double-Free (Phase 2 Z3 feasibility)
        Case {
            name: "p2_corr_df_vuln",
            expect_bug: true,
            rule_prefix: "CWE-415",
            code: r#"
                #include <stdlib.h>
                void f(int *p, int rc) {
                    if (rc < 0) {
                        free(p);
                    }
                    if (rc < 0) {
                        free(p);
                    }
                }
            "#,
        },
        Case {
            name: "p2_corr_df_safe",
            expect_bug: false,
            rule_prefix: "CWE-415",
            code: r#"
                #include <stdlib.h>
                void f(int *p, int rc) {
                    if (rc < 0) {
                        free(p);
                    }
                    if (rc >= 0) {
                        free(p);
                    }
                }
            "#,
        },
        // Pair 3: Copy-Alias UAF (Phase 3 flow-sensitive copy alias)
        Case {
            name: "p3_copy_uaf_vuln",
            expect_bug: true,
            rule_prefix: "CWE-416",
            code: r#"
                #include <stdlib.h>
                void f(int *p) {
                    int *q = p;
                    free(p);
                    *q = 42;
                }
            "#,
        },
        Case {
            name: "p3_copy_uaf_safe",
            expect_bug: false,
            rule_prefix: "CWE-416",
            code: r#"
                #include <stdlib.h>
                void f(int *p) {
                    int *q = p;
                    q = (int *)malloc(sizeof(int));
                    free(p);
                    if (q) {
                        *q = 42;
                    }
                }
            "#,
        },
        // Pair 4: Copy-Alias Double-Free (Phase 3 flow-sensitive copy alias)
        Case {
            name: "p4_copy_df_vuln",
            expect_bug: true,
            rule_prefix: "CWE-415",
            code: r#"
                #include <stdlib.h>
                void f(int *p) {
                    int *q = p;
                    free(p);
                    free(q);
                }
            "#,
        },
        Case {
            name: "p4_copy_df_safe",
            expect_bug: false,
            rule_prefix: "CWE-415",
            code: r#"
                #include <stdlib.h>
                void f(int *p) {
                    int *q = p;
                    free(p);
                    q = (int *)malloc(sizeof(int));
                    free(q);
                }
            "#,
        },
        // Pair 5: Interprocedural Free Wrapper Double-Free (Phase 2 + Phase 4)
        Case {
            name: "p5_wrap_df_vuln",
            expect_bug: true,
            rule_prefix: "CWE-415",
            code: r#"
                #include <stdlib.h>
                static void release_buf(void *x) {
                    free(x);
                }
                void caller(char *buf) {
                    release_buf(buf);
                    free(buf);
                }
            "#,
        },
        Case {
            name: "p5_wrap_df_safe",
            expect_bug: false,
            rule_prefix: "CWE-415",
            code: r#"
                #include <stdlib.h>
                static void release_buf(void *x) {
                    free(x);
                }
                void caller(char *buf, int mode) {
                    if (mode == 1) {
                        release_buf(buf);
                    }
                    if (mode == 2) {
                        free(buf);
                    }
                }
            "#,
        },
        // Pair 6: Interprocedural Nullable-Return NullDeref (Phase 4 Bi-abduction Post)
        Case {
            name: "p6_nullable_ret_vuln",
            expect_bug: true,
            rule_prefix: "CWE-476",
            code: r#"
                #include <stddef.h>
                struct Node { int val; };
                static struct Node g_node;
                static struct Node *find_node(int k) {
                    if (k < 0) return NULL;
                    return &g_node;
                }
                int use_node(int k) {
                    struct Node *n = find_node(k);
                    return n->val;
                }
            "#,
        },
        Case {
            name: "p6_nullable_ret_safe",
            expect_bug: false,
            rule_prefix: "CWE-476",
            code: r#"
                #include <stddef.h>
                struct Node { int val; };
                static struct Node g_node;
                static struct Node *find_node(int k) {
                    if (k < 0) return NULL;
                    return &g_node;
                }
                int use_node(int k) {
                    struct Node *n = find_node(k);
                    if (n != NULL) {
                        return n->val;
                    }
                    return 0;
                }
            "#,
        },
        // Pair 7: NULL Function Pointer Call (libuv/stream.c:1096 pattern)
        Case {
            name: "p7_null_fn_vuln",
            expect_bug: true,
            rule_prefix: "CWE-476",
            code: r#"
                #include <stddef.h>
                typedef void (*cb_t)(int);
                void log_call(int x);
                void dispatch(cb_t cb, int x) {
                    cb(x);
                    if (cb != NULL) {
                        log_call(x);
                    }
                }
            "#,
        },
        Case {
            name: "p7_null_fn_safe",
            expect_bug: false,
            rule_prefix: "CWE-476",
            code: r#"
                #include <stddef.h>
                typedef void (*cb_t)(int);
                void default_cb(int x);
                void dispatch(cb_t cb, int x) {
                    if (cb == NULL) {
                        cb = default_cb;
                    }
                    cb(x);
                }
            "#,
        },
        // Pair 8: Interprocedural DivZero Precondition (Phase 4 div_params)
        Case {
            name: "p8_interproc_div_vuln",
            expect_bug: true,
            rule_prefix: "CWE-369",
            code: r#"
                static int scale_ratio(int total, int denom) {
                    return total / denom;
                }
                int bad_caller(int total) {
                    return scale_ratio(total, 0);
                }
            "#,
        },
        Case {
            name: "p8_interproc_div_safe",
            expect_bug: false,
            rule_prefix: "CWE-369",
            code: r#"
                static int scale_ratio(int total, int denom) {
                    return total / denom;
                }
                int good_caller(int total) {
                    return scale_ratio(total, 4);
                }
            "#,
        },
        // Pair 9: Fixed-Buffer Overflow OOB (CWE-120)
        Case {
            name: "p9_oob_vuln",
            expect_bug: true,
            rule_prefix: "CWE-120",
            code: r#"
                #include <string.h>
                void copy_bad(const char *src) {
                    char buf[8];
                    memcpy(buf, src, 32);
                }
            "#,
        },
        Case {
            name: "p9_oob_safe",
            expect_bug: false,
            rule_prefix: "CWE-120",
            code: r#"
                #include <string.h>
                void copy_ok(const char *src) {
                    char buf[8];
                    memcpy(buf, src, sizeof(buf));
                }
            "#,
        },
        // Pair 10: Interprocedural Out-Param Revival (Phase 4 out_param_inits)
        Case {
            name: "p10_outparam_uaf_vuln",
            expect_bug: true,
            rule_prefix: "CWE-416",
            code: r#"
                #include <stdlib.h>
                void f(int *p) {
                    free(p);
                    *p = 7;
                }
            "#,
        },
        Case {
            name: "p10_outparam_uaf_safe",
            expect_bug: false,
            rule_prefix: "CWE-416",
            code: r#"
                #include <stdlib.h>
                static void reinit_ptr(int **out) {
                    *out = (int *)malloc(sizeof(int));
                }
                void f(int *p) {
                    free(p);
                    reinit_ptr(&p);
                    if (p) {
                        *p = 7;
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
        let rep = analyze_c_source(c.name, c.code);
        let matched = rep.findings.iter().any(|f| f.rule_id.starts_with(c.rule_prefix));
        match (c.expect_bug, matched) {
            (true, true) => tp += 1,
            (true, false) => {
                fn_cnt += 1;
                failures.push(format!("FN on {} (expected {}, got {:?})", c.name, c.rule_prefix, rep.findings));
            }
            (false, false) => tn += 1,
            (false, true) => {
                fp += 1;
                failures.push(format!("FP on {} (unexpected {}, got {:?})", c.name, c.rule_prefix, rep.findings));
            }
        }
    }

    let precision = if tp + fp > 0 { tp as f64 / (tp + fp) as f64 } else { 0.0 };
    let recall = if tp + fn_cnt > 0 { tp as f64 / (tp + fn_cnt) as f64 } else { 0.0 };
    let f1 = if precision + recall > 0.0 {
        2.0 * precision * recall / (precision + recall)
    } else {
        0.0
    };
    println!(
        "[CVE-20 Benchmark] TP={} FP={} TN={} FN={} | Precision={:.1}% Recall={:.1}% F1={:.1}%",
        tp, fp, tn, fn_cnt, precision * 100.0, recall * 100.0, f1 * 100.0
    );
    assert!(
        failures.is_empty(),
        "CVE-20 benchmark failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
