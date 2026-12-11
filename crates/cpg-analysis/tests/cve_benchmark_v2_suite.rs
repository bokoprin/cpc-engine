//! Realistic CVE-Style True-Bug Recall & Precision Benchmark Suite (18 Paired Cases: 9 TP + 9 TN).
//! Uses the full ClangNativeExtractor + V2 SSA AI + PathCheck + SVFG + IFDS Taint pipeline.

use cpg_analysis::{
    compute_function_summaries_with_db, run_ifds_taint, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, AnalysisConfig, Svfg,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;

struct BenchCase {
    name: &'static str,
    expect_bug: bool,
    rule_prefix: &'static str,
    code: &'static str,
}

fn eval_bench_case(c: &BenchCase) -> (Vec<String>, Vec<String>) {
    let dir = std::env::temp_dir().join(format!("cpg_cve_v2_{}_{}", std::process::id(), c.name));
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
        .expect("clang extract");

    let shards = vec![shard];
    let cfg = AnalysisConfig::default();
    let lib_db = cfg.build_library_db();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let tu_names = vec!["test.c".to_string()];

    let path_rep = run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names);
    let svfg = Svfg::build(&shards, &andersen, &lib_db);
    let ifds_rep = run_ifds_taint(&shards, &svfg, &cfg, &lib_db);

    let path_rules: Vec<String> = path_rep.findings.into_iter().map(|f| f.rule_id).collect();
    let taint_sinks: Vec<String> = ifds_rep.traces.into_iter().map(|t| t.sink_name).collect();
    let _ = std::fs::remove_dir_all(&dir);
    (path_rules, taint_sinks)
}

#[test]
fn cve_benchmark_v2_recall_and_precision_report() {
    let cases = vec![
        // 1. Off-by-one loop OOB write (CVE-style)
        BenchCase {
            name: "01_oob_loop_off_by_one_tp",
            expect_bug: true,
            rule_prefix: "CWE-120",
            code: r#"
                #include <stdlib.h>
                void fill(int n) {
                    if (n <= 0 || n > 64) return;
                    char *buf = (char *)malloc((size_t)n);
                    if (!buf) return;
                    for (int i = 0; i <= n; i++) {
                        buf[i] = 0;
                    }
                    free(buf);
                }
            "#,
        },
        BenchCase {
            name: "01_oob_loop_bounded_tn",
            expect_bug: false,
            rule_prefix: "CWE-120",
            code: r#"
                #include <stdlib.h>
                void fill(int n) {
                    if (n <= 0 || n > 64) return;
                    char *buf = (char *)malloc((size_t)n);
                    if (!buf) return;
                    for (int i = 0; i < n; i++) {
                        buf[i] = 0;
                    }
                    free(buf);
                }
            "#,
        },
        // 2. Missing +1 NUL-byte allocation -> heap OOB memcpy
        BenchCase {
            name: "02_alloc_missing_nul_oob_tp",
            expect_bug: true,
            rule_prefix: "CWE-120",
            code: r#"
                #include <stdlib.h>
                #include <string.h>
                char *dup_str(const char *s) {
                    size_t len = strlen(s);
                    char *p = (char *)malloc(len);
                    if (!p) return NULL;
                    memcpy(p, s, len + 1);
                    return p;
                }
            "#,
        },
        BenchCase {
            name: "02_alloc_with_nul_safe_tn",
            expect_bug: false,
            rule_prefix: "CWE-120",
            code: r#"
                #include <stdlib.h>
                #include <string.h>
                char *dup_str(const char *s) {
                    size_t len = strlen(s);
                    char *p = (char *)malloc(len + 1);
                    if (!p) return NULL;
                    memcpy(p, s, len + 1);
                    return p;
                }
            "#,
        },
        // 3. Interprocedural UAF
        BenchCase {
            name: "03_interproc_uaf_tp",
            expect_bug: true,
            rule_prefix: "CWE-416",
            code: r#"
                #include <stdlib.h>
                static void release_buf(int *p) {
                    free(p);
                }
                int read_after(int *p) {
                    release_buf(p);
                    return *p;
                }
            "#,
        },
        BenchCase {
            name: "03_interproc_uaf_tn",
            expect_bug: false,
            rule_prefix: "CWE-416",
            code: r#"
                #include <stdlib.h>
                static void maybe_release(int *p, int flag) {
                    if (flag) free(p);
                }
                int read_safe(int *p, int flag) {
                    maybe_release(p, flag);
                    if (!flag) return *p;
                    return 0;
                }
            "#,
        },
        // 4. Double-Free through pointer alias
        BenchCase {
            name: "04_alias_double_free_tp",
            expect_bug: true,
            rule_prefix: "CWE-415",
            code: r#"
                #include <stdlib.h>
                void cleanup(int *p, int err) {
                    int *q = p;
                    free(p);
                    if (err) {
                        free(q);
                    }
                }
            "#,
        },
        BenchCase {
            name: "04_alias_double_free_tn",
            expect_bug: false,
            rule_prefix: "CWE-415",
            code: r#"
                #include <stdlib.h>
                void cleanup(int *p, int err) {
                    int *q = p;
                    free(p);
                    q = NULL;
                    if (err) {
                        free(q);
                    }
                }
            "#,
        },
        // 5. Interprocedural Nullable Return -> NullDeref
        BenchCase {
            name: "05_nullable_ret_deref_tp",
            expect_bug: true,
            rule_prefix: "CWE-476",
            code: r#"
                #include <stdlib.h>
                static char *alloc_hdr(int n) {
                    if (n <= 0) return NULL;
                    return (char *)malloc((size_t)n);
                }
                int init_hdr(int sz) {
                    char *h = alloc_hdr(sz);
                    h[0] = 1;
                    free(h);
                    return 0;
                }
            "#,
        },
        BenchCase {
            name: "05_nullable_ret_deref_tn",
            expect_bug: false,
            rule_prefix: "CWE-476",
            code: r#"
                #include <stdlib.h>
                static char *alloc_hdr(int n) {
                    if (n <= 0) return NULL;
                    return (char *)malloc((size_t)n);
                }
                int init_hdr(int sz) {
                    char *h = alloc_hdr(sz);
                    if (!h) return -1;
                    h[0] = 1;
                    free(h);
                    return 0;
                }
            "#,
        },
        // 6. Interprocedural Division by Zero
        BenchCase {
            name: "06_interproc_divzero_tp",
            expect_bug: true,
            rule_prefix: "CWE-369",
            code: r#"
                static int ratio(int total, int count) {
                    return total / count;
                }
                int compute(int c) {
                    if (c >= 0) {
                        return ratio(100, c);
                    }
                    return 0;
                }
            "#,
        },
        BenchCase {
            name: "06_interproc_divzero_tn",
            expect_bug: false,
            rule_prefix: "CWE-369",
            code: r#"
                static int ratio(int total, int count) {
                    return total / count;
                }
                int compute(int c) {
                    if (c > 0) {
                        return ratio(100, c);
                    }
                    return 0;
                }
            "#,
        },
        // 7. Tainted length from recv -> memcpy overflow
        BenchCase {
            name: "07_taint_recv_memcpy_tp",
            expect_bug: true,
            rule_prefix: "TAINT",
            code: r#"
                #include <string.h>
                #include <stdint.h>
                typedef long ssize_t;
                extern ssize_t recv(int fd, void *buf, size_t len, int flags);
                void handle_pkt(int fd) {
                    char buf[256];
                    char out[64];
                    ssize_t n = recv(fd, buf, sizeof(buf), 0);
                    if (n < 2) return;
                    uint16_t len = 0;
                    memcpy(&len, buf, 2);
                    memcpy(out, buf + 2, len);
                }
            "#,
        },
        BenchCase {
            name: "07_taint_recv_memcpy_tn",
            expect_bug: false,
            rule_prefix: "TAINT",
            code: r#"
                #include <string.h>
                #include <stdint.h>
                typedef long ssize_t;
                extern ssize_t recv(int fd, void *buf, size_t len, int flags);
                void handle_pkt(int fd) {
                    char buf[256];
                    char out[64];
                    ssize_t n = recv(fd, buf, sizeof(buf), 0);
                    if (n < 2) return;
                    uint16_t len = 0;
                    memcpy(&len, buf, 2);
                    if (len <= sizeof(out)) {
                        memcpy(out, buf + 2, len);
                    }
                }
            "#,
        },
        // 8. Tainted input -> system() command injection
        BenchCase {
            name: "08_taint_system_tp",
            expect_bug: true,
            rule_prefix: "TAINT",
            code: r#"
                #include <stdio.h>
                #include <stdlib.h>
                void run_cmd(void) {
                    char cmd[256];
                    if (fgets(cmd, sizeof(cmd), stdin)) {
                        system(cmd);
                    }
                }
            "#,
        },
        BenchCase {
            name: "08_taint_system_tn",
            expect_bug: false,
            rule_prefix: "TAINT",
            code: r#"
                #include <stdio.h>
                #include <stdlib.h>
                #include <string.h>
                void run_cmd(void) {
                    char cmd[256];
                    if (fgets(cmd, sizeof(cmd), stdin)) {
                        if (strcmp(cmd, "status") == 0) {
                            system("uptime");
                        }
                    }
                }
            "#,
        },
        // 9. Unchecked realloc() -> NullDeref
        BenchCase {
            name: "09_realloc_null_deref_tp",
            expect_bug: true,
            rule_prefix: "CWE-476",
            code: r#"
                #include <stdlib.h>
                void grow(int *p, size_t new_sz) {
                    p = (int *)realloc(p, new_sz);
                    *p = 42;
                }
            "#,
        },
        BenchCase {
            name: "09_realloc_null_checked_tn",
            expect_bug: false,
            rule_prefix: "CWE-476",
            code: r#"
                #include <stdlib.h>
                void grow(int *p, size_t new_sz) {
                    int *tmp = (int *)realloc(p, new_sz);
                    if (!tmp) {
                        free(p);
                        return;
                    }
                    p = tmp;
                    *p = 42;
                }
            "#,
        },
    ];

    let mut tp = 0usize;
    let mut fp = 0usize;
    let mut fn_cnt = 0usize;
    let mut tn = 0usize;

    for c in &cases {
        let (path_rules, taint_sinks) = eval_bench_case(c);
        let matched = if c.rule_prefix == "TAINT" {
            !taint_sinks.is_empty()
        } else {
            path_rules.iter().any(|r| r.starts_with(c.rule_prefix) || (c.rule_prefix == "CWE-120" && r.starts_with("CWE-119")))
        };
        match (c.expect_bug, matched) {
            (true, true) => {
                tp += 1;
                println!("[PASS TP] {} -> path={:?} taint={:?}", c.name, path_rules, taint_sinks);
            }
            (true, false) => {
                fn_cnt += 1;
                println!("[MISS FN] {} (expected {}) -> path={:?} taint={:?}", c.name, c.rule_prefix, path_rules, taint_sinks);
            }
            (false, false) => {
                tn += 1;
                println!("[PASS TN] {} -> path={:?} taint={:?}", c.name, path_rules, taint_sinks);
            }
            (false, true) => {
                fp += 1;
                println!("[FAIL FP] {} (unexpected {}) -> path={:?} taint={:?}", c.name, c.rule_prefix, path_rules, taint_sinks);
            }
        }
    }

    let recall = (tp as f64) / ((tp + fn_cnt) as f64) * 100.0;
    let precision = if tp + fp > 0 { (tp as f64) / ((tp + fp) as f64) * 100.0 } else { 100.0 };
    println!(
        "\n=== CVE Benchmark V2 Summary: TP={tp}, FP={fp}, FN={fn_cnt}, TN={tn} | Recall={recall:.1}% | Precision={precision:.1}% ==="
    );
}
