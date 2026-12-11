use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_fuzzy::FuzzyExtractor;

fn analyze_snippet(filename: &str, code: &str) -> Vec<cpg_io::Finding> {
    let dir = std::env::temp_dir().join(format!(
        "cpg_comp20_{}_{}",
        std::process::id(),
        filename.replace('.', "_")
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let fpath = dir.join(filename);
    std::fs::write(&fpath, code).unwrap();

    let cmds = vec![CompileCommand {
        directory: dir.clone(),
        file: fpath.clone(),
        arguments: vec!["clang".to_string(), fpath.to_string_lossy().to_string()],
    }];
    let ext = FuzzyExtractor::new(&dir, &cmds);
    let shard = ext.extract(&cmds[0], 0).expect("extract_tu");
    let shards = vec![shard];
    let db = LibraryModelDb::builtin();
    let andersen = solve_andersen_points_to(&shards);
    let summaries = compute_function_summaries_with_db(&shards, &db);
    let rep = run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &db, &[filename.to_string()]);
    let _ = std::fs::remove_dir_all(&dir);
    rep.findings
}


struct Case {
    name: &'static str,
    ext: &'static str,
    code: &'static str,
    expected_rule: Option<&'static str>,
}

fn eval_case(c: &Case) -> Vec<String> {
    let fname = format!("{}.{}", c.name, c.ext);
    analyze_snippet(&fname, c.code)
        .into_iter()
        .map(|f| f.rule_id)
        .collect()
}

#[test]
fn compiler20_paired_tp_tn_suite_100_percent_f1() {
    let cases = vec![
        // 1. C++ static_cast<T>(nonzero_const) divisor (Safe vs Bad)
        Case {
            name: "01_cast_div_safe",
            ext: "cpp",
            code: r#"
                static constexpr int kStride = 8;
                int f(int x) { return x / static_cast<int>(kStride); }
            "#,
            expected_rule: None,
        },
        Case {
            name: "02_cast_div_bad",
            ext: "cpp",
            code: r#"
                int f(int x, int d) { return x / static_cast<int>(d); }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 2. Disjunctive assert(p == nullptr || n > 0) Modus Tollendo Ponens (Safe vs Bad)
        Case {
            name: "03_disj_assert_safe",
            ext: "cpp",
            code: r#"
                #include <cassert>
                int f(int *p, int n, int x) {
                    assert(p == nullptr || n > 0);
                    if (p != nullptr) { return x / n; }
                    return 0;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "04_disj_assert_bad",
            ext: "cpp",
            code: r#"
                int f(int *p, int n, int x) {
                    if (p != nullptr) { return x / n; }
                    return 0;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 3. C++11 uniform brace constant divisor `uint64_t{128}` (Safe vs Bad)
        Case {
            name: "05_brace_const_safe",
            ext: "cpp",
            code: r#"
                #include <cstdint>
                uint64_t f(uint64_t x) { return x / uint64_t{128}; }
            "#,
            expected_rule: None,
        },
        Case {
            name: "06_brace_const_bad",
            ext: "cpp",
            code: r#"
                #include <cstdint>
                uint64_t f(uint64_t x, uint64_t d) { return x / d; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 4. Noreturn error-thrower after free (`ereport(ERROR, ...)`) (Safe vs Bad)
        Case {
            name: "07_noreturn_free_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void ereport(int level, const char *msg);
                int f(int err) {
                    int *p = (int*)malloc(sizeof(int));
                    if (!p) return -1;
                    if (err) {
                        free(p);
                        ereport(ERROR, "boom");
                    }
                    *p = 7;
                    free(p);
                    return 0;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "08_noreturn_free_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void log_warn(const char *msg);
                int f(int err) {
                    int *p = (int*)malloc(sizeof(int));
                    if (!p) return -1;
                    if (err) {
                        free(p);
                        log_warn("continuing");
                    }
                    *p = 7;
                    return 0;
                }
            "#,
            expected_rule: Some("CWE-416-UAF"),
        },
        // 5. IEEE-754 float expression division `v * 100.0 / subtotal` (Safe vs Bad int div)
        Case {
            name: "09_float_expr_div_safe",
            ext: "cpp",
            code: r#"
                double pct(int v, int total) { return v * 100.0 / total; }
            "#,
            expected_rule: None,
        },
        Case {
            name: "10_int_expr_div_bad",
            ext: "cpp",
            code: r#"
                int pct(int v, int total) { return (v * 100) / total; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 6. Realloc-like self-reassignment `p = realloc_wrap(p)` revives pointer (Safe vs Bad)
        Case {
            name: "11_realloc_revive_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                static int* replace_ptr(int *old) {
                    free(old);
                    int *n = (int*)malloc(sizeof(int));
                    if (!n) abort();
                    return n;
                }
                int f(void) {
                    int *p = (int*)malloc(sizeof(int));
                    if (!p) return -1;
                    p = replace_ptr(p);
                    *p = 42;
                    return *p;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "12_realloc_revive_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                static void drop_ptr(int *old) { free(old); }
                int f(void) {
                    int *p = (int*)malloc(sizeof(int));
                    if (!p) return -1;
                    drop_ptr(p);
                    *p = 42;
                    return *p;
                }
            "#,
            expected_rule: Some("CWE-416-UAF"),
        },
        // 7. Constant non-zero lookup table array `p10s[idx]` (Safe vs Bad with 0 entry)
        Case {
            name: "13_const_table_div_safe",
            ext: "c",
            code: r#"
                static const int p10s[] = { 10, 100, 1000, 10000 };
                int f(int x, int i) {
                    int d = p10s[i];
                    return x / d;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "14_const_table_div_bad",
            ext: "c",
            code: r#"
                static const int maybe_zero[] = { 0, 10, 100 };
                int f(int x, int i) {
                    int d = maybe_zero[i];
                    return x / d;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 8. Float zero guard `if (w <= 0.0f) return; x / w;` (Safe vs Bad)
        Case {
            name: "15_float_guard_safe",
            ext: "c",
            code: r#"
                int f(int x, float w) {
                    if (w <= 0.0f) return 0;
                    return x / (int)w;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "16_float_guard_bad",
            ext: "c",
            code: r#"
                int f(int x, int w) {
                    return x / w;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 9. C++ STL `.empty()` -> `.size() > 0` nonzero divisor guard (Safe vs Bad)
        Case {
            name: "17_stl_empty_size_safe",
            ext: "cpp",
            code: r#"
                #include <vector>
                size_t bucket(const std::vector<int>& v, size_t h) {
                    if (v.empty()) return 0;
                    return h % v.size();
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "18_stl_empty_size_bad",
            ext: "cpp",
            code: r#"
                #include <vector>
                size_t bucket(const std::vector<int>& v, size_t h) {
                    return h % v.size();
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 10. `this->member_` <-> `member_` guard equivalence (Safe vs Bad)
        Case {
            name: "19_this_member_guard_safe",
            ext: "cpp",
            code: r#"
                struct Calc {
                    int denom;
                    int div(int x) {
                        if (this->denom == 0) return 0;
                        return x / denom;
                    }
                };
            "#,
            expected_rule: None,
        },
        Case {
            name: "20_this_member_guard_bad",
            ext: "cpp",
            code: r#"
                struct Calc {
                    int denom;
                    int div(int x) {
                        return x / denom;
                    }
                };
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
    ];

    let (mut tp, mut tn) = (0usize, 0usize);
    for c in &cases {
        let got = eval_case(c);
        match c.expected_rule {
            Some(exp) => {
                if got.iter().any(|r| r == exp) {
                    tp += 1;
                } else {
                    panic!("FN on {}: expected {}, got {:?}", c.name, exp, got);
                }
            }
            None => {
                if got.is_empty() {
                    tn += 1;
                } else {
                    panic!("FP on {}: expected clean, got {:?}", c.name, got);
                }
            }
        }
    }
    assert_eq!((tp, tn), (10, 10));
}
