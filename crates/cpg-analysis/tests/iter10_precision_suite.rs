use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_fuzzy::FuzzyExtractor;

fn analyze_snippet(filename: &str, code: &str) -> Vec<cpg_io::Finding> {
    let dir = std::env::temp_dir().join(format!(
        "cpg_iter10_{}_{}",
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

#[test]
fn iter10_paired_precision_suite_10_cases() {
    struct Case {
        name: &'static str,
        file: &'static str,
        code: &'static str,
        expected_rule: Option<&'static str>,
    }

    let cases = vec![
        // 1. Ternary nonzero & MAX(x, 1) safe vs unguarded div bug (Iter 1: zstd)
        Case {
            name: "it1_ternary_max_div_safe",
            file: "it1_safe.c",
            code: r#"
int calc(int n, int mode) {
    int div1 = mode ? 3 : 4;
    int div2 = MAX(n, 1);
    return (n / div1) + (n / div2);
}
"#,
            expected_rule: None,
        },
        Case {
            name: "it1_ternary_zero_div_bug",
            file: "it1_bug.c",
            code: r#"
int calc_bug(int n, int d) {
    return n / d;
}
"#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 2. do-while body initializes variable before while(cond) vs uninit read (Iter 1: zstd)
        Case {
            name: "it2_dowhile_init_safe",
            file: "it2_safe.c",
            code: r#"
int read_len(int a) {
    int len;
    do {
        len = a + 1;
    } while (len > 10);
    return len;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "it2_uninit_branch_bug",
            file: "it2_bug.c",
            code: r#"
int bad_init(int flag) {
    int len;
    if (flag) {
        len = 42;
    }
    return len + 1;
}
"#,
            expected_rule: Some("CWE-457-UNINIT-VAR"),
        },
        // 3. C++ range-for reference `&vtable` return safe vs returning `&local` bug (Iter 3: flatbuffers)
        Case {
            name: "it3_range_for_ref_return_safe",
            file: "it3_safe.cpp",
            code: r#"
struct Item { int id; };
struct Container { Item arr[4]; };
Item* find_item(Item (&items)[4], int target) {
    for (Item& it : items) {
        if (it.id == target) return &it;
    }
    return nullptr;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "it3_return_local_addr_bug",
            file: "it3_bug.cpp",
            code: r#"
int* bad_ret() {
    int local_val = 7;
    return &local_val;
}
"#,
            expected_rule: Some("CWE-562-RETURN-LOCAL-ADDR"),
        },
        // 4. Unconditional `for (;;)` loop initializes before exit vs conditional loop bug (Iter 6: abseil)
        Case {
            name: "it4_uncond_loop_init_safe",
            file: "it4_safe.cpp",
            code: r#"
int spin_compute(int x) {
    int k;
    for (;;) {
        k = x * 2;
        if (k > 0) break;
    }
    return k + 1;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "it4_cond_loop_uninit_bug",
            file: "it4_bug.cpp",
            code: r#"
int maybe_compute(int x, int n) {
    int k;
    for (int i = 0; i < n; ++i) {
        k = x * 2;
    }
    return k + 1;
}
"#,
            expected_rule: Some("CWE-457-UNINIT-VAR"),
        },
        // 5. `for (i = 0; i < n; i += step) { step = ...; }` update-after-body safe vs UAF bug (Iter 10: jemalloc/curl)
        Case {
            name: "it5_for_update_after_body_safe",
            file: "it5_safe.c",
            code: r#"
int walk(int n) {
    int i, step;
    int sum = 0;
    for (i = 0; i < n; i += step) {
        step = 2;
        sum += i;
    }
    return sum;
}
"#,
            expected_rule: None,
        },
        Case {
            name: "it5_uaf_write_bug",
            file: "it5_bug.cpp",
            code: r#"
void bad_write(int *p) {
    delete p;
    *p = 99;
}
"#,
            expected_rule: Some("CWE-416-UAF"),
        },
    ];

    let (mut tp, mut fp, mut tn, mut fn_cnt) = (0usize, 0usize, 0usize, 0usize);
    let mut failures = Vec::new();
    for c in &cases {
        let findings = analyze_snippet(c.file, c.code);
        let rules: Vec<&str> = findings.iter().map(|f| f.rule_id.as_str()).collect();
        match c.expected_rule {
            Some(exp) => {
                if rules.iter().any(|r| *r == exp) {
                    tp += 1;
                } else {
                    fn_cnt += 1;
                    failures.push(format!("FN on {} (expected {}, got {:?})", c.name, exp, rules));
                }
            }
            None => {
                if findings.is_empty() {
                    tn += 1;
                } else {
                    fp += 1;
                    failures.push(format!("FP on {} (expected clean, got {:?})", c.name, rules));
                }
            }
        }
    }
    let prec = if tp + fp > 0 { 100.0 * tp as f64 / (tp + fp) as f64 } else { 100.0 };
    let rec = if tp + fn_cnt > 0 { 100.0 * tp as f64 / (tp + fn_cnt) as f64 } else { 100.0 };
    let f1 = if prec + rec > 0.0 { 2.0 * prec * rec / (prec + rec) } else { 0.0 };
    println!(
        "[iter10_precision_suite] TP={} FP={} TN={} FN={} | Precision={:.1}% Recall={:.1}% F1={:.1}%",
        tp, fp, tn, fn_cnt, prec, rec, f1
    );
    assert!(failures.is_empty(), "iter10_precision_suite failures:\n{}", failures.join("\n"));
}
