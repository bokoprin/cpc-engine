//! 12-Case Paired Compiler-Grade Precision & Full Joern CPG 1.1 Parity Suite (`compiler_grade_suite.rs`).
//! Validates:
//! 1. Disjunctive Path-Splitting Correlated Branch NULL (`if (flag) p = &x; if (!flag) *p` vs `if (flag) *p`)
//! 2. Modern C++ Lambda Reference Capture Escape (`CWE-416-DANGLING-CAPTURE`)
//! 3. Modern C++ STL Container Iterator Invalidation (`CWE-416-ITERATOR-INVAL`)
//! 4. Modern C++ `std::string_view` Dangling Temporary (`CWE-416-DANGLING-VIEW`)
//! 5. Modern C++ `std::weak_ptr::lock()` Nullable Deref (`CWE-476-NULL-DEREF`)
//! 6. Pointer Arithmetic Fixed-Array OOB (`*(buf + idx)` -> `CWE-119-OOB`)
//! 7. Full Joern CPG 1.1 Neo4j CSV parity (`LINE_NUMBER`, `COLUMN_NUMBER`, `ORDER`, `ARGUMENT_INDEX`, `DOMINATE`)

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{merge_and_write_slab_with_extras, CompileCommand, TuExtractor};
use cpg_core::MmapGraph;
use cpg_fuzzy::FuzzyExtractor;
use cpg_io::export_neo4j_csv_joern_parallel_with_root;
use std::sync::atomic::{AtomicU64, Ordering};

static COMP_COUNTER: AtomicU64 = AtomicU64::new(1);

struct CompilerGradeCase {
    name: &'static str,
    expect_rule: Option<&'static str>,
    code: &'static str,
}

fn run_case(name: &str, code: &str) -> Vec<String> {
    let id = COMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cpc_comp_{}_{}", name, id));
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
fn compiler_grade_12_case_paired_precision_suite() {
    let cases = vec![
        // 1. Disjunctive Path-Splitting Correlated Branch NULL (Bad vs Safe)
        CompilerGradeCase {
            name: "comp1_disjunctive_null_bad",
            expect_rule: Some("CWE-476-NULL-DEREF"),
            code: r#"
int bad_corr(int flag, int x) {
    int* p = nullptr;
    if (flag) {
        p = &x;
    }
    if (!flag) {
        return *p;
    }
    return 0;
}
"#,
        },
        CompilerGradeCase {
            name: "comp1_disjunctive_null_safe",
            expect_rule: None,
            code: r#"
int safe_corr(int flag, int x) {
    int* p = nullptr;
    if (flag) {
        p = &x;
    }
    if (flag) {
        return *p;
    }
    return 0;
}
"#,
        },
        // 2. Lambda Capture-by-Reference Escape (Bad vs Safe)
        CompilerGradeCase {
            name: "comp2_lambda_ref_bad",
            expect_rule: Some("CWE-416-DANGLING-CAPTURE"),
            code: r#"
auto make_bad_adder() {
    int local_val = 42;
    return [&local_val](int y) { return local_val + y; };
}
"#,
        },
        CompilerGradeCase {
            name: "comp2_lambda_val_safe",
            expect_rule: None,
            code: r#"
auto make_safe_adder() {
    int local_val = 42;
    return [local_val](int y) { return local_val + y; };
}
"#,
        },
        // 3. STL Container Iterator Invalidation (Bad vs Safe)
        CompilerGradeCase {
            name: "comp3_iter_inval_bad",
            expect_rule: Some("CWE-416-ITERATOR-INVAL"),
            code: r#"
#include <vector>
int bad_iter(std::vector<int>& v) {
    auto it = v.begin();
    v.push_back(99);
    return *it;
}
"#,
        },
        CompilerGradeCase {
            name: "comp3_iter_inval_safe",
            expect_rule: None,
            code: r#"
#include <vector>
int safe_iter(std::vector<int>& v) {
    auto it = v.begin();
    v.push_back(99);
    it = v.begin();
    return *it;
}
"#,
        },
        // 4. std::string_view Dangling Temporary (Bad vs Safe)
        CompilerGradeCase {
            name: "comp4_string_view_bad",
            expect_rule: Some("CWE-416-DANGLING-VIEW"),
            code: r#"
#include <string>
#include <string_view>
size_t bad_view() {
    std::string_view sv = std::string("temporary");
    return sv.size();
}
"#,
        },
        CompilerGradeCase {
            name: "comp4_string_view_safe",
            expect_rule: None,
            code: r#"
#include <string>
#include <string_view>
size_t safe_view() {
    std::string owner = "persistent";
    std::string_view sv = owner;
    return sv.size();
}
"#,
        },
        // 5. std::weak_ptr::lock() Nullable Deref (Bad vs Safe)
        CompilerGradeCase {
            name: "comp5_weak_lock_bad",
            expect_rule: Some("CWE-476-NULL-DEREF"),
            code: r#"
#include <memory>
struct Node { int v; };
int bad_weak(std::weak_ptr<Node> wp) {
    auto sp = wp.lock();
    return sp->v;
}
"#,
        },
        CompilerGradeCase {
            name: "comp5_weak_lock_safe",
            expect_rule: None,
            code: r#"
#include <memory>
struct Node { int v; };
int safe_weak(std::weak_ptr<Node> wp) {
    if (auto sp = wp.lock()) {
        return sp->v;
    }
    return 0;
}
"#,
        },
        // 6. Pointer Arithmetic Fixed-Array OOB (Bad vs Safe)
        CompilerGradeCase {
            name: "comp6_ptr_arith_oob_bad",
            expect_rule: Some("CWE-119-OOB"),
            code: r#"
char bad_ptr_arith() {
    char buf[8];
    return *(buf + 10);
}
"#,
        },
        CompilerGradeCase {
            name: "comp6_ptr_arith_oob_safe",
            expect_rule: None,
            code: r#"
char safe_ptr_arith() {
    char buf[8];
    return *(buf + 3);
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
        "[compiler_grade_suite] TP={} FP={} TN={} FN={} | Precision={:.1}% Recall={:.1}% F1={:.1}%",
        tp, fp, tn, fn_cnt, prec * 100.0, rec * 100.0, f1 * 100.0
    );
    assert!(
        failures.is_empty(),
        "compiler_grade_suite failures:\n{}",
        failures.join("\n")
    );
}

#[test]
fn joern_cpg11_full_properties_and_dominate_edges() {
    let id = COMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cpc_joern_full_{}", id));
    let _ = std::fs::create_dir_all(&dir);
    let src_file = dir.join("dom.cpp");
    std::fs::write(
        &src_file,
        "int helper(int a, int b) {\n    if (a > 0) {\n        return a + b;\n    }\n    return b;\n}\n",
    )
    .unwrap();

    let cmds = vec![CompileCommand {
        directory: dir.clone(),
        file: src_file.clone(),
        arguments: vec!["clang++".into(), "-std=c++17".into()],
    }];
    let shard = FuzzyExtractor::new(&dir, &cmds).extract(&cmds[0], 0).unwrap();
    let slab = dir.join("graph.cpgslab");
    merge_and_write_slab_with_extras(&[shard], &[], &[], &slab).unwrap();
    let graph = MmapGraph::open(&slab).unwrap();

    let neo_dir = dir.join("neo4j");
    let tu_files = vec!["dom.cpp".to_string()];
    let stats = export_neo4j_csv_joern_parallel_with_root(&graph, &tu_files, Some(&dir), &neo_dir)
        .expect("neo4j export");
    assert!(stats.num_nodes > 0);
    assert!(stats.num_edges > 0);

    let nh = std::fs::read_to_string(neo_dir.join("nodes_header.csv")).unwrap();
    for col in [
        "LINE_NUMBER:int",
        "COLUMN_NUMBER:int",
        "ORDER:int",
        "ARGUMENT_INDEX:int",
        "IS_EXTERNAL:boolean",
        "DISPATCH_TYPE:string",
    ] {
        assert!(nh.contains(col), "missing Joern CPG 1.1 column: {}", col);
    }

    let nd = std::fs::read_to_string(neo_dir.join("nodes_data.csv")).unwrap();
    assert!(
        nd.lines().any(|l| l.contains("METHOD,helper") && l.contains(",1,1,")),
        "expected exact 1-based LINE_NUMBER=1, COLUMN_NUMBER=1 for helper method:\n{}",
        nd
    );

    let ed = std::fs::read_to_string(neo_dir.join("edges_data.csv")).unwrap();
    assert!(
        ed.contains(",DOMINATE\n"),
        "expected Joern CPG 1.1 DOMINATE edges in edges_data.csv"
    );

    let _ = std::fs::remove_dir_all(&dir);
}
