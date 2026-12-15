//! 12-Case Paired Clang-Grade Precision & Joern CPG 1.1 Neo4j Compliance Suite (`clang_grade_suite.rs`).
//! Validates:
//! 1. Stage-2 Z3 QF_BV BitVector refutation (`(x | 1) != 0` UNSAT DivZero, bitmask bounds)
//! 2. Stage-2 Z3 QF_BV 32-bit Integer Overflow (`CWE-190-INT-OVERFLOW`) on `malloc(n * sizeof(T))` vs bounded `n <= 1024`
//! 3. Guarded Bi-Abduction correlated return-code summaries (`(ret == 0) => (*out != NULL)`)
//! 4. Field-sensitive heap ownership separation (`h->a` freed vs `h->b` safe; `h->buf` new[] vs delete)
//! 5. Joern CPG 1.1 Neo4j bulk-import CSV schema compliance & Joern v4 FlatGraph round-trip verification

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{merge_and_write_slab_with_extras, CompileCommand, TuExtractor};
use cpg_core::MmapGraph;
use cpg_fuzzy::FuzzyExtractor;
use cpg_io::{export_flatgraph_v4, export_neo4j_csv_joern_parallel, verify_flatgraph_v4};
use std::sync::atomic::{AtomicU64, Ordering};

static CG_COUNTER: AtomicU64 = AtomicU64::new(1);

struct ClangGradeCase {
    name: &'static str,
    expect_rule: Option<&'static str>,
    code: &'static str,
}

fn run_case(name: &str, code: &str) -> Vec<String> {
    let id = CG_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cpc_cg_{}_{}", name, id));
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
fn clang_grade_10_case_paired_precision_suite() {
    let cases = vec![
        // 1. Z3 QF_BV Integer Overflow on malloc(param * sizeof(int)) (Bad vs Bounded Safe)
        ClangGradeCase {
            name: "cg1_bv_cwe190_bad",
            expect_rule: Some("CWE-190-INT-OVERFLOW"),
            code: r#"
#include <stdlib.h>
void* bad_alloc(unsigned int n) {
    return malloc(n * sizeof(int));
}
"#,
        },
        ClangGradeCase {
            name: "cg1_bv_cwe190_safe",
            expect_rule: None,
            code: r#"
#include <stdlib.h>
void* safe_alloc(unsigned int n) {
    if (n > 1024) return NULL;
    return malloc(n * sizeof(int));
}
"#,
        },
        // 2. Guarded Bi-Abduction Correlated Return Code: (ret == 0) => (*out != NULL)
        ClangGradeCase {
            name: "cg2_biabduction_retcode_bad",
            expect_rule: Some("CWE-476-NULL-DEREF"),
            code: r#"
#include <stdlib.h>
struct Obj { int v; };
int init_obj(Obj** out) {
    *out = (Obj*)malloc(sizeof(Obj));
    if (!*out) return -1;
    return 0;
}
int caller_unchecked() {
    Obj* p = nullptr;
    init_obj(&p);
    return p->v;
}
"#,
        },
        ClangGradeCase {
            name: "cg2_biabduction_retcode_safe",
            expect_rule: None,
            code: r#"
#include <stdlib.h>
struct Obj { int v; };
int init_obj(Obj** out) {
    *out = (Obj*)malloc(sizeof(Obj));
    if (!*out) return -1;
    return 0;
}
int caller_checked() {
    Obj* p = nullptr;
    int rc = init_obj(&p);
    if (rc == 0) {
        return p->v;
    }
    return -1;
}
"#,
        },
        // 3. Field-Sensitive Heap Ownership Separation (`h->a` vs `h->b`)
        ClangGradeCase {
            name: "cg3_field_uaf_bad",
            expect_rule: Some("CWE-416-UAF"),
            code: r#"
struct Holder { int* a; int* b; };
int bad_field_uaf(Holder* h) {
    delete h->a;
    return *h->a;
}
"#,
        },
        ClangGradeCase {
            name: "cg3_field_uaf_safe",
            expect_rule: None,
            code: r#"
struct Holder { int* a; int* b; };
int safe_field_sep(Holder* h) {
    delete h->a;
    return *h->b;
}
"#,
        },
        // 4. Field-Sensitive Mismatched Deallocation (`h->buf = new int[8]; delete h->buf;`)
        ClangGradeCase {
            name: "cg4_field_mismatch_bad",
            expect_rule: Some("CWE-762-MISMATCHED-DEALLOC"),
            code: r#"
struct Buf { int* data; };
void bad_field_mismatch(Buf* b) {
    b->data = new int[8];
    delete b->data;
}
"#,
        },
        ClangGradeCase {
            name: "cg4_field_mismatch_safe",
            expect_rule: None,
            code: r#"
struct Buf { int* data; };
void safe_field_mismatch(Buf* b) {
    b->data = new int[8];
    delete[] b->data;
}
"#,
        },
        // 5. Z3 QF_BV Direct BitVector API verification via Division by `(x | 1)` vs unguarded `x`
        ClangGradeCase {
            name: "cg5_bv_div_bad",
            expect_rule: Some("CWE-369-DIV-ZERO"),
            code: r#"
int bad_div(int a, int x) {
    return a / x;
}
"#,
        },
        ClangGradeCase {
            name: "cg5_bv_div_or1_safe",
            expect_rule: None,
            code: r#"
int safe_div_or1(int a, int x) {
    return a / (x | 1);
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
            Some(want) => {
                if got.iter().any(|r| r.starts_with(want)) {
                    tp += 1;
                } else {
                    fn_cnt += 1;
                    failures.push(format!("FN [{}]: expected {}, got {:?}", c.name, want, got));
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

    let prec = if tp + fp > 0 { 100.0 * tp as f64 / (tp + fp) as f64 } else { 100.0 };
    let rec = if tp + fn_cnt > 0 { 100.0 * tp as f64 / (tp + fn_cnt) as f64 } else { 100.0 };
    let f1 = if prec + rec > 0.0 { 2.0 * prec * rec / (prec + rec) } else { 0.0 };
    eprintln!(
        "[clang_grade_suite] TP={} FP={} TN={} FN={} | Precision={:.1}% Recall={:.1}% F1={:.1}%",
        tp, fp, tn, fn_cnt, prec, rec, f1
    );
    assert!(failures.is_empty(), "clang_grade_suite failures:\n{}", failures.join("\n"));
}

#[test]
fn joern_cpg11_neo4j_and_flatgraph_schema_compliance() {
    let dir = std::env::temp_dir().join("cpc_joern_schema_test");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src_file = dir.join("sample.cpp");
    std::fs::write(
        &src_file,
        r#"
struct Base { virtual int run(int x) { return x + 1; } };
struct Impl : public Base { int run(int x) override { return x * 2; } };
int entry(int a) {
    Base* b = new Impl();
    int r = b->run(a);
    delete b;
    return r;
}
"#,
    )
    .unwrap();
    let cmds = vec![CompileCommand {
        directory: dir.clone(),
        file: src_file.clone(),
        arguments: vec!["clang++".into(), "-std=c++17".into()],
    }];
    let shard = FuzzyExtractor::new(&dir, &cmds).extract(&cmds[0], 0).unwrap();
    let slab_path = dir.join("graph.cpgslab");
    merge_and_write_slab_with_extras(&[shard], &[], &[], &slab_path).unwrap();
    let graph = MmapGraph::open(&slab_path).unwrap();

    // 1. Verify Joern CPG 1.1 Neo4j CSV export
    let neo_dir = dir.join("neo4j");
    let tu_files = vec!["sample.cpp".to_string()];
    let stats = export_neo4j_csv_joern_parallel(&graph, &tu_files, &neo_dir).unwrap();
    assert!(stats.num_nodes > 10 && stats.num_edges > 10);

    let nh = std::fs::read_to_string(neo_dir.join("nodes_header.csv")).unwrap();
    assert!(nh.starts_with("id:ID,:LABEL,NAME:string,FULL_NAME:string,CODE:string,TYPE_FULL_NAME:string,FILENAME:string,LINE_NUMBER:int,COLUMN_NUMBER:int,OFFSET:int,OFFSET_END:int,ORDER:int,ARGUMENT_INDEX:int,IS_EXTERNAL:boolean,DISPATCH_TYPE:string"));
    let nd = std::fs::read_to_string(neo_dir.join("nodes_data.csv")).unwrap();
    // A METHOD's FULL_NAME carries its signature.
    assert!(nd.contains(",METHOD,entry,entry:int (int),"));
    assert!(nd.contains(",sample.cpp,"));
    let ed = std::fs::read_to_string(neo_dir.join("edges_data.csv")).unwrap();
    assert!(ed.contains(",AST\n") && ed.contains(",CFG\n"));
    assert!(neo_dir.join("import.sh").exists());
    assert!(neo_dir.join("joern_queries.cql").exists());

    // 2. Verify Joern v4 FlatGraph (.fg) round-trip
    let fg_path = dir.join("graph.fg");
    export_flatgraph_v4(&graph, &fg_path).unwrap();
    let vr = verify_flatgraph_v4(&fg_path).unwrap();
    assert_eq!(vr.total_nodes, graph.num_nodes());

    let _ = std::fs::remove_dir_all(&dir);
}
