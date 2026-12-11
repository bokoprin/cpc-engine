//! 16-Case Paired C++ Extreme Final Benchmark (`cpp_final_suite.rs`).
//! Validates Cross-TU CHA+RTA virtual dispatch summaries, C++ template summary propagation,
//! cross-function & out-param heap ownership transfer (CWE-762), separation-logic stack-address
//! escape (CWE-562), and Z3 linear variable copy-equality propagation.
//! Every rule is tested as a strict (Vulnerable, Safe) pair.

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_fuzzy::FuzzyExtractor;
use std::sync::atomic::{AtomicU64, Ordering};

static FIN_COUNTER: AtomicU64 = AtomicU64::new(1);

struct FinalCase {
    name: &'static str,
    expect_rule: Option<&'static str>, // Some(rule_prefix) for TP, None for TN
    code: &'static str,
}

fn run_cpp_case(name: &str, code: &str) -> Vec<String> {
    let id = FIN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cpc_cpp_fin_{}_{}", name, id));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join(format!("{}.cpp", name));
    std::fs::write(&file, code).expect("write cpp source");

    let cmds = vec![CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec!["clang++".into(), "-std=c++17".into(), format!("-I{}", dir.display())],
    }];
    let fuzzy = FuzzyExtractor::new(&dir, &cmds);
    let shard = fuzzy.extract(&cmds[0], 0).expect("fuzzy extract");
    let shards = vec![shard];
    let lib_db = LibraryModelDb::builtin();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let tu_files = vec![format!("{}.cpp", name)];
    let path_rep = run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_files);
    let _ = std::fs::remove_dir_all(&dir);
    path_rep
        .findings
        .into_iter()
        .map(|f| f.rule_id)
        .collect()
}

#[test]
fn cpp_final_16_case_paired_benchmark() {
    let cases = vec![
        // 1. CHA+RTA Virtual Dispatch UAF (Bad vs Safe)
        FinalCase {
            name: "fin1_rta_virt_uaf_bad",
            expect_rule: Some("CWE-416-UAF"),
            code: r#"
struct Node { int v; };
struct Handler {
    virtual void release(Node* p) = 0;
};
struct FreeHandler : public Handler {
    void release(Node* p) override { delete p; }
};
struct NoopHandler : public Handler {
    void release(Node* p) override { (void)p; }
};
int test_rta_bad() {
    Node* p = new Node();
    Handler* h = new FreeHandler();
    h->release(p);
    return p->v;
}
"#,
        },
        FinalCase {
            name: "fin1_rta_virt_uaf_safe",
            expect_rule: None,
            code: r#"
struct Node { int v; };
struct Handler {
    virtual void release(Node* p) = 0;
};
struct FreeHandler : public Handler {
    void release(Node* p) override { delete p; }
};
struct NoopHandler : public Handler {
    void release(Node* p) override { (void)p; }
};
int test_rta_safe() {
    Node* p = new Node();
    Handler* h = new NoopHandler();
    h->release(p);
    int v = p->v;
    delete p;
    return v;
}
"#,
        },
        // 2. CHA+RTA Virtual Dispatch 1-CFA NullDeref (Bad vs Safe)
        FinalCase {
            name: "fin2_rta_virt_null_bad",
            expect_rule: Some("CWE-476-NULL-DEREF"),
            code: r#"
struct Item { int x; };
struct Visitor {
    virtual int visit(Item* it) = 0;
};
struct DirectVisitor : public Visitor {
    int visit(Item* it) override { return it->x; }
};
int test_virt_null_bad() {
    Visitor* v = new DirectVisitor();
    return v->visit(nullptr);
}
"#,
        },
        FinalCase {
            name: "fin2_rta_virt_null_safe",
            expect_rule: None,
            code: r#"
struct Item { int x; };
struct Visitor {
    virtual int visit(Item* it) = 0;
};
struct CheckedVisitor : public Visitor {
    int visit(Item* it) override {
        if (!it) return 0;
        return it->x;
    }
};
int test_virt_null_safe() {
    Visitor* v = new CheckedVisitor();
    return v->visit(nullptr);
}
"#,
        },
        // 3. Template Function Summary UAF (Bad vs Safe)
        FinalCase {
            name: "fin3_template_uaf_bad",
            expect_rule: Some("CWE-416-UAF"),
            code: r#"
struct Box { int val; };
template<typename T>
void destroy_obj(T* p) {
    delete p;
}
int test_tpl_uaf_bad() {
    Box* b = new Box();
    destroy_obj<Box>(b);
    return b->val;
}
"#,
        },
        FinalCase {
            name: "fin3_template_uaf_safe",
            expect_rule: None,
            code: r#"
struct Box { int val; };
template<typename T>
void destroy_obj(T* p) {
    delete p;
}
int test_tpl_uaf_safe() {
    Box* b = new Box();
    int v = b->val;
    destroy_obj<Box>(b);
    b = nullptr;
    return v;
}
"#,
        },
        // 4. Template Function Cross-Boundary Mismatched Dealloc (Bad vs Safe)
        FinalCase {
            name: "fin4_template_mismatch_bad",
            expect_rule: Some("CWE-762-MISMATCHED-DEALLOC"),
            code: r#"
template<typename T>
void free_scalar(T* p) {
    delete p;
}
void test_tpl_mismatch_bad(int n) {
    int* arr = new int[n];
    free_scalar<int>(arr);
}
"#,
        },
        FinalCase {
            name: "fin4_template_mismatch_safe",
            expect_rule: None,
            code: r#"
template<typename T>
void free_array(T* p) {
    delete[] p;
}
void test_tpl_mismatch_safe(int n) {
    int* arr = new int[n];
    free_array<int>(arr);
}
"#,
        },
        // 5. Cross-Function Factory Return Alloc-Kind Mismatch (Bad vs Safe)
        FinalCase {
            name: "fin5_factory_mismatch_bad",
            expect_rule: Some("CWE-762-MISMATCHED-DEALLOC"),
            code: r#"
int* make_ints(int n) {
    int* buf = new int[n];
    return buf;
}
void test_factory_bad(int n) {
    int* p = make_ints(n);
    delete p;
}
"#,
        },
        FinalCase {
            name: "fin5_factory_mismatch_safe",
            expect_rule: None,
            code: r#"
int* make_ints(int n) {
    int* buf = new int[n];
    return buf;
}
void test_factory_safe(int n) {
    int* p = make_ints(n);
    delete[] p;
}
"#,
        },
        // 6. Out-Param Heap Ownership Transfer Mismatch (Bad vs Safe)
        FinalCase {
            name: "fin6_outparam_mismatch_bad",
            expect_rule: Some("CWE-762-MISMATCHED-DEALLOC"),
            code: r#"
void alloc_arr(int** out, int n) {
    *out = new int[n];
}
void test_outparam_bad(int n) {
    int* p = nullptr;
    alloc_arr(&p, n);
    delete p;
}
"#,
        },
        FinalCase {
            name: "fin6_outparam_mismatch_safe",
            expect_rule: None,
            code: r#"
void alloc_arr(int** out, int n) {
    *out = new int[n];
}
void test_outparam_safe(int n) {
    int* p = nullptr;
    alloc_arr(&p, n);
    delete[] p;
}
"#,
        },
        // 7. Separation-Logic Stack Escape: CWE-562-RETURN-LOCAL-ADDR (Scalar & Array, Bad vs Safe)
        FinalCase {
            name: "fin7_stack_escape_scalar_bad",
            expect_rule: Some("CWE-562-RETURN-LOCAL-ADDR"),
            code: r#"
int* bad_local_addr() {
    int x = 42;
    return &x;
}
"#,
        },
        FinalCase {
            name: "fin7_stack_escape_static_safe",
            expect_rule: None,
            code: r#"
int* safe_static_addr() {
    static int x = 42;
    return &x;
}
"#,
        },
        // 8. Z3 Linear Copy-Equality Correlated Branch (Bad vs Safe)
        FinalCase {
            name: "fin8_z3_copy_eq_div0_bad",
            expect_rule: Some("CWE-369-DIV-ZERO"),
            code: r#"
int bad_copy_div(int a, int n) {
    int d = n;
    if (d == 0) {
        return a / n;
    }
    return 0;
}
"#,
        },
        FinalCase {
            name: "fin8_z3_copy_eq_div0_safe",
            expect_rule: None,
            code: r#"
int safe_copy_div(int a, int n) {
    int d = n;
    if (d > 0) {
        return a / n;
    }
    return 0;
}
"#,
        },
    ];

    let mut tp = 0usize;
    let mut fp = 0usize;
    let mut tn = 0usize;
    let mut fn_cnt = 0usize;
    let mut failures: Vec<String> = Vec::new();

    for c in &cases {
        let got = run_cpp_case(c.name, c.code);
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
        "[cpp_final_suite] TP={} FP={} TN={} FN={} | Precision={:.1}% Recall={:.1}% F1={:.1}%",
        tp, fp, tn, fn_cnt, prec, rec, f1
    );
    assert!(
        failures.is_empty(),
        "cpp_final_suite failures:\n{}",
        failures.join("\n")
    );
}
