//! 20-Case Paired Modern C++ (C++11/17/20) Extreme Recall & Precision Benchmark Suite.
//! Tests 10 vulnerable C++ patterns (TP) paired with 10 safe/fixed counterparts (TN):
//! 1. `throw` early-exit NULL guard propagation
//! 2. Exception-path UAF (`try { delete p; throw 1; } catch (...) { *p = 1; }`)
//! 3. `new[]` + scalar `delete` Mismatched Deallocation (`CWE-762`)
//! 4. Scalar `new` + `delete[]` Mismatched Deallocation (`CWE-762`)
//! 5. `delete` UAF vs Z3 correlated-branch safe `delete`
//! 6. `std::move` Use-After-Move on `std::unique_ptr` (`CWE-416-UAM`) vs `.reset(new ...)`
//! 7. `dynamic_cast<Derived*>` unguarded dereference (`CWE-476`) vs NULL-guarded
//! 8. 1-CFA Interprocedural `deref_params` with `nullptr` (`CWE-476`) vs `&local`
//! 9. `std::lock_guard` AB-BA Deadlock (`CWE-833`) vs deadlock-free `std::scoped_lock(m1, m2)`
//! 10. `std::thread` MHP Data Race (`CWE-362`) vs `std::atomic<int>` synchronized access

use cpg_analysis::{
    compute_function_summaries_with_db, run_concurrency_analysis,
    run_path_sensitive_checks_with_db, solve_andersen_points_to, AnalysisConfig,
    ConcurrencyReport, PathCheckReport,
};
use cpg_builder::{merge_and_write_slab_with_extras, CompileCommand, TuExtractor};
use cpg_core::MmapGraph;
use cpg_fuzzy::FuzzyExtractor;
use std::sync::atomic::{AtomicU64, Ordering};

static CPP_COUNTER: AtomicU64 = AtomicU64::new(1);

fn analyze_cpp_source(name: &str, code: &str) -> (PathCheckReport, ConcurrencyReport) {
    let id = CPP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cpc_cpp_suite_{}_{}", name, id));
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
    let tu_names = vec![format!("{}.cpp", name)];

    let cfg = AnalysisConfig::default();
    let lib_db = cfg.build_library_db();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let path_rep =
        run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names);

    let slab = dir.join("graph.cpgslab");
    merge_and_write_slab_with_extras(&shards, &[], &[], &slab).expect("slab");
    let graph = MmapGraph::open(&slab).expect("mmap");
    let conc_rep = run_concurrency_analysis(&shards, &graph, &summaries, &tu_names);

    let _ = std::fs::remove_dir_all(&dir);
    (path_rep, conc_rep)
}

#[test]
fn cpp_20_case_extreme_recall_and_precision_benchmark() {
    struct Case {
        name: &'static str,
        expect_bug: bool,
        rule_prefix: &'static str,
        is_concurrency: bool,
        code: &'static str,
    }

    let cases = vec![
        // Pair 1: `throw` early-exit NULL guard
        Case {
            name: "cpp1_throw_guard_vuln",
            expect_bug: true,
            rule_prefix: "CWE-476",
            is_concurrency: false,
            code: r#"
                #include <cstdlib>
                void log_err(int x);
                int f() {
                    int *p = (int *)malloc(sizeof(int));
                    if (!p) log_err(1);
                    return *p;
                }
            "#,
        },
        Case {
            name: "cpp1_throw_guard_safe",
            expect_bug: false,
            rule_prefix: "CWE-476",
            is_concurrency: false,
            code: r#"
                #include <cstdlib>
                int f() {
                    int *p = (int *)malloc(sizeof(int));
                    if (!p) throw 1;
                    return *p;
                }
            "#,
        },
        // Pair 2: Exception-path UAF (`try { delete p; throw 1; } catch (...) { *p = 1; }`)
        Case {
            name: "cpp2_exc_uaf_vuln",
            expect_bug: true,
            rule_prefix: "CWE-416",
            is_concurrency: false,
            code: r#"
                void f(int *p) {
                    try {
                        delete p;
                        throw 1;
                    } catch (...) {
                        *p = 99;
                    }
                }
            "#,
        },
        Case {
            name: "cpp2_exc_uaf_safe",
            expect_bug: false,
            rule_prefix: "CWE-416",
            is_concurrency: false,
            code: r#"
                void f(int *p) {
                    try {
                        delete p;
                        p = new int(0);
                        throw 1;
                    } catch (...) {
                        *p = 99;
                    }
                }
            "#,
        },
        // Pair 3: `new[]` + scalar `delete` mismatch (CWE-762)
        Case {
            name: "cpp3_new_arr_del_vuln",
            expect_bug: true,
            rule_prefix: "CWE-762",
            is_concurrency: false,
            code: r#"
                void f() {
                    int *arr = new int[16];
                    delete arr;
                }
            "#,
        },
        Case {
            name: "cpp3_new_arr_del_safe",
            expect_bug: false,
            rule_prefix: "CWE-762",
            is_concurrency: false,
            code: r#"
                void f() {
                    int *arr = new int[16];
                    delete[] arr;
                }
            "#,
        },
        // Pair 4: Scalar `new` + `delete[]` mismatch (CWE-762)
        Case {
            name: "cpp4_new_scalar_delarr_vuln",
            expect_bug: true,
            rule_prefix: "CWE-762",
            is_concurrency: false,
            code: r#"
                void f() {
                    int *p = new int(42);
                    delete[] p;
                }
            "#,
        },
        Case {
            name: "cpp4_new_scalar_delarr_safe",
            expect_bug: false,
            rule_prefix: "CWE-762",
            is_concurrency: false,
            code: r#"
                void f() {
                    int *p = new int(42);
                    delete p;
                }
            "#,
        },
        // Pair 5: `delete` UAF vs Z3 correlated-branch safe `delete`
        Case {
            name: "cpp5_del_uaf_vuln",
            expect_bug: true,
            rule_prefix: "CWE-416",
            is_concurrency: false,
            code: r#"
                void f(int *p, int flag) {
                    if (flag != 0) {
                        delete p;
                    }
                    if (flag != 0) {
                        *p = 7;
                    }
                }
            "#,
        },
        Case {
            name: "cpp5_del_uaf_safe",
            expect_bug: false,
            rule_prefix: "CWE-416",
            is_concurrency: false,
            code: r#"
                void f(int *p, int flag) {
                    if (flag != 0) {
                        delete p;
                    }
                    if (flag == 0) {
                        *p = 7;
                    }
                }
            "#,
        },
        // Pair 6: `std::move` Use-After-Move on `std::unique_ptr` (CWE-416-UAM)
        Case {
            name: "cpp6_uam_vuln",
            expect_bug: true,
            rule_prefix: "CWE-416-UAM",
            is_concurrency: false,
            code: r#"
                #include <memory>
                #include <utility>
                struct Node { int val; };
                void consume(std::unique_ptr<Node> q);
                int f(std::unique_ptr<Node> p) {
                    consume(std::move(p));
                    return p->val;
                }
            "#,
        },
        Case {
            name: "cpp6_uam_safe",
            expect_bug: false,
            rule_prefix: "CWE-416-UAM",
            is_concurrency: false,
            code: r#"
                #include <memory>
                #include <utility>
                struct Node { int val; };
                void consume(std::unique_ptr<Node> q);
                int f(std::unique_ptr<Node> p) {
                    consume(std::move(p));
                    p.reset(new Node());
                    return p->val;
                }
            "#,
        },
        // Pair 7: `dynamic_cast<Derived*>` NullDeref (CWE-476)
        Case {
            name: "cpp7_dyncast_vuln",
            expect_bug: true,
            rule_prefix: "CWE-476",
            is_concurrency: false,
            code: r#"
                struct Base { virtual ~Base() {} };
                struct Derived : Base { int x; };
                int f(Base *b) {
                    Derived *d = dynamic_cast<Derived*>(b);
                    return d->x;
                }
            "#,
        },
        Case {
            name: "cpp7_dyncast_safe",
            expect_bug: false,
            rule_prefix: "CWE-476",
            is_concurrency: false,
            code: r#"
                struct Base { virtual ~Base() {} };
                struct Derived : Base { int x; };
                int f(Base *b) {
                    Derived *d = dynamic_cast<Derived*>(b);
                    if (d != nullptr) {
                        return d->x;
                    }
                    return 0;
                }
            "#,
        },
        // Pair 8: 1-CFA Interprocedural `deref_params` with `nullptr`
        Case {
            name: "cpp8_1cfa_null_vuln",
            expect_bug: true,
            rule_prefix: "CWE-476",
            is_concurrency: false,
            code: r#"
                static void write_val(int *out) {
                    *out = 10;
                }
                void bad_caller() {
                    write_val(nullptr);
                }
            "#,
        },
        Case {
            name: "cpp8_1cfa_null_safe",
            expect_bug: false,
            rule_prefix: "CWE-476",
            is_concurrency: false,
            code: r#"
                static void write_val(int *out) {
                    *out = 10;
                }
                void good_caller() {
                    int x = 0;
                    write_val(&x);
                }
            "#,
        },
        // Pair 9: C++ `std::lock_guard` AB-BA Deadlock vs deadlock-free `std::scoped_lock`
        Case {
            name: "cpp9_deadlock_vuln",
            expect_bug: true,
            rule_prefix: "CWE-833",
            is_concurrency: true,
            code: r#"
                #include <mutex>
                std::mutex m1, m2;
                void worker_a() {
                    std::lock_guard<std::mutex> l1(m1);
                    std::lock_guard<std::mutex> l2(m2);
                }
                void worker_b() {
                    std::lock_guard<std::mutex> l2(m2);
                    std::lock_guard<std::mutex> l1(m1);
                }
            "#,
        },
        Case {
            name: "cpp9_deadlock_safe_scoped_lock",
            expect_bug: false,
            rule_prefix: "CWE-833",
            is_concurrency: true,
            code: r#"
                #include <mutex>
                std::mutex m1, m2;
                void worker_a() {
                    std::scoped_lock lk(m1, m2);
                }
                void worker_b() {
                    std::scoped_lock lk(m2, m1);
                }
            "#,
        },
        // Pair 10: `std::thread` MHP Data Race vs `std::atomic<int>`
        Case {
            name: "cpp10_mhp_race_vuln",
            expect_bug: true,
            rule_prefix: "CWE-362",
            is_concurrency: true,
            code: r#"
                #include <thread>
                int shared_counter = 0;
                void writer_a() {
                    shared_counter = 1;
                }
                void writer_b() {
                    shared_counter = 2;
                }
                int main() {
                    std::thread t1(writer_a);
                    std::thread t2(writer_b);
                    return 0;
                }
            "#,
        },
        Case {
            name: "cpp10_mhp_race_safe_atomic",
            expect_bug: false,
            rule_prefix: "CWE-362",
            is_concurrency: true,
            code: r#"
                #include <thread>
                #include <atomic>
                std::atomic<int> shared_counter;
                void writer_a() {
                    shared_counter.store(1);
                }
                void writer_b() {
                    shared_counter.store(2);
                }
                int main() {
                    std::thread t1(writer_a);
                    std::thread t2(writer_b);
                    return 0;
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
        let (path_rep, conc_rep) = analyze_cpp_source(c.name, c.code);
        let findings = if c.is_concurrency {
            &conc_rep.findings
        } else {
            &path_rep.findings
        };
        let matched = findings.iter().any(|f| f.rule_id.starts_with(c.rule_prefix));
        match (c.expect_bug, matched) {
            (true, true) => tp += 1,
            (true, false) => {
                fn_cnt += 1;
                failures.push(format!("FN on {} (expected {}, got {:?})", c.name, c.rule_prefix, findings));
            }
            (false, false) => tn += 1,
            (false, true) => {
                fp += 1;
                failures.push(format!("FP on {} (unexpected {}, got {:?})", c.name, c.rule_prefix, findings));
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
        "[C++ Extreme-20 Benchmark] TP={} FP={} TN={} FN={} | Precision={:.1}% Recall={:.1}% F1={:.1}%",
        tp, fp, tn, fn_cnt, precision * 100.0, recall * 100.0, f1 * 100.0
    );
    assert!(
        failures.is_empty(),
        "C++ Extreme-20 benchmark failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
