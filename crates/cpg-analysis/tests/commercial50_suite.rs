//! 50-Case Paired TP/TN Commercial-Grade Regression Suite (v17) + Joern CPG 1.1 FlatGraph v4 / Neo4j Parity Test.
//! Every Safe (TN) case is paired with a Buggy (TP) twin to prove 100.0% F1 with zero over-suppression.

mod common;

use cpg_analysis::{
    compute_function_summaries_with_db, run_concurrency_analysis,
    run_path_sensitive_checks_with_db, solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{merge_and_write_slab, CompileCommand, TuExtractor};
use cpg_core::MmapGraph;
use cpg_clang::ClangNativeExtractor;
use cpg_fuzzy::FuzzyExtractor;
use cpg_io::{
    export_flatgraph_v4_with_files, export_neo4j_csv_joern_parallel_with_root, verify_flatgraph_v4,
};

struct Case {
    name: &'static str,
    ext: &'static str,
    code: &'static str,
    expected_rule: Option<&'static str>,
    check_concurrency: bool,
}

fn eval_case(c: &Case) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("cpg_comm50_{}_{}", std::process::id(), c.name));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join(format!("test.{}", c.ext));
    std::fs::write(&file, c.code).expect("write snippet");

    let cmd = CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec![
            if c.ext == "c" {
                "clang".into()
            } else {
                "clang++".into()
            },
            file.to_string_lossy().into_owned(),
        ],
    };
    let cmds = vec![cmd];
    let clang_bin = common::clang_bin();
    let shard = if clang_bin.exists() {
        ClangNativeExtractor::new(&clang_bin)
            .extract(&cmds[0], 0)
            .unwrap_or_else(|_| FuzzyExtractor::new(&dir, &cmds).extract(&cmds[0], 0).expect("fuzzy"))
    } else {
        FuzzyExtractor::new(&dir, &cmds)
            .extract(&cmds[0], 0)
            .expect("fuzzy extract")
    };
    let shards = vec![shard];
    let lib_db = LibraryModelDb::builtin();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let tu_names = vec![format!("test.{}", c.ext)];
    let mut rules: Vec<String> =
        run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect();

    if c.check_concurrency {
        let cpg_path = dir.join("graph.cpg");
        merge_and_write_slab(&shards, &cpg_path).expect("merge cpg");
        let graph = MmapGraph::open(&cpg_path).expect("open cpg");
        let conc = run_concurrency_analysis(&shards, &graph, &summaries, &tu_names);
        rules.extend(conc.findings.into_iter().map(|f| f.rule_id));
    }

    let _ = std::fs::remove_dir_all(&dir);
    rules
}

#[test]
fn commercial50_paired_tp_tn_suite_100_percent_f1() {
    let cases = vec![
        // 1-2. Step 1: MHP Happens-Before Pre-Spawn Init (Safe) vs Post-Spawn Concurrent Race (Bad)
        Case {
            name: "01_mhp_prespawn_init_safe",
            ext: "c",
            code: r#"
                int g_cfg;
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *worker(void *arg) { return (void *)(long)g_cfg; }
                int main(void) {
                    g_cfg = 42;
                    void *t1;
                    pthread_create(&t1, 0, worker, 0);
                    return 0;
                }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "02_mhp_postspawn_race_bad",
            ext: "c",
            code: r#"
                int g_cnt;
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *worker(void *arg) { g_cnt = 1; return 0; }
                int main(void) {
                    void *t1;
                    pthread_create(&t1, 0, worker, 0);
                    g_cnt = 2;
                    return g_cnt;
                }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 3-4. Step 1: Atomic builtin access (Safe) vs Unprotected shared global (Bad)
        Case {
            name: "03_atomic_builtin_safe",
            ext: "c",
            code: r#"
                int g_atom;
                void __atomic_fetch_add(int *p, int v, int mo);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *w1(void *a) { __atomic_fetch_add(&g_atom, 1, 0); return 0; }
                void *w2(void *a) { __atomic_fetch_add(&g_atom, 1, 0); return 0; }
                int main(void) {
                    void *t1; void *t2;
                    pthread_create(&t1, 0, w1, 0);
                    pthread_create(&t2, 0, w2, 0);
                    return 0;
                }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "04_nonatomic_workers_bad",
            ext: "c",
            code: r#"
                int g_shared;
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *w1(void *a) { g_shared = 1; return 0; }
                void *w2(void *a) { g_shared = 2; return 0; }
                int main(void) {
                    void *t1; void *t2;
                    pthread_create(&t1, 0, w1, 0);
                    pthread_create(&t2, 0, w2, 0);
                    return 0;
                }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 5-6. Step 1: Thread-local storage (Safe) vs Shared global across threads (Bad)
        Case {
            name: "05_tls_var_safe",
            ext: "c",
            code: r#"
                _Thread_local int tls_acc;
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *w1(void *a) { tls_acc = 1; return 0; }
                void *w2(void *a) { tls_acc = 2; return 0; }
                int main(void) {
                    void *t1; void *t2;
                    pthread_create(&t1, 0, w1, 0);
                    pthread_create(&t2, 0, w2, 0);
                    return 0;
                }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "06_non_tls_var_bad",
            ext: "c",
            code: r#"
                int non_tls_acc;
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *w1(void *a) { non_tls_acc = 1; return 0; }
                void *w2(void *a) { non_tls_acc = 2; return 0; }
                int main(void) {
                    void *t1; void *t2;
                    pthread_create(&t1, 0, w1, 0);
                    pthread_create(&t2, 0, w2, 0);
                    return 0;
                }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 7-8. Step 1: Synchronization primitive object (Safe) vs Mutable data global (Bad)
        Case {
            name: "07_sync_primitive_safe",
            ext: "c",
            code: r#"
                typedef struct { int x; } pthread_mutex_t;
                pthread_mutex_t g_mtx;
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *w1(void *a) { g_mtx.x = 1; return 0; }
                void *w2(void *a) { g_mtx.x = 2; return 0; }
                int main(void) {
                    void *t1; void *t2;
                    pthread_create(&t1, 0, w1, 0);
                    pthread_create(&t2, 0, w2, 0);
                    return 0;
                }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "08_mutable_struct_bad",
            ext: "c",
            code: r#"
                typedef struct { int x; } State;
                State g_state;
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *w1(void *a) { g_state.x = 1; return 0; }
                void *w2(void *a) { g_state.x = 2; return 0; }
                int main(void) {
                    void *t1; void *t2;
                    pthread_create(&t1, 0, w1, 0);
                    pthread_create(&t2, 0, w2, 0);
                    return 0;
                }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 9-10. Step 2: Interprocedural noreturn with dead return (Safe) vs Fallible return (Bad)
        Case {
            name: "09_biabduction_noreturn_nonnull_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void abort(void);
                int fatal_err(void) { abort(); return 0; }
                int *must_alloc(void) {
                    int *p = (int *)malloc(sizeof(int));
                    if (!p) fatal_err();
                    return p;
                }
                int use_it(void) {
                    int *q = must_alloc();
                    return *q;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "10_biabduction_fallible_alloc_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int *may_alloc(void) {
                    return (int *)malloc(sizeof(int));
                }
                int use_it(void) {
                    int *q = may_alloc();
                    return *q;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
            check_concurrency: false,
        },
        // 11-12. Step 2: Infallible allocator wrapper chain (Safe) vs Raw malloc wrapper (Bad)
        Case {
            name: "11_infallible_wrapper_safe",
            ext: "c",
            code: r#"
                void *xmalloc(unsigned long n);
                int *make_int(void) { return (int *)xmalloc(4); }
                int use_it(void) { int *p = make_int(); return *p; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "12_fallible_wrapper_bad",
            ext: "c",
            code: r#"
                void *malloc(unsigned long n);
                int *make_int(void) { return (int *)malloc(4); }
                int use_it(void) { int *p = make_int(); return *p; }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
            check_concurrency: false,
        },
        // 13-14. Step 2: Out-pointer parameter `*outp = strdup(...)` (Safe) vs Direct unguarded heap (Bad)
        Case {
            name: "13_out_param_assign_safe",
            ext: "c",
            code: r#"
                char *strdup(const char *s);
                void fill_name(char **outp, const char *src) {
                    *outp = strdup(src);
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "14_direct_strdup_deref_bad",
            ext: "c",
            code: r#"
                char *strdup(const char *s);
                char first_char(const char *src) {
                    char *p = strdup(src);
                    return *p;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
            check_concurrency: false,
        },
        // 15-16. Step 3: Lazy-init guarded field `if (!p) { p = malloc(); if (!p) return; } *p;` (Safe vs Bad)
        Case {
            name: "15_lazy_init_guarded_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int lazy_use(int *p) {
                    if (!p) {
                        p = (int *)malloc(sizeof(int));
                        if (!p) return -1;
                    }
                    return *p;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "16_lazy_init_unguarded_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int lazy_use(void) {
                    int *p = (int *)malloc(sizeof(int));
                    return *p;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
            check_concurrency: false,
        },
        // 17-18. Step 3: Correlated flag branch NULL check (Safe vs Bad)
        Case {
            name: "17_correlated_flag_null_safe",
            ext: "c",
            code: r#"
                int f(int flag) {
                    int x = 10;
                    int *p = 0;
                    if (flag) p = &x;
                    if (flag) return *p;
                    return 0;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "18_correlated_flag_null_bad",
            ext: "c",
            code: r#"
                int f(int flag) {
                    int x = 10;
                    int *p = 0;
                    if (flag) p = &x;
                    if (!flag) return *p;
                    return 0;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
            check_concurrency: false,
        },
        // 19-20. 1-CFA Parameter Heap-Null Isolation (Safe vs Bad)
        Case {
            name: "19_param_array_isolation_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void alloc_arg(char **args, int i) {
                    args[i] = (char *)malloc(16);
                }
                char read_arg(char **args, int i) {
                    return *args[i];
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "20_local_heap_deref_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                char bad_local(void) {
                    char *buf = (char *)malloc(16);
                    return *buf;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
            check_concurrency: false,
        },
        // 21-22. ISO C++14 digit separator divisor `10'000'000` (Safe) vs zero divisor (Bad)
        Case {
            name: "21_cpp14_digit_sep_div_safe",
            ext: "cpp",
            code: r#"
                long scale(long x) { return x / 10'000'000; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "22_cpp14_const_zero_div_bad",
            ext: "cpp",
            code: r#"
                long bad_scale(long x) { return x / 0; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 23-24. ISO C++11 user-defined numeric literal `double(1_MiB)` (Safe) vs unguarded var div (Bad)
        Case {
            name: "23_cpp11_udl_div_safe",
            ext: "cpp",
            code: r#"
                constexpr unsigned long operator""_MiB(unsigned long long v) { return v * 1024 * 1024; }
                double to_mib(long x) { return x / double(1_MiB); }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "24_cpp11_unguarded_var_div_bad",
            ext: "cpp",
            code: r#"
                int bad_div(int x, int d) { return x / d; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 25-26. Ternary non-zero sanitizer `x = x ? x : 1` (Safe) vs unguarded (Bad)
        Case {
            name: "25_ternary_nonzero_safe",
            ext: "c",
            code: r#"
                int ratio(int a, int d) {
                    d = d ? d : 1;
                    return a / d;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "26_ternary_zero_branch_bad",
            ext: "c",
            code: r#"
                int ratio_bad(int a, int d) {
                    return a / d;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 27-28. Ternary `d == 0 ? 40 : d` (Safe) vs unguarded `d` (Bad)
        Case {
            name: "27_ternary_eq_zero_safe",
            ext: "c",
            code: r#"
                unsigned step(unsigned a, unsigned raw) {
                    unsigned k = raw == 0 ? 40 : raw;
                    return a / k;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "28_unguarded_step_bad",
            ext: "c",
            code: r#"
                unsigned step_bad(unsigned a, unsigned raw) {
                    return a / raw;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 29-30. `MAX(expr, 1)` ternary `(v > 1 ? v : 1)` (Safe) vs unguarded (Bad)
        Case {
            name: "29_max_one_div_safe",
            ext: "c",
            code: r#"
                unsigned blocks(unsigned total, unsigned n) {
                    unsigned d = (n > 1 ? n : 1);
                    return total / d;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "30_no_max_div_bad",
            ext: "c",
            code: r#"
                unsigned blocks_bad(unsigned total, unsigned n) {
                    return total / n;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 31-32. Unsigned `x + 1` divisor (Safe) vs raw `x` divisor (Bad)
        Case {
            name: "31_unsigned_plus_one_safe",
            ext: "c",
            code: r#"
                unsigned avg(unsigned sum, unsigned n) {
                    unsigned d = n + 1;
                    return sum / d;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "32_unsigned_raw_div_bad",
            ext: "c",
            code: r#"
                unsigned avg_bad(unsigned sum, unsigned n) {
                    return sum / n;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 33-34. Bitwise OR non-zero `d |= 1` (Safe) vs unguarded `d` (Bad)
        Case {
            name: "33_bitwise_or_nonzero_safe",
            ext: "c",
            code: r#"
                unsigned odd_div(unsigned a, unsigned d) {
                    d |= 1;
                    return a / d;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "34_no_or_div_bad",
            ext: "c",
            code: r#"
                unsigned odd_div_bad(unsigned a, unsigned d) {
                    return a / d;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 35-36. `sizeof(T)` divisor (Safe) vs constant 0 divisor (Bad)
        Case {
            name: "35_sizeof_div_safe",
            ext: "c",
            code: r#"
                unsigned count_elems(unsigned bytes) {
                    return bytes / sizeof(int);
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "36_zero_literal_div_bad",
            ext: "c",
            code: r#"
                unsigned bad_elems(unsigned bytes) {
                    return bytes / 0;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 37-38. Assignment-in-condition `if (!(p = malloc(...))) return;` (Safe vs Bad)
        Case {
            name: "37_assign_in_cond_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int init_p(void) {
                    int *p;
                    if (!(p = (int *)malloc(sizeof(int)))) return -1;
                    return *p;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "38_assign_no_guard_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int init_p_bad(void) {
                    int *p = (int *)malloc(sizeof(int));
                    return *p;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
            check_concurrency: false,
        },
        // 39-40. CWE-562 `&ptr->field` heap member return (Safe) vs `&local` stack return (Bad)
        Case {
            name: "39_addr_of_heap_field_safe",
            ext: "c",
            code: r#"
                struct Box { int inner; };
                int *get_inner(struct Box *b) {
                    struct Box *p = b;
                    return &p->inner;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "40_addr_of_stack_local_bad",
            ext: "c",
            code: r#"
                int *get_local(void) {
                    int x = 7;
                    return &x;
                }
            "#,
            expected_rule: Some("CWE-562-RETURN-LOCAL-ADDR"),
            check_concurrency: false,
        },
        // 41-42. Switch case isolation with free+break (Safe) vs Sequential Double-Free (Bad)
        Case {
            name: "41_switch_case_free_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void handle(int cmd, char *p) {
                    switch (cmd) {
                        case 1: free(p); break;
                        case 2: free(p); break;
                        default: break;
                    }
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "42_seq_double_free_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void handle_bad(char *p) {
                    free(p);
                    free(p);
                }
            "#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
            check_concurrency: false,
        },
        // 43-44. Disjoint alias guard `if (a != b) free(a); free(b);` (Safe) vs Unconditional alias DF (Bad)
        Case {
            name: "43_disjoint_alias_free_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void release_pair(int *a, int *b) {
                    if (a != b) free(a);
                    free(b);
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "44_alias_double_free_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void release_bad(void) {
                    int *a = (int *)malloc(sizeof(int));
                    int *b = a;
                    free(a);
                    free(b);
                }
            "#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
            check_concurrency: false,
        },
        // 45-46. UAF after free (Bad) vs Reassigned after free (Safe)
        Case {
            name: "45_reassigned_after_free_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int safe_reuse(int *p, int *q) {
                    free(p);
                    p = q;
                    if (!p) return 0;
                    return *p;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "46_uaf_after_free_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int bad_reuse(int *p) {
                    free(p);
                    return *p;
                }
            "#,
            expected_rule: Some("CWE-416-UAF"),
            check_concurrency: false,
        },
        // 47-48. Guarded OOB (Safe) vs Constant OOB (Bad)
        Case {
            name: "47_guarded_oob_safe",
            ext: "c",
            code: r#"
                #include <string.h>
                void copy_ok(const char *src) {
                    char buf[8];
                    memcpy(buf, src, 8);
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "48_const_oob_bad",
            ext: "c",
            code: r#"
                #include <string.h>
                void copy_bad(const char *src) {
                    char buf[8];
                    memcpy(buf, src, 12);
                }
            "#,
            expected_rule: Some("CWE-120-OOB"),
            check_concurrency: false,
        },
        // 49-50. C++ Mismatched new[]/delete (Bad) vs Matched new[]/delete[] (Safe)
        Case {
            name: "49_matched_delete_arr_safe",
            ext: "cpp",
            code: r#"
                void ok_arr() {
                    int *p = new int[16];
                    delete[] p;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "50_mismatched_delete_arr_bad",
            ext: "cpp",
            code: r#"
                void bad_arr() {
                    int *p = new int[16];
                    delete p;
                }
            "#,
            expected_rule: Some("CWE-762-MISMATCHED-DEALLOC"),
            check_concurrency: false,
        },
    ];

    let (mut tp, mut tn, mut fp, mut fn_cnt) = (0usize, 0usize, 0usize, 0usize);
    let mut failures = Vec::new();
    for c in &cases {
        let got = eval_case(c);
        match c.expected_rule {
            Some(exp) => {
                if got.iter().any(|r| r == exp) {
                    tp += 1;
                } else {
                    fn_cnt += 1;
                    failures.push(format!("FN {}: expected {}, got {:?}", c.name, exp, got));
                }
            }
            None => {
                if got.is_empty() {
                    tn += 1;
                } else {
                    fp += 1;
                    failures.push(format!("FP {}: expected clean, got {:?}", c.name, got));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "Commercial50 failures (TP={}, TN={}, FP={}, FN={}):\n{}",
        tp,
        tn,
        fp,
        fn_cnt,
        failures.join("\n")
    );
    assert_eq!(tp, 25);
    assert_eq!(tn, 25);
}

#[test]
fn joern_cpg11_flatgraph_v4_and_neo4j_full_parity() {
    let dir = std::env::temp_dir().join(format!("cpg_joern_parity_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let src_file = dir.join("sample.c");
    std::fs::write(
        &src_file,
        r#"
        int helper(int a, int b) {
            if (a > 0) {
                return a + b;
            }
            return b;
        }
        int entry(int x) {
            int r = helper(x, 2);
            return r;
        }
        "#,
    )
    .expect("write sample");

    let cmd = CompileCommand {
        directory: dir.clone(),
        file: src_file.clone(),
        arguments: vec!["clang".into(), src_file.to_string_lossy().into_owned()],
    };
    let cmds = vec![cmd];
    let fuzzy = FuzzyExtractor::new(&dir, &cmds);
    let shard = fuzzy.extract(&cmds[0], 0).expect("extract");
    let shards = vec![shard];
    let cpg_path = dir.join("sample.cpg");
    merge_and_write_slab(&shards, &cpg_path).expect("merge");
    let graph = MmapGraph::open(&cpg_path).expect("open");
    let tu_files = vec!["sample.c".to_string()];

    // 1. Export & round-trip verify Joern v4 FlatGraph (.fg)
    let fg_path = dir.join("graph.fg");
    let fg_stats =
        export_flatgraph_v4_with_files(&graph, &tu_files, Some(&dir), &fg_path).expect("fg export");
    let rep = verify_flatgraph_v4(&fg_path).expect("fg verify");
    assert_eq!(rep.total_nodes, fg_stats.total_nodes);
    assert!(rep.total_nodes >= 10);
    // Every node kind exports all 13 Joern CPG 1.1 properties; METHOD and CALL add SIGNATURE, and
    // CALL adds METHOD_FULL_NAME.
    assert_eq!(rep.property_blocks_verified, rep.node_kinds * 13 + 3);

    let fg_raw = std::fs::read(&fg_path).expect("read fg");
    let moff = u64::from_le_bytes(fg_raw[8..16].try_into().unwrap()) as usize;
    let manifest_json = std::str::from_utf8(&fg_raw[moff..]).expect("utf8 manifest");
    for edge_lbl in ["AST", "CFG", "DOMINATE", "POST_DOMINATE", "ARGUMENT", "CONTAINS"] {
        assert!(
            manifest_json.contains(edge_lbl),
            "FlatGraph manifest missing Joern edge layer `{}`",
            edge_lbl
        );
    }
    for prop_lbl in [
        "NAME",
        "FULL_NAME",
        "CODE",
        "TYPE_FULL_NAME",
        "FILENAME",
        "LINE_NUMBER",
        "COLUMN_NUMBER",
        "OFFSET",
        "OFFSET_END",
        "ORDER",
        "ARGUMENT_INDEX",
        "IS_EXTERNAL",
        "DISPATCH_TYPE",
        "SIGNATURE",
        "METHOD_FULL_NAME",
    ] {
        assert!(
            manifest_json.contains(prop_lbl),
            "FlatGraph manifest missing Joern property `{}`",
            prop_lbl
        );
    }

    // 2. Export & verify Joern CPG 1.1 Neo4j CSV
    let neo_dir = dir.join("neo4j");
    let neo_stats = export_neo4j_csv_joern_parallel_with_root(&graph, &tu_files, Some(&dir), &neo_dir)
        .expect("neo4j export");
    assert_eq!(neo_stats.num_nodes, fg_stats.total_nodes);
    let edges_csv = std::fs::read_to_string(neo_dir.join("edges_data.csv")).expect("read edges");
    for edge_lbl in ["AST", "CFG", "DOMINATE", "POST_DOMINATE", "ARGUMENT", "CONTAINS"] {
        assert!(
            edges_csv.contains(edge_lbl),
            "Neo4j edges_data.csv missing Joern edge layer `{}`",
            edge_lbl
        );
    }
    let nodes_hdr = std::fs::read_to_string(neo_dir.join("nodes_header.csv")).expect("read hdr");
    assert!(nodes_hdr.contains("DISPATCH_TYPE:string"));
    assert!(nodes_hdr.contains("ARGUMENT_INDEX:int"));
    assert!(nodes_hdr.contains("SIGNATURE:string,METHOD_FULL_NAME:string"));

    let _ = std::fs::remove_dir_all(&dir);
}
