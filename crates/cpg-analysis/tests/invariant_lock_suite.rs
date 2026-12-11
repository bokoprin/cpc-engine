//! 40-Case Paired TP/TN Commercial-Grade Suite (v18):
//! - 20 cases (10 TP + 10 TN): Whole-Program Struct/Class Field & Global Variable Invariant Inference
//! - 20 cases (10 TP + 10 TN): Automatic Custom Lock Wrapper, Atomic CAS Spinlock, C++ RAII Lock Guard & Task ABI

use cpg_analysis::{
    compute_function_summaries_with_db, run_concurrency_analysis,
    run_path_sensitive_checks_with_db, solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{merge_and_write_slab, CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;
use cpg_core::MmapGraph;
use cpg_fuzzy::FuzzyExtractor;

struct Case {
    name: &'static str,
    ext: &'static str,
    code: &'static str,
    expected_rule: Option<&'static str>,
    check_concurrency: bool,
}

fn eval_case(c: &Case) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("cpg_invlock_{}_{}", std::process::id(), c.name));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    let file = dir.join(format!("test.{}", c.ext));
    std::fs::write(&file, c.code).expect("write");

    let cmd = CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec![
            if c.ext == "c" { "clang".into() } else { "clang++".into() },
            file.to_string_lossy().into_owned(),
        ],
    };
    let cmds = vec![cmd];
    let clang_bin = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tools/cpg-clang-extract/cpg-clang-extract");
    let shard = if clang_bin.exists() {
        ClangNativeExtractor::new(&clang_bin)
            .extract(&cmds[0], 0)
            .unwrap_or_else(|_| FuzzyExtractor::new(&dir, &cmds).extract(&cmds[0], 0).expect("fuzzy"))
    } else {
        FuzzyExtractor::new(&dir, &cmds).extract(&cmds[0], 0).expect("fuzzy")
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
        merge_and_write_slab(&shards, &cpg_path).expect("merge");
        let graph = MmapGraph::open(&cpg_path).expect("open");
        let conc = run_concurrency_analysis(&shards, &graph, &summaries, &tu_names);
        rules.extend(conc.findings.into_iter().map(|f| f.rule_id));
    }

    let _ = std::fs::remove_dir_all(&dir);
    rules
}

#[test]
fn invariant_and_custom_lock_40_paired_suite_100_percent_f1() {
    let cases = vec![
        // ================= PHASE A: STRUCT FIELD & GLOBAL INVARIANTS (1-20) =================
        // 1-2. Global variable initialized via POSIX getpagesize() (Safe) vs unguarded global (Bad)
        Case {
            name: "01_global_pagesize_inv_safe",
            ext: "c",
            code: r#"
                int getpagesize(void);
                static int g_pgsz;
                void os_init(void) { g_pgsz = getpagesize(); }
                int pages(int n) { return n / g_pgsz; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "02_global_unguarded_inv_bad",
            ext: "c",
            code: r#"
                static int g_div;
                void set_div(int v) { g_div = v; }
                int calc(int n) { return n / g_div; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 3-4. Struct field guarded on all writes (Safe) vs unguarded write (Bad)
        Case {
            name: "03_struct_field_guarded_inv_safe",
            ext: "c",
            code: r#"
                struct Cfg { int stride; };
                int cfg_init(struct Cfg *c, int s) {
                    if (s <= 0) return -1;
                    c->stride = s;
                    return 0;
                }
                int compute(struct Cfg *c, int x) { return x / c->stride; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "04_struct_field_unguarded_inv_bad",
            ext: "c",
            code: r#"
                struct Cfg { int stride; };
                void cfg_set(struct Cfg *c, int s) { c->stride = s; }
                int compute(struct Cfg *c, int x) { return x / c->stride; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 5-6. Co-inductive self-copy `a->mtu = b->mtu` + base `1200` (Safe) vs zero reset kills invariant (Bad)
        Case {
            name: "05_coinductive_self_copy_inv_safe",
            ext: "c",
            code: r#"
                struct Path { unsigned mtu; };
                void path_init(struct Path *p) { p->mtu = 1200; }
                void path_clone(struct Path *dst, struct Path *src) { dst->mtu = src->mtu; }
                unsigned pkts(struct Path *p, unsigned bytes) { return bytes / p->mtu; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "06_struct_zero_reset_kills_inv_bad",
            ext: "c",
            code: r#"
                struct Path { unsigned mtu; };
                void path_init(struct Path *p) { p->mtu = 1200; }
                void path_reset(struct Path *p) { p->mtu = 0; }
                unsigned pkts(struct Path *p, unsigned bytes) { return bytes / p->mtu; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 7-8. Cross-struct transitive copy `cg->mtu = path->mtu` (Safe) vs unguarded source (Bad)
        Case {
            name: "07_cross_struct_copy_inv_safe",
            ext: "c",
            code: r#"
                struct Path { unsigned mtu; };
                struct Cong { unsigned mtu; };
                void init_p(struct Path *p) { p->mtu = 1400; }
                void sync_c(struct Cong *c, struct Path *p) { c->mtu = p->mtu; }
                unsigned segs(struct Cong *c, unsigned n) { return n / c->mtu; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "08_cross_struct_unguarded_bad",
            ext: "c",
            code: r#"
                struct Path { unsigned mtu; };
                struct Cong { unsigned mtu; };
                void init_p(struct Path *p, unsigned m) { p->mtu = m; }
                void sync_c(struct Cong *c, struct Path *p) { c->mtu = p->mtu; }
                unsigned segs(struct Cong *c, unsigned n) { return n / c->mtu; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 9-10. Interprocedural `nonzero_params` upgrade into struct field (Safe) vs unguarded caller (Bad)
        Case {
            name: "09_interproc_param_field_inv_safe",
            ext: "c",
            code: r#"
                struct Bucket { int width; };
                static void set_w(struct Bucket *b, int w) { b->width = w; }
                void setup(struct Bucket *b) { set_w(b, 16); }
                int slot(struct Bucket *b, int k) { return k / b->width; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "10_interproc_param_field_inv_bad",
            ext: "c",
            code: r#"
                struct Bucket { int width; };
                static void set_w(struct Bucket *b, int w) { b->width = w; }
                void setup(struct Bucket *b, int user_w) { set_w(b, user_w); }
                int slot(struct Bucket *b, int k) { return k / b->width; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 11-12. C++ CXXConstructorDecl member initializer (Safe) vs unguarded ctor param (Bad)
        Case {
            name: "11_cpp_ctor_member_inv_safe",
            ext: "cpp",
            code: r#"
                class Pool {
                    int chunk_;
                public:
                    Pool() : chunk_(64) {}
                    int blocks(int n) const { return n / chunk_; }
                };
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "12_cpp_ctor_member_inv_bad",
            ext: "cpp",
            code: r#"
                class Pool {
                    int chunk_;
                public:
                    Pool(int c) : chunk_(c) {}
                    int blocks(int n) const { return n / chunk_; }
                };
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 13-14. Static const all-nonzero array `scale[i]` (Safe) vs array containing 0 (Bad)
        Case {
            name: "13_const_nonzero_array_div_safe",
            ext: "c",
            code: r#"
                static const int kScales[3] = { 1, 1024, 1048576 };
                int scale_down(int v, int idx) { return v / kScales[idx]; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "14_const_zero_elem_array_div_bad",
            ext: "c",
            code: r#"
                static const int kScales[3] = { 0, 1024, 1048576 };
                int scale_down(int v, int idx) { return v / kScales[idx]; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 15-16. Static struct descriptor table InitListExpr (Safe) vs table with zero field (Bad)
        Case {
            name: "15_struct_table_initlist_inv_safe",
            ext: "c",
            code: r#"
                struct HashAlgo { int rawsz; int hexsz; };
                static const struct HashAlgo kAlgos[2] = { { 20, 40 }, { 32, 64 } };
                int num_hashes(const struct HashAlgo *a, int bytes) { return bytes / a->rawsz; }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "16_struct_table_zero_entry_bad",
            ext: "c",
            code: r#"
                struct HashAlgo { int rawsz; int hexsz; };
                static const struct HashAlgo kAlgos[2] = { { 0, 0 }, { 32, 64 } };
                int num_hashes(const struct HashAlgo *a, int bytes) { return bytes / a->rawsz; }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 17-18. Local var initialized via `sizeof(T)` (Safe) vs unguarded var (Bad)
        Case {
            name: "17_sizeof_var_div_safe",
            ext: "c",
            code: r#"
                unsigned count_elems(unsigned total) {
                    unsigned elem_size = sizeof(long);
                    return total / elem_size;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "18_unguarded_elem_size_bad",
            ext: "c",
            code: r#"
                unsigned count_elems(unsigned total, unsigned elem_size) {
                    return total / elem_size;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
            check_concurrency: false,
        },
        // 19-20. Out-param `&errmsg` initialized via callee (Safe) vs uninitialized NULL deref on feasible branch (Bad)
        Case {
            name: "19_out_param_addr_pass_safe",
            ext: "c",
            code: r#"
                int parse_cfg(const char *s, char **err);
                int run(const char *s) {
                    char *errmsg = 0;
                    if (!parse_cfg(s, &errmsg)) return *errmsg;
                    return 0;
                }
            "#,
            expected_rule: None,
            check_concurrency: false,
        },
        Case {
            name: "20_null_init_no_addr_pass_bad",
            ext: "c",
            code: r#"
                int run_bad(int cond) {
                    int x = 1;
                    int *p = 0;
                    if (cond) p = &x;
                    if (!cond) return *p;
                    return 0;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
            check_concurrency: false,
        },
        // ================= PHASE B: CUSTOM LOCK WRAPPERS & CONCURRENCY (21-40) =================
        // 21-22. 1-hop custom lock wrapper around pthread_mutex_lock (Safe) vs unprotected race (Bad)
        Case {
            name: "21_custom_lock_wrapper_1hop_safe",
            ext: "c",
            code: r#"
                void pthread_mutex_lock(void *m);
                void pthread_mutex_unlock(void *m);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_mtx;
                int g_val;
                static void app_acquire(void *m) { pthread_mutex_lock(m); }
                static void app_release(void *m) { pthread_mutex_unlock(m); }
                void *w1(void *a) { app_acquire(&g_mtx); g_val = 1; app_release(&g_mtx); return 0; }
                void *w2(void *a) { app_acquire(&g_mtx); g_val = 2; app_release(&g_mtx); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "22_custom_lock_wrapper_missing_bad",
            ext: "c",
            code: r#"
                void pthread_mutex_lock(void *m);
                void pthread_mutex_unlock(void *m);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_mtx;
                int g_val;
                static void app_acquire(void *m) { pthread_mutex_lock(m); }
                static void app_release(void *m) { pthread_mutex_unlock(m); }
                void *w1(void *a) { app_acquire(&g_mtx); g_val = 1; app_release(&g_mtx); return 0; }
                void *w2(void *a) { g_val = 2; return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 23-24. 2-hop transitive custom lock wrapper (Safe) vs disjoint locks (Bad)
        Case {
            name: "23_custom_lock_wrapper_2hop_safe",
            ext: "c",
            code: r#"
                void pthread_mutex_lock(void *m);
                void pthread_mutex_unlock(void *m);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_mtx;
                int g_shared;
                static void inner_acq(void *m) { pthread_mutex_lock(m); }
                static void inner_rel(void *m) { pthread_mutex_unlock(m); }
                static void outer_acq(void *m) { inner_acq(m); }
                static void outer_rel(void *m) { inner_rel(m); }
                void *w1(void *a) { outer_acq(&g_mtx); g_shared += 1; outer_rel(&g_mtx); return 0; }
                void *w2(void *a) { outer_acq(&g_mtx); g_shared += 2; outer_rel(&g_mtx); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "24_custom_lock_disjoint_2hop_bad",
            ext: "c",
            code: r#"
                void pthread_mutex_lock(void *m);
                void pthread_mutex_unlock(void *m);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_m1; void *g_m2;
                int g_shared;
                static void inner_acq(void *m) { pthread_mutex_lock(m); }
                static void inner_rel(void *m) { pthread_mutex_unlock(m); }
                static void outer_acq(void *m) { inner_acq(m); }
                static void outer_rel(void *m) { inner_rel(m); }
                void *w1(void *a) { outer_acq(&g_m1); g_shared += 1; outer_rel(&g_m1); return 0; }
                void *w2(void *a) { outer_acq(&g_m2); g_shared += 2; outer_rel(&g_m2); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 25-26. Custom atomic CAS spinlock (`__sync_bool_compare_and_swap` loop + `__sync_lock_release`) (Safe vs Bad)
        Case {
            name: "25_atomic_cas_spinlock_safe",
            ext: "c",
            code: r#"
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                static int g_lk;
                int g_data;
                static void fast_spin(int *lk) {
                    while (!__sync_bool_compare_and_swap(lk, 0, 1)) {}
                }
                static void fast_unspin(int *lk) {
                    __sync_lock_release(lk);
                }
                void *w1(void *a) { fast_spin(&g_lk); g_data = 1; fast_unspin(&g_lk); return 0; }
                void *w2(void *a) { fast_spin(&g_lk); g_data = 2; fast_unspin(&g_lk); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "26_atomic_cas_spinlock_missing_bad",
            ext: "c",
            code: r#"
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                static int g_lk;
                int g_data;
                static void fast_spin(int *lk) {
                    while (!__sync_bool_compare_and_swap(lk, 0, 1)) {}
                }
                static void fast_unspin(int *lk) {
                    __sync_lock_release(lk);
                }
                void *w1(void *a) { fast_spin(&g_lk); g_data = 1; fast_unspin(&g_lk); return 0; }
                void *w2(void *a) { g_data = 2; return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 27-28. Custom `__atomic_test_and_set` / `__atomic_clear` spinlock (Safe vs Bad)
        Case {
            name: "27_atomic_tas_spinlock_safe",
            ext: "c",
            code: r#"
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                static char g_flag;
                int g_buf;
                static void tas_acq(char *f) { while (__atomic_test_and_set(f, __ATOMIC_ACQUIRE)) {} }
                static void tas_release(char *f) { __atomic_clear(f, __ATOMIC_RELEASE); }
                void *w1(void *a) { tas_acq(&g_flag); g_buf = 10; tas_release(&g_flag); return 0; }
                void *w2(void *a) { tas_acq(&g_flag); g_buf = 20; tas_release(&g_flag); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "28_atomic_tas_spinlock_race_bad",
            ext: "c",
            code: r#"
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                static char g_flag;
                int g_buf;
                static void tas_acq(char *f) { while (__atomic_test_and_set(f, __ATOMIC_ACQUIRE)) {} }
                static void tas_release(char *f) { __atomic_clear(f, __ATOMIC_RELEASE); }
                void *w1(void *a) { tas_acq(&g_flag); g_buf = 10; tas_release(&g_flag); return 0; }
                void *w2(void *a) { g_buf = 20; return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 29-30. Direct `app_spinlock` / `app_unlock` primitive (Safe vs Bad)
        Case {
            name: "29_spinlock_unlock_direct_safe",
            ext: "c",
            code: r#"
                void app_spinlock(int *l, int v);
                void app_unlock(int *l);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                int g_slk;
                int g_q;
                void *w1(void *a) { app_spinlock(&g_slk, 1); g_q = 1; app_unlock(&g_slk); return 0; }
                void *w2(void *a) { app_spinlock(&g_slk, 1); g_q = 2; app_unlock(&g_slk); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "30_spinlock_missing_second_thread_bad",
            ext: "c",
            code: r#"
                void app_spinlock(int *l, int v);
                void app_unlock(int *l);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                int g_slk;
                int g_q;
                void *w1(void *a) { app_spinlock(&g_slk, 1); g_q = 1; app_unlock(&g_slk); return 0; }
                void *w2(void *a) { g_q = 2; return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 31-32. C++ custom RAII lock guard class auto-inferred from ctor/dtor (Safe vs Bad)
        Case {
            name: "31_cpp_custom_raii_lock_guard_safe",
            ext: "cpp",
            code: r#"
                extern "C" void pthread_mutex_lock(void *m);
                extern "C" void pthread_mutex_unlock(void *m);
                extern "C" void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_m;
                int g_counter;
                class MyAutoGuard {
                    void *m_;
                public:
                    MyAutoGuard(void *m) : m_(m) { pthread_mutex_lock(m_); }
                    ~MyAutoGuard() { pthread_mutex_unlock(m_); }
                };
                void *w1(void *) { MyAutoGuard g(&g_m); g_counter = 1; return 0; }
                void *w2(void *) { MyAutoGuard g(&g_m); g_counter = 2; return 0; }
                int main() { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "32_cpp_custom_raii_lock_missing_bad",
            ext: "cpp",
            code: r#"
                extern "C" void pthread_mutex_lock(void *m);
                extern "C" void pthread_mutex_unlock(void *m);
                extern "C" void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_m;
                int g_counter;
                class MyAutoGuard {
                    void *m_;
                public:
                    MyAutoGuard(void *m) : m_(m) { pthread_mutex_lock(m_); }
                    ~MyAutoGuard() { pthread_mutex_unlock(m_); }
                };
                void *w1(void *) { MyAutoGuard g(&g_m); g_counter = 1; return 0; }
                void *w2(void *) { g_counter = 2; return 0; }
                int main() { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 33-34. Interprocedural lock-held propagation to helper callee (Safe vs Bad)
        Case {
            name: "33_interproc_lock_callee_safe",
            ext: "c",
            code: r#"
                void pthread_mutex_lock(void *m);
                void pthread_mutex_unlock(void *m);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_m;
                int g_acc;
                static void my_lock(void *m) { pthread_mutex_lock(m); }
                static void my_unlock(void *m) { pthread_mutex_unlock(m); }
                static void bump(int d) { g_acc += d; }
                void *w1(void *a) { my_lock(&g_m); bump(1); my_unlock(&g_m); return 0; }
                void *w2(void *a) { my_lock(&g_m); bump(2); my_unlock(&g_m); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "34_interproc_lock_callee_missing_bad",
            ext: "c",
            code: r#"
                void pthread_mutex_lock(void *m);
                void pthread_mutex_unlock(void *m);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_m;
                int g_acc;
                static void my_lock(void *m) { pthread_mutex_lock(m); }
                static void my_unlock(void *m) { pthread_mutex_unlock(m); }
                static void bump(int d) { g_acc += d; }
                void *w1(void *a) { my_lock(&g_m); bump(1); my_unlock(&g_m); return 0; }
                void *w2(void *a) { bump(2); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 35-36. Custom rwlock wrapper (pthread_rwlock_wrlock / pthread_rwlock_unlock) (Safe vs Bad)
        Case {
            name: "35_custom_rwlock_wrapper_safe",
            ext: "c",
            code: r#"
                void pthread_rwlock_wrlock(void *rw);
                void pthread_rwlock_unlock(void *rw);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_rw;
                int g_tbl;
                static void wr_enter(void *rw) { pthread_rwlock_wrlock(rw); }
                static void wr_exit(void *rw) { pthread_rwlock_unlock(rw); }
                void *w1(void *a) { wr_enter(&g_rw); g_tbl = 1; wr_exit(&g_rw); return 0; }
                void *w2(void *a) { wr_enter(&g_rw); g_tbl = 2; wr_exit(&g_rw); return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "36_custom_rwlock_wrapper_race_bad",
            ext: "c",
            code: r#"
                void pthread_rwlock_wrlock(void *rw);
                void pthread_rwlock_unlock(void *rw);
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                void *g_rw;
                int g_tbl;
                static void wr_enter(void *rw) { pthread_rwlock_wrlock(rw); }
                static void wr_exit(void *rw) { pthread_rwlock_unlock(rw); }
                void *w1(void *a) { wr_enter(&g_rw); g_tbl = 1; wr_exit(&g_rw); return 0; }
                void *w2(void *a) { g_tbl = 2; return 0; }
                int main(void) { void *t1; void *t2; pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0); return 0; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 37-38. 3-param event-loop `*_task` callback NOT an OS thread (Safe) vs explicit pthread_create race (Bad)
        Case {
            name: "37_eventloop_3param_task_not_thread_safe",
            ext: "c",
            code: r#"
                int g_ev_state;
                void *timer_expire_task(void *t, void *ctx, unsigned state) {
                    g_ev_state = (int)state;
                    return t;
                }
                int main(void) {
                    g_ev_state = 1;
                    timer_expire_task(0, 0, 2);
                    return g_ev_state;
                }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "38_explicit_pthread_race_bad",
            ext: "c",
            code: r#"
                void pthread_create(void *t, void *a, void *(*fn)(void *), void *arg);
                int g_ev_state;
                void *bg_worker(void *arg) { g_ev_state = 2; return 0; }
                int main(void) {
                    void *th;
                    pthread_create(&th, 0, bg_worker, 0);
                    g_ev_state = 1;
                    return g_ev_state;
                }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
        // 39-40. Lifecycle `init_task` NOT an OS thread (Safe) vs bare-metal 0-param RTOS `*_task` race (Bad)
        Case {
            name: "39_lifecycle_init_task_safe",
            ext: "c",
            code: r#"
                int g_cfg_val;
                void init_task(void *t) { g_cfg_val = 1; }
                int main(void) { g_cfg_val = 2; init_task(0); return g_cfg_val; }
            "#,
            expected_rule: None,
            check_concurrency: true,
        },
        Case {
            name: "40_baremetal_rtos_task_race_bad",
            ext: "c",
            code: r#"
                int g_sensor;
                void sensor_task(void) { g_sensor = 1; }
                void motor_task(void) { g_sensor = 2; }
            "#,
            expected_rule: Some("CWE-362-DATA-RACE"),
            check_concurrency: true,
        },
    ];

    let mut tp = 0usize;
    let mut tn = 0usize;
    let mut fp = 0usize;
    let mut fn_cnt = 0usize;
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
        "InvariantLock40 failures (TP={}, TN={}, FP={}, FN={}):\n{}",
        tp,
        tn,
        fp,
        fn_cnt,
        failures.join("\n")
    );
    assert_eq!(tp, 20);
    assert_eq!(tn, 20);
}
