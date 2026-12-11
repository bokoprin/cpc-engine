//! 30-Case Paired TP/TN Regression Suite for v16 (Clang CFG Integration + 30-Iter Precision Loop).
//! Every Safe (TN) case is paired with a Buggy (TP) twin to prove zero over-suppression (100.0% F1).

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::CompileCommand;
use cpg_fuzzy::FuzzyExtractor;
use std::path::PathBuf;

struct Case {
    name: &'static str,
    ext: &'static str,
    code: &'static str,
    expected_rule: Option<&'static str>,
}

fn eval_case(c: &Case) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!(
        "cpg_comp30_{}_{}",
        std::process::id(),
        c.name
    ));
    let _ = std::fs::create_dir_all(&dir);
    let file = dir.join(format!("test.{}", c.ext));
    std::fs::write(&file, c.code).expect("write snippet");

    let cmd = CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec![
            if c.ext == "c" { "clang".into() } else { "clang++".into() },
            file.to_string_lossy().into_owned(),
        ],
    };
    let cmds = vec![cmd];
    let fuzzy = FuzzyExtractor::new(&dir, &cmds);
    let (shards, _, _, _) = fuzzy
        .extract_all_parallel(&cmds, &PathBuf::from(dir.join(".cache")))
        .expect("fuzzy extract");
    let lib_db = LibraryModelDb::builtin();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let tu_names = vec![format!("test.{}", c.ext)];
    let rep = run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names);
    let _ = std::fs::remove_dir_all(&dir);
    rep.findings.into_iter().map(|f| f.rule_id).collect()
}

#[test]
fn compiler30_paired_tp_tn_suite_100_percent_f1() {
    let cases = vec![
        // 1. For-loop NULL guard (Safe vs Bad)
        Case {
            name: "01_for_loop_null_guard_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                struct Node { struct Node *next; int v; };
                void walk(struct Node *head) {
                    struct Node *p = (struct Node *)malloc(sizeof(struct Node));
                    for (p = head; p; p = p->next) {
                        p->v = 1;
                    }
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "02_for_loop_null_guard_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                struct Node { struct Node *next; int v; };
                void walk_bad(void) {
                    struct Node *p = (struct Node *)malloc(sizeof(struct Node));
                    p->v = 1;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 2. While-loop NULL guard (Safe vs Bad)
        Case {
            name: "03_while_loop_null_guard_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                struct Node { struct Node *next; int v; };
                void drain(void) {
                    struct Node *p = (struct Node *)malloc(sizeof(struct Node));
                    while (p) {
                        p->v = 2;
                        p = p->next;
                    }
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "04_while_loop_null_guard_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                struct Node { struct Node *next; int v; };
                void drain_bad(int n) {
                    struct Node *p = (struct Node *)malloc(sizeof(struct Node));
                    while (n-- > 0) {
                        p->v = 2;
                    }
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 3. Lazy-init IfStmt lattice meet (Safe vs Bad)
        Case {
            name: "05_lazy_init_meet_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int init_use(int *p) {
                    if (!p) {
                        p = (int *)malloc(sizeof(int));
                        if (!p) return -1;
                    }
                    *p = 7;
                    return 0;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "06_lazy_init_meet_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int init_use_bad(int *p) {
                    if (!p) {
                        p = (int *)malloc(sizeof(int));
                    }
                    *p = 7;
                    return 0;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 4. Chained NULL init `a = b = NULL` (Safe vs Bad)
        Case {
            name: "07_chained_null_init_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void cleanup(void) {
                    char *a, *b;
                    a = b = NULL;
                    a = (char *)malloc(16);
                    b = (char *)malloc(16);
                    free(a);
                    free(b);
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "08_chained_null_init_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void cleanup_bad(void) {
                    char *a = (char *)malloc(16);
                    char *b = a;
                    free(a);
                    free(b);
                }
            "#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
        },
        // 5. Infallible abort-on-OOM `xmalloc` vs nullable `malloc` (Safe vs Bad)
        Case {
            name: "09_infallible_xmalloc_safe",
            ext: "c",
            code: r#"
                extern void *xmalloc(unsigned long n);
                void use_xmalloc(void) {
                    int *p = (int *)xmalloc(sizeof(int));
                    *p = 42;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "10_nullable_malloc_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void use_malloc_bad(void) {
                    int *p = (int *)malloc(sizeof(int));
                    *p = 42;
                }
            "#,
            expected_rule: Some("CWE-476-NULL-DEREF"),
        },
        // 6. CWE-562 `&ptr->field` vs `&local` (Safe vs Bad)
        Case {
            name: "11_cwe562_ptr_field_safe",
            ext: "c",
            code: r#"
                struct Ref { int oid; };
                int *get_oid(struct Ref *r) {
                    struct Ref *ref = r;
                    return &ref->oid;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "12_cwe562_local_addr_bad",
            ext: "c",
            code: r#"
                int *get_local(void) {
                    int loc = 5;
                    return &loc;
                }
            "#,
            expected_rule: Some("CWE-562-RETURN-LOCAL-ADDR"),
        },
        // 7. Alias-disjointness `if (a != b) free(a); free(b);` (Safe vs Bad)
        Case {
            name: "13_disjoint_alias_df_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void release_pair(int cond) {
                    char *a = (char *)malloc(16);
                    char *b = a;
                    if (cond) b = (char *)malloc(16);
                    if (a != b) {
                        free(a);
                    }
                    free(b);
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "14_disjoint_alias_df_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void release_pair_bad(void) {
                    char *a = (char *)malloc(16);
                    char *b = a;
                    free(a);
                    free(b);
                }
            "#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
        },
        // 8. C++17 `std::filesystem::path` `/` operator vs integer division (Safe vs Bad)
        Case {
            name: "15_fs_path_div_safe",
            ext: "cpp",
            code: r#"
                struct Path { Path operator/(const char *s) const; };
                Path make_path(const Path &dir) {
                    return dir / "peers.dat";
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "16_int_div_bad",
            ext: "cpp",
            code: r#"
                int calc_div(int a, int b) {
                    return a / b;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 9. C++ STL container default-init vs uninitialized primitive scalar (Safe vs Bad)
        Case {
            name: "17_stl_vector_init_safe",
            ext: "cpp",
            code: r#"
                #include <vector>
                std::vector<unsigned char> build_buf(int flag) {
                    std::vector<unsigned char> buf;
                    if (flag) buf.push_back(1);
                    return buf;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "18_primitive_uninit_bad",
            ext: "cpp",
            code: r#"
                int read_uninit(int flag) {
                    int x;
                    if (flag) x = 1;
                    return x;
                }
            "#,
            expected_rule: Some("CWE-457-UNINIT-VAR"),
        },
        // 10. `std::vector<std::span<const char>>` vs dangling `std::string_view` (Safe vs Bad)
        Case {
            name: "19_vector_of_span_safe",
            ext: "cpp",
            code: r#"
                #include <vector>
                #include <span>
                std::vector<std::span<const char>> split_view(std::span<const char> s);
                int parse(std::span<const char> elem) {
                    std::vector<std::span<const char>> nums = split_view(elem);
                    return (int)nums.size();
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "20_dangling_string_view_bad",
            ext: "cpp",
            code: r#"
                #include <string>
                #include <string_view>
                size_t bad_view(void) {
                    std::string_view sv = std::string("temporary");
                    return sv.size();
                }
            "#,
            expected_rule: Some("CWE-416-DANGLING-VIEW"),
        },
        // 11. `new (std::nothrow) char[len]` + `delete[]` vs `malloc` + `delete[]` (Safe vs Bad)
        Case {
            name: "21_nothrow_array_new_safe",
            ext: "cpp",
            code: r#"
                #include <new>
                void alloc_arr(int len) {
                    char *buf = new (std::nothrow) char[len];
                    if (buf) {
                        buf[0] = 'a';
                        delete[] buf;
                    }
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "22_malloc_delete_arr_bad",
            ext: "cpp",
            code: r#"
                #include <cstdlib>
                void alloc_mismatch(int len) {
                    char *buf = (char *)malloc(len);
                    if (buf) {
                        delete[] buf;
                    }
                }
            "#,
            expected_rule: Some("CWE-762-MISMATCHED-DEALLOC"),
        },
        // 12. Loop-rebound iterator in `if/else` vs direct invalidation (Safe vs Bad)
        Case {
            name: "23_loop_rebind_iter_safe",
            ext: "cpp",
            code: r#"
                #include <map>
                void update_map(std::map<int, int> &m, int n) {
                    for (int i = 0; i < n; i++) {
                        auto it = m.find(i);
                        if (it == m.end()) {
                            m.insert({i, 1});
                        } else {
                            it->second = 2;
                        }
                    }
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "24_direct_iter_inval_bad",
            ext: "cpp",
            code: r#"
                #include <vector>
                int bad_iter(std::vector<int> &v) {
                    auto it = v.begin();
                    v.push_back(99);
                    return *it;
                }
            "#,
            expected_rule: Some("CWE-416-ITERATOR-INVAL"),
        },
        // 13. Safe-free nullify `free(p); p = NULL;` vs Double-Free (Safe vs Bad)
        Case {
            name: "25_safe_free_nullify_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void safe_release(void) {
                    char *p = (char *)malloc(32);
                    free(p);
                    p = NULL;
                    free(p);
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "26_unsafe_double_free_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void unsafe_release(void) {
                    char *p = (char *)malloc(32);
                    free(p);
                    free(p);
                }
            "#,
            expected_rule: Some("CWE-415-DOUBLE-FREE"),
        },
        // 14. `D_ASSERT(d != 0)` guard vs unguarded Div0 (Safe vs Bad)
        Case {
            name: "27_d_assert_div_safe",
            ext: "cpp",
            code: r#"
                #define D_ASSERT(x) do { if (!(x)) __builtin_trap(); } while (0)
                int safe_div(int x, int d) {
                    D_ASSERT(d != 0);
                    return x / d;
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "28_d_assert_div_bad",
            ext: "cpp",
            code: r#"
                int bad_div(int x, int d) {
                    return x / d;
                }
            "#,
            expected_rule: Some("CWE-369-DIV-ZERO"),
        },
        // 15. Loop-local `T *p = next(); free(p); continue;` vs UAF (Safe vs Bad)
        Case {
            name: "29_loop_local_alloc_free_safe",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                void loop_clean(int n) {
                    for (int i = 0; i < n; i++) {
                        int *p = (int *)malloc(sizeof(int));
                        if (!p) continue;
                        *p = i;
                        free(p);
                    }
                }
            "#,
            expected_rule: None,
        },
        Case {
            name: "30_loop_uaf_bad",
            ext: "c",
            code: r#"
                #include <stdlib.h>
                int use_after_free_bad(void) {
                    int *p = (int *)malloc(sizeof(int));
                    if (!p) return 0;
                    *p = 10;
                    free(p);
                    return *p;
                }
            "#,
            expected_rule: Some("CWE-416-UAF"),
        },
    ];

    let (mut tp, mut tn) = (0usize, 0usize);
    for c in &cases {
        let got = eval_case(c);
        match c.expected_rule {
            Some(rule) => {
                assert!(
                    got.iter().any(|r| r == rule),
                    "FN on {}: expected {}, got {:?}",
                    c.name,
                    rule,
                    got
                );
                tp += 1;
            }
            None => {
                assert!(
                    got.is_empty(),
                    "FP on {}: expected clean, got {:?}",
                    c.name,
                    got
                );
                tn += 1;
            }
        }
    }
    assert_eq!(tp, 15);
    assert_eq!(tn, 15);
}
