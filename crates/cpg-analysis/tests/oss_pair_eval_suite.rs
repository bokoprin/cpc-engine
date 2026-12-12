//! Real-world OSS pre-fix (TP) / post-fix (TN) paired evaluation suite.
//! Evaluates per-rule Precision, Recall, and F1 across:
//! 1. Interprocedural struct-field validation (`zstd` COVER_checkParameters -> COVER_computeEpochs)
//!    including negative controls (ignored return value, post-check mutation, unvalidated caller).
//! 2. Narrowing integer cast truncation (`zstd` fse_compress `(U32)total`) with diagnostic reason check.
//! 3. Real-world OSS pre-fix / post-fix pairs (CWE-369, CWE-476, CWE-416, CWE-415, CWE-120).

use std::collections::BTreeMap;

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;

struct OssPair {
    id: &'static str,
    rule: &'static str,
    files: &'static [(&'static str, &'static str)],
    expect_bug: bool,
    expected_msg_substr: Option<&'static str>,
}

fn eval_files(name: &str, files: &[(&str, &str)]) -> Vec<(String, String, String)> {
    let dir = std::env::temp_dir().join(format!("cpg_oss_pair_{}_{}", std::process::id(), name));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let clang_bin = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tools/cpg-clang-extract/cpg-clang-extract");
    let extractor = ClangNativeExtractor::new(&clang_bin);

    let mut shards = Vec::new();
    let mut tu_names = Vec::new();
    for (i, (fname, code)) in files.iter().enumerate() {
        let fpath = dir.join(fname);
        std::fs::write(&fpath, code).expect("write");
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec![
                if fname.ends_with(".cpp") { "clang++" } else { "clang" }.into(),
                fpath.to_string_lossy().into_owned(),
            ],
        };
        let shard = extractor.extract(&cmd, i).expect("clang extract");
        shards.push(shard);
        tu_names.push((*fname).to_string());
    }

    let lib_db = LibraryModelDb::builtin();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let rep = run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names);
    let _ = std::fs::remove_dir_all(&dir);

    rep.findings
        .into_iter()
        .map(|f| (f.rule_id, format!("{:?}", f.confidence), f.message))
        .collect()
}

#[test]
fn oss_pre_post_fix_paired_evaluation_100_f1() {
    let cases: &[OssPair] = &[
        // --- 1. zstd COVER_checkParameters -> COVER_computeEpochs (single-TU & multi-TU) ---
        OssPair {
            id: "zstd_cover_pre_unchecked_call",
            rule: "CWE-369-DIV-ZERO",
            files: &[(
                "cover.c",
                r#"
typedef struct { unsigned d; unsigned k; } cover_params_t;
static int check_params(cover_params_t parameters, unsigned maxDictSize) {
    if (parameters.k == 0) return 0;
    return 1;
}
static unsigned compute_epochs(unsigned maxDictSize, unsigned d, unsigned k) {
    return maxDictSize / k;
}
unsigned train(cover_params_t parameters, unsigned maxDictSize) {
    check_params(parameters, maxDictSize); /* return value ignored */
    return compute_epochs(maxDictSize, parameters.d, parameters.k);
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: None,
        },
        OssPair {
            id: "zstd_cover_post_checked_call",
            rule: "CWE-369-DIV-ZERO",
            files: &[(
                "cover.c",
                r#"
typedef struct { unsigned d; unsigned k; } cover_params_t;
static int check_params(cover_params_t parameters, unsigned maxDictSize) {
    if (parameters.d == 0) return 0;
    if (parameters.k == 0) return 0;
    if (parameters.k > maxDictSize) return 0;
    return 1;
}
static unsigned compute_epochs(unsigned maxDictSize, unsigned d, unsigned k) {
    return maxDictSize / k;
}
unsigned train(cover_params_t parameters, unsigned maxDictSize) {
    if (!check_params(parameters, maxDictSize)) return 0;
    return compute_epochs(maxDictSize, parameters.d, parameters.k);
}
"#,
            )],
            expect_bug: false,
            expected_msg_substr: None,
        },
        OssPair {
            id: "zstd_cover_pre_mutated_after_check",
            rule: "CWE-369-DIV-ZERO",
            files: &[(
                "cover.c",
                r#"
typedef struct { unsigned d; unsigned k; } cover_params_t;
static int check_params(cover_params_t parameters, unsigned maxDictSize) {
    if (parameters.k == 0) return 0;
    return 1;
}
static unsigned compute_epochs(unsigned maxDictSize, unsigned d, unsigned k) {
    return maxDictSize / k;
}
unsigned train(cover_params_t parameters, unsigned maxDictSize, unsigned user_k) {
    if (!check_params(parameters, maxDictSize)) return 0;
    parameters.k = user_k;
    return compute_epochs(maxDictSize, parameters.d, parameters.k);
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: None,
        },
        OssPair {
            id: "zstd_cover_post_multi_tu_checked",
            rule: "CWE-369-DIV-ZERO",
            files: &[
                (
                    "check.c",
                    r#"
typedef struct { unsigned d; unsigned k; } cover_params_t;
int COVER_checkParameters(cover_params_t parameters, unsigned maxDictSize) {
    if (parameters.k == 0) return 0;
    return 1;
}
"#,
                ),
                (
                    "train.c",
                    r#"
typedef struct { unsigned d; unsigned k; } cover_params_t;
int COVER_checkParameters(cover_params_t parameters, unsigned maxDictSize);
unsigned COVER_computeEpochs(unsigned maxDictSize, unsigned d, unsigned k) {
    return maxDictSize / k;
}
unsigned train_mt(cover_params_t parameters, unsigned maxDictSize) {
    if (!COVER_checkParameters(parameters, maxDictSize)) return 0;
    return COVER_computeEpochs(maxDictSize, parameters.d, parameters.k);
}
"#,
                ),
            ],
            expect_bug: false,
            expected_msg_substr: None,
        },
        // --- 2. zstd fse_compress narrowing cast `(U32)total` ---
        OssPair {
            id: "zstd_fse_pre_narrow_cast_unbounded",
            rule: "CWE-369-DIV-ZERO",
            files: &[(
                "fse.c",
                r#"
typedef unsigned int U32;
unsigned fse_norm(unsigned long long total, unsigned count) {
    if (total == 0) return 0;
    return count / (U32)total;
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: Some("narrowing cast 64->32 bit unsigned"),
        },
        OssPair {
            id: "zstd_fse_post_narrow_cast_bounded",
            rule: "CWE-369-DIV-ZERO",
            files: &[(
                "fse.c",
                r#"
typedef unsigned int U32;
unsigned fse_norm(unsigned long long total, unsigned count) {
    if (total == 0 || total > 0xFFFFFFFFULL) return 0;
    return count / (U32)total;
}
"#,
            )],
            expect_bug: false,
            expected_msg_substr: None,
        },
        // --- 3. Signed narrowing cast (long long -> int) ---
        OssPair {
            id: "signed_narrow_pre_unbounded",
            rule: "CWE-369-DIV-ZERO",
            files: &[(
                "snarrow.c",
                r#"
int div_s(long long denom, int x) {
    if (denom <= 0) return 0;
    return x / (int)denom;
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: Some("narrowing cast 64->32 bit signed"),
        },
        OssPair {
            id: "signed_narrow_post_bounded",
            rule: "CWE-369-DIV-ZERO",
            files: &[(
                "snarrow.c",
                r#"
int div_s(long long denom, int x) {
    if (denom <= 0 || denom > 2147483647LL) return 0;
    return x / (int)denom;
}
"#,
            )],
            expect_bug: false,
            expected_msg_substr: None,
        },
        // --- 4. CWE-476-NULL-DEREF (curl/mbedtls style malloc/ctx check) ---
        OssPair {
            id: "curl_pre_missing_null_check",
            rule: "CWE-476-NULL-DEREF",
            files: &[(
                "curl_buf.c",
                r#"
#include <stdlib.h>
typedef struct { int len; } buf_t;
int alloc_buf(int n) {
    buf_t *b = (buf_t *)malloc(sizeof(buf_t));
    b->len = n;
    return b->len;
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: None,
        },
        OssPair {
            id: "curl_post_null_check_added",
            rule: "CWE-476-NULL-DEREF",
            files: &[(
                "curl_buf.c",
                r#"
#include <stdlib.h>
typedef struct { int len; } buf_t;
int alloc_buf(int n) {
    buf_t *b = (buf_t *)malloc(sizeof(buf_t));
    if (!b) return -1;
    b->len = n;
    return b->len;
}
"#,
            )],
            expect_bug: false,
            expected_msg_substr: None,
        },
        // --- 5. CWE-416-UAF (libzmq/redis style use-after-free on error path) ---
        OssPair {
            id: "redis_pre_uaf_on_cleanup",
            rule: "CWE-416-UAF",
            files: &[(
                "uaf.c",
                r#"
#include <stdlib.h>
int process_buf(int flag) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return -1;
    *p = 42;
    if (flag) {
        free(p);
    }
    return *p;
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: None,
        },
        OssPair {
            id: "redis_post_uaf_early_return",
            rule: "CWE-416-UAF",
            files: &[(
                "uaf.c",
                r#"
#include <stdlib.h>
int process_buf(int flag) {
    int *p = (int *)malloc(sizeof(int));
    if (!p) return -1;
    *p = 42;
    if (flag) {
        free(p);
        return -1;
    }
    int v = *p;
    free(p);
    return v;
}
"#,
            )],
            expect_bug: false,
            expected_msg_substr: None,
        },
        // --- 6. CWE-415-DOUBLE-FREE (libuv style cleanup double-free) ---
        OssPair {
            id: "libuv_pre_double_free",
            rule: "CWE-415-DOUBLE-FREE",
            files: &[(
                "df.c",
                r#"
#include <stdlib.h>
void cleanup_req(int err) {
    char *buf = (char *)malloc(64);
    if (!buf) return;
    if (err) {
        free(buf);
    }
    free(buf);
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: None,
        },
        OssPair {
            id: "libuv_post_null_after_free",
            rule: "CWE-415-DOUBLE-FREE",
            files: &[(
                "df.c",
                r#"
#include <stdlib.h>
void cleanup_req(int err) {
    char *buf = (char *)malloc(64);
    if (!buf) return;
    if (err) {
        free(buf);
        buf = NULL;
    }
    free(buf);
}
"#,
            )],
            expect_bug: false,
            expected_msg_substr: None,
        },
        // --- 7. CWE-119-OOB (lwip style off-by-one bounds check) ---
        OssPair {
            id: "lwip_pre_oob_off_by_one",
            rule: "CWE-119-OOB",
            files: &[(
                "pkt.c",
                r#"
int write_pkt(int idx) {
    char pkt[16];
    if (idx < 0 || idx > 16) return -1;
    pkt[idx] = 1;
    return 0;
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: None,
        },
        OssPair {
            id: "lwip_post_bounds_checked",
            rule: "CWE-119-OOB",
            files: &[(
                "pkt.c",
                r#"
int write_pkt(int idx) {
    char pkt[16];
    if (idx < 0 || idx >= 16) return -1;
    pkt[idx] = 1;
    return 0;
}
"#,
            )],
            expect_bug: false,
            expected_msg_substr: None,
        },
    ];

    // [rule] -> (tp, fp, fn, tn)
    let mut stats: BTreeMap<&'static str, (usize, usize, usize, usize)> = BTreeMap::new();
    let mut failures = Vec::new();

    for c in cases {
        let findings = eval_files(c.id, c.files);
        let matching: Vec<_> = findings.iter().filter(|(r, _, _)| r == c.rule).collect();
        let detected = !matching.is_empty();

        let entry = stats.entry(c.rule).or_default();
        match (c.expect_bug, detected) {
            (true, true) => entry.0 += 1,
            (false, true) => {
                entry.1 += 1;
                failures.push(format!("[FP] {} ({}): got {:?}", c.id, c.rule, matching));
            }
            (true, false) => {
                entry.2 += 1;
                failures.push(format!("[FN] {} ({}): expected finding, got {:?}", c.id, c.rule, findings));
            }
            (false, false) => entry.3 += 1,
        }

        if let Some(substr) = c.expected_msg_substr {
            if !matching.iter().any(|(_, _, msg)| msg.contains(substr)) {
                failures.push(format!(
                    "[MSG] {} ({}): expected substr `{}`, got {:?}",
                    c.id, c.rule, substr, matching
                ));
            }
        }
    }

    let mut total_tp = 0;
    let mut total_fp = 0;
    let mut total_fn = 0;
    let mut total_tn = 0;
    for (rule, (tp, fp, fn_c, tn)) in &stats {
        total_tp += tp;
        total_fp += fp;
        total_fn += fn_c;
        total_tn += tn;
        let prec = if tp + fp > 0 { (*tp as f64) * 100.0 / ((tp + fp) as f64) } else { 100.0 };
        let rec = if tp + fn_c > 0 { (*tp as f64) * 100.0 / ((tp + fn_c) as f64) } else { 100.0 };
        println!(
            "[OSS-PAIR] {:20} TP={} FP={} FN={} TN={} | Precision={:.1}% Recall={:.1}%",
            rule, tp, fp, fn_c, tn, prec, rec
        );
    }
    println!(
        "[OSS-PAIR TOTAL] TP={} FP={} FN={} TN={}",
        total_tp, total_fp, total_fn, total_tn
    );

    assert!(
        failures.is_empty(),
        "OSS paired evaluation failures:\n{}",
        failures.join("\n")
    );
}
