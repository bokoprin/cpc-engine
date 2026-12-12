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
        // --- 8. Realistic zstd cover.c + fastcover.c (struct-copy + callback + multi-TU) ---
        OssPair {
            id: "zstd_cover_real_pattern_safe",
            rule: "CWE-369-DIV-ZERO",
            files: &[
                (
                    "cover.c",
                    r#"
typedef struct { unsigned d; unsigned k; } ZDICT_cover_params_t;
typedef struct { ZDICT_cover_params_t parameters; unsigned maxDictSize; } COVER_tryParameters_data_t;
void POOL_add(void* pool, void (*fn)(void*), void* opaque);

int COVER_checkParameters(ZDICT_cover_params_t parameters, unsigned maxDictSize) {
    if (parameters.d == 0 || parameters.k == 0) return 0;
    if (parameters.d > parameters.k) return 0;
    if (maxDictSize < parameters.k) return 0;
    return 1;
}
unsigned COVER_computeEpochs(unsigned maxDictSize, unsigned nbDmers, unsigned k, unsigned passes) {
    return maxDictSize / k;
}
static void COVER_tryParameters(void* opaque) {
    COVER_tryParameters_data_t* const data = (COVER_tryParameters_data_t*)opaque;
    const ZDICT_cover_params_t parameters = data->parameters;
    (void)COVER_computeEpochs(data->maxDictSize, 1024, parameters.k, 4);
}
unsigned ZDICT_trainFromBuffer_cover(ZDICT_cover_params_t parameters, unsigned maxDictSize, void* pool) {
    COVER_tryParameters_data_t data;
    if (!COVER_checkParameters(parameters, maxDictSize)) return 0;
    data.parameters = parameters;
    data.maxDictSize = maxDictSize;
    POOL_add(pool, &COVER_tryParameters, &data);
    return 1;
}
"#,
                ),
                (
                    "fastcover.c",
                    r#"
typedef struct { unsigned d; unsigned k; } ZDICT_fastCover_params_t;
unsigned COVER_computeEpochs(unsigned maxDictSize, unsigned nbDmers, unsigned k, unsigned passes);
int FASTCOVER_checkParameters(ZDICT_fastCover_params_t parameters, unsigned maxDictSize) {
    if (parameters.d == 0 || parameters.k == 0) return 0;
    if (maxDictSize < parameters.k) return 0;
    return 1;
}
unsigned ZDICT_trainFromBuffer_fastCover(ZDICT_fastCover_params_t parameters, unsigned maxDictSize) {
    if (!FASTCOVER_checkParameters(parameters, maxDictSize)) return 0;
    return COVER_computeEpochs(maxDictSize, 512, parameters.k, 4);
}
"#,
                ),
            ],
            expect_bug: false,
            expected_msg_substr: None,
        },
        // --- 9. Realistic zstd fse_compress.c caller-bounded narrowing cast ---
        OssPair {
            id: "zstd_fse_caller_bounded_safe",
            rule: "CWE-369-DIV-ZERO",
            files: &[
                (
                    "fse_compress.c",
                    r#"
typedef unsigned int U32;
unsigned FSE_normalizeCount(unsigned long long total, unsigned count) {
    if (total == 0) return 0;
    return count / (U32)total;
}
"#,
                ),
                (
                    "zstd_compress.c",
                    r#"
unsigned FSE_normalizeCount(unsigned long long total, unsigned count);
unsigned ZSTD_compressBlock(unsigned long long srcSize, unsigned count) {
    if (srcSize > 131072ULL) return 0;
    return FSE_normalizeCount(srcSize, count);
}
"#,
                ),
            ],
            expect_bug: false,
            expected_msg_substr: None,
        },
        OssPair {
            id: "zstd_fse_caller_unbounded_warn",
            rule: "CWE-369-DIV-ZERO",
            files: &[
                (
                    "fse_compress.c",
                    r#"
typedef unsigned int U32;
unsigned FSE_normalizeCount(unsigned long long total, unsigned count) {
    if (total == 0) return 0;
    return count / (U32)total;
}
"#,
                ),
                (
                    "zstd_compress.c",
                    r#"
unsigned FSE_normalizeCount(unsigned long long total, unsigned count);
unsigned ZSTD_compressBlock_unbounded(unsigned long long srcSize, unsigned count) {
    return FSE_normalizeCount(srcSize, count);
}
"#,
                ),
            ],
            expect_bug: true,
            expected_msg_substr: Some("caller/local upper bound <= 4294967295 not proven"),
        },
        // --- 10. Independent OSS patterns: redis/nginx/curl-style UAF & NullDeref ---
        OssPair {
            id: "oss_indep_uaf_pre_dangling",
            rule: "CWE-416-UAF",
            files: &[(
                "req.c",
                r#"
#include <stdlib.h>
struct req { int status; };
int finish_req(struct req* r, int abort_flag) {
    if (abort_flag) free(r);
    return r->status;
}
"#,
            )],
            expect_bug: true,
            expected_msg_substr: None,
        },
        OssPair {
            id: "oss_indep_uaf_post_early_return",
            rule: "CWE-416-UAF",
            files: &[(
                "req.c",
                r#"
#include <stdlib.h>
struct req { int status; };
int finish_req(struct req* r, int abort_flag) {
    if (!r) return -1;
    if (abort_flag) {
        free(r);
        return -1;
    }
    return r->status;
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

#[test]
fn libuv_sentinel_indirect_call_pruning_100_precision() {
    use cpg_analysis::{link_whole_program, solve_andersen_points_to, AnalysisConfig};
    use cpg_core::EdgeLayer;

    let dir = std::env::temp_dir().join(format!("cpg_libuv_sentinel_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let clang_bin = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tools/cpg-clang-extract/cpg-clang-extract");
    let extractor = ClangNativeExtractor::new(&clang_bin);

    let fpath = dir.join("threadpool.c");
    std::fs::write(
        &fpath,
        r#"
void abort(void);
struct uv__work {
    void (*work)(struct uv__work* w);
    void (*done)(struct uv__work* w, int status);
};
static void uv__cancelled(struct uv__work* w) {
    abort();
}
static void uv__fs_work(struct uv__work* w) {
    (void)w;
}
static void uv__fs_done(struct uv__work* w, int status) {
    (void)w; (void)status;
}
void uv__work_submit(struct uv__work* w) {
    w->work = uv__fs_work;
    w->done = uv__fs_done;
}
void uv__work_cancel(struct uv__work* w) {
    w->work = uv__cancelled;
}
void worker(struct uv__work* w) {
    w->work(w);
}
void uv__work_done(struct uv__work* w) {
    int err = (w->work == uv__cancelled) ? -125 : 0;
    w->done(w, err);
}
"#,
    )
    .expect("write");

    let cmd = CompileCommand {
        directory: dir.clone(),
        file: fpath.clone(),
        arguments: vec!["clang".into(), fpath.to_string_lossy().into_owned()],
    };
    let shard = extractor.extract(&cmd, 0).expect("clang extract");
    let shards = vec![shard];
    let cfg = AnalysisConfig::default();
    let andersen = solve_andersen_points_to(&shards);
    let linked = link_whole_program(&shards, &cfg, &andersen);
    let _ = std::fs::remove_dir_all(&dir);

    let s = &shards[0];
    let mut work_targets = Vec::new();
    let mut done_targets = Vec::new();
    for ge in &linked.extra_edges {
        if ge.layer_id == EdgeLayer::IndirectCall as u32 {
            for &(src_id, dst_id) in &ge.edges {
                let sname = s.symbol_str(s.node_sym[src_id as usize].0);
                let dname = s.symbol_str(s.node_sym[dst_id as usize].0);
                if sname == "work" || sname.ends_with("::work") {
                    work_targets.push(dname.to_string());
                } else if sname == "done" || sname.ends_with("::done") {
                    done_targets.push(dname.to_string());
                }
            }
        }
    }
    assert!(
        work_targets.contains(&"uv__fs_work".to_string()),
        "worker -> uv__fs_work must be preserved, got {:?}",
        work_targets
    );
    assert!(
        !work_targets.contains(&"uv__cancelled".to_string()),
        "worker -> uv__cancelled sentinel edge must be pruned, got {:?}",
        work_targets
    );
    assert!(
        done_targets.contains(&"uv__fs_done".to_string()),
        "uv__work_done -> uv__fs_done must be preserved, got {:?}",
        done_targets
    );
}
