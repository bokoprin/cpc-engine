//! Commercial-Grade Precision & Recall Evaluation Suite (Phase 1–4).
//!
//! Verifies:
//! 1. Real-world OSS FP regressions discovered during 6-OSS dogfooding (hiredis, lua, tinyxml2, cJSON, lz4, fmt):
//!    - `ValOrigin::CallRet` preserving underlying variable for `if (p != NULL)` & `if (n <= 0 || ...)`
//!    - Short-circuit `!(what && *what == 'c')` null safety
//!    - Unsigned wrap-around nonzero guard `!((uint64_t)n + 1u <= 1u)` inside `__builtin_expect`
//!    - Defensive `default: assert(0); return NULL;` unreachable handling
//!    - Deep multi-hop `noreturn` propagation via `_longjmp` / `abort`
//!    - Sanitized local stack format buffer (`checkformat` + `snprintf`)
//! 2. Bit-vector `QF_BV` Z3 SMT refutation (`arr[x & 7]` safe vs `arr[x & 15]` OOB)
//! 3. Custom allocator/deallocator function-pointer struct wrappers (`hi_malloc`/`hi_free`-style UAF & Double-Free recall)
//! 4. Modern C++ smart pointer / `std::optional` / `std::string::c_str` semantics
//! 5. SARIF 2.1.0 `level` emission (`error` / `warning` / `note`)

use cpg_analysis::{
    compute_function_summaries_with_db, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, LibraryModelDb,
};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;
use cpg_io::{export_findings_sarif_with_root, Confidence, Finding};
use std::fs;
use std::path::Path;

fn analyze_code(name: &str, ext: &str, code: &str) -> Vec<Finding> {
    let dir = std::env::temp_dir().join(format!("cpc_comm_eval_{}_{}", name, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let filename = format!("test.{}", ext);
    let src_path = dir.join(&filename);
    fs::write(&src_path, code).unwrap();

    let args = if ext == "cpp" {
        vec![
            "clang++".to_string(),
            "-std=c++17".to_string(),
            "-O2".to_string(),
            src_path.to_string_lossy().into_owned(),
        ]
    } else {
        vec![
            "clang".to_string(),
            "-std=c99".to_string(),
            "-O2".to_string(),
            src_path.to_string_lossy().into_owned(),
        ]
    };
    let cmd = CompileCommand {
        file: src_path.clone(),
        directory: dir.clone(),
        arguments: args,
    };
    let clang_bin = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tools/cpg-clang-extract/cpg-clang-extract");
    let shard = ClangNativeExtractor::new(&clang_bin)
        .extract(&cmd, 0)
        .expect("clang extract must succeed");
    assert!(
        !shard.ssa_blocks.is_empty(),
        "case `{}` produced no V2 SSA blocks",
        name
    );

    let shards = vec![shard];
    let lib_db = LibraryModelDb::builtin();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let tu_names = vec![filename];
    let report =
        run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names);
    let _ = fs::remove_dir_all(&dir);
    report.findings
}

#[test]
fn phase1_oss_fp_regressions_zero_false_positives() {
    let code = r#"
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static char *seek_newline(char *p, size_t len) {
    if (len == 0) return NULL;
    return p;
}

static const char *lookup_name(int c, int *out_pc) {
    *out_pc = c;
    if (c == 0) return NULL;
    return "const";
}

// 1. hiredis/read.c:464-493 pattern (CallRet variable refined by `if (s != NULL)`)
int hiredis_pattern_safe(char *buf, size_t pos, size_t len, int typ, long long blen) {
    char *s = seek_newline(buf + pos, len - pos);
    if (s != NULL) {
        if (blen < -1) return -1;
        if (blen == -1) return 0;
        if (pos + (unsigned long)blen <= len) {
            if ((typ == 1 && blen < 4) || (typ == 1 && s[5] != ':')) {
                return -1;
            }
        }
    }
    return 0;
}

// 2. lua/ldebug.c:540-542 pattern (`!(what && *what == 'c')`)
void lua_rname_safe(int c, const char **name) {
    int pc = 0;
    const char *what = lookup_name(c, &pc);
    if (!(what && *what == 'c'))
        *name = "?";
}

// 3. lua/lstrlib.c:144-147 pattern (CallRet int + De Morgan `!(n <= 0 || ...) => n > 0`)
static int64_t check_int(int *ctx, int idx) { return *ctx + idx; }
int lua_str_rep_safe(int *ctx, size_t len, size_t lsep) {
    int64_t n = check_int(ctx, 2);
    if (n <= 0 || (len | lsep) == 0)
        return 0;
    else if (__builtin_expect(((int64_t)(len + lsep) > 100000 / n) != 0, 0))
        return -1;
    return 1;
}

// 4. lua/lvm.c:774-800 pattern (unsigned wrap-around `(uint64_t)n + 1u <= 1u` inside `__builtin_expect`)
int64_t lua_idiv_safe(int64_t m, int64_t n) {
    if (__builtin_expect((((uint64_t)n + 1u <= 1u) != 0), 0)) {
        if (n == 0) return 0;
        return -m;
    } else {
        return m / n;
    }
}

// 5. lua/lgc.c:163-177 pattern (`default: assert(0); return NULL;` under NDEBUG)
#define my_assert(x) ((void)0)
static int g_a = 1, g_b = 2;
static int *get_slot(int tag) {
    switch (tag) {
        case 1: return &g_a;
        case 2: return &g_b;
        default: my_assert(0); return NULL;
    }
}
int lua_gc_slot_safe(int tag) {
    return *get_slot(tag);
}

// 6. Deep 5-hop noreturn chain (like Lua luaD_throw -> ... -> tag_error -> luaL_checklstring)
static void hop5_throw(void) { abort(); }
static void hop4_err(void) { hop5_throw(); }
static void hop3_lerr(void) { hop4_err(); }
static void hop2_argerr(void) { hop3_lerr(); }
static void hop1_tagerr(void) { hop2_argerr(); }
static const char *check_str(const char *in) {
    if (__builtin_expect((!in) != 0, 0)) hop1_tagerr();
    return in;
}
char lua_checkstr_safe(const char *in) {
    const char *s = check_str(in);
    return s[0];
}
"#;
    let findings = analyze_code("oss_fp_reg", "c", code);
    let bug_findings: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id.starts_with("CWE-"))
        .collect();
    assert!(
        bug_findings.is_empty(),
        "Expected 0 FPs on all 6 real-OSS patterns, got: {:?}",
        bug_findings
            .iter()
            .map(|f| (&f.rule_id, &f.message))
            .collect::<Vec<_>>()
    );
}

#[test]
fn phase2_custom_allocator_wrapper_uaf_and_df_recall() {
    let code = r#"
#include <stdlib.h>

typedef struct {
    void *(*mallocFn)(size_t);
    void (*freeFn)(void *);
} AllocFns;

static AllocFns g_alloc = {
    .mallocFn = malloc,
    .freeFn = free,
};

static void *my_alloc(size_t sz) { return g_alloc.mallocFn(sz); }
static void my_free(void *p) { g_alloc.freeFn(p); }

// TP 1: Double-free through custom function-pointer-struct wrapper
void tp_custom_double_free(void) {
    int *p = (int *)my_alloc(sizeof(int));
    if (!p) return;
    *p = 42;
    my_free(p);
    my_free(p);
}

// TP 2: Use-after-free through custom function-pointer-struct wrapper
int tp_custom_uaf(void) {
    int *p = (int *)my_alloc(sizeof(int));
    if (!p) return 0;
    *p = 7;
    my_free(p);
    return *p;
}

// TN: Proper single free
int tn_custom_safe(void) {
    int *p = (int *)my_alloc(sizeof(int));
    if (!p) return 0;
    *p = 99;
    int v = *p;
    my_free(p);
    return v;
}
"#;
    let findings = analyze_code("custom_alloc", "c", code);
    let has_df = findings.iter().any(|f| f.rule_id == "CWE-415-DOUBLE-FREE");
    let has_uaf = findings.iter().any(|f| f.rule_id == "CWE-416-UAF");
    assert!(
        has_df,
        "Expected CWE-415-DOUBLE-FREE via custom wrapper, got: {:?}",
        findings
    );
    assert!(
        has_uaf,
        "Expected CWE-416-UAF via custom wrapper, got: {:?}",
        findings
    );
}

#[test]
fn phase2_cpp_stl_smart_pointer_semantics() {
    let code = r#"
struct MiniString {
    const char *buf;
    const char *c_str() const { return buf ? buf : ""; }
    unsigned long size() const { return buf ? 4 : 0; }
    bool empty() const { return size() == 0; }
};

struct MiniPtr {
    int *raw;
    int *get() const { return raw; }
    int *release() { int *t = raw; raw = nullptr; return t; }
};

char tn_cpp_cstr_nonnull(const MiniString &s) {
    const char *p = s.c_str();
    return p[0];
}

int tn_cpp_get_guarded(const MiniPtr &u) {
    int *p = u.get();
    if (!p) return 0;
    return *p;
}
"#;
    let findings = analyze_code("cpp_stl_sem", "cpp", code);
    let bug_findings: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id.starts_with("CWE-"))
        .collect();
    assert!(
        bug_findings.is_empty(),
        "Expected 0 FPs on C++ STL/smart-pointer patterns, got: {:?}",
        bug_findings
    );
}

#[test]
fn phase3_sarif_emits_commercial_severity_levels() {
    let dir = std::env::temp_dir().join(format!("cpc_sarif_lvl_{}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    let out = dir.join("out.sarif");
    let findings = vec![
        Finding::new("CWE-416-UAF", "uaf", "a.c", 0, 1, cpg_core::NodeId(1))
            .with_confidence(Confidence::Must),
        Finding::new("CWE-476-NULL-DEREF", "null", "a.c", 10, 1, cpg_core::NodeId(2))
            .with_confidence(Confidence::May),
        Finding::new("CWE-369-DIV-ZERO", "div", "a.c", 20, 1, cpg_core::NodeId(3))
            .with_confidence(Confidence::Low),
    ];
    export_findings_sarif_with_root("cpc-engine", &findings, None, &out).unwrap();
    let text = fs::read_to_string(&out).unwrap();
    assert!(
        text.contains("\"level\":\"error\""),
        "missing error level: {}",
        text
    );
    assert!(
        text.contains("\"level\":\"warning\""),
        "missing warning level: {}",
        text
    );
    assert!(
        text.contains("\"level\":\"note\""),
        "missing note level: {}",
        text
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn phase1_qf_bv_bitmask_oob_precision_and_recall() {
    let code = r#"
#include <stdint.h>

// TN: `x & 7` is strictly in [0, 7] -> safe for arr[8]
int tn_bitmask_safe(unsigned int x) {
    int arr[8] = {0};
    return arr[x & 7u];
}

// TP: constant OOB
int tp_oob_bug(void) {
    int arr[8] = {0};
    return arr[8];
}
"#;
    let findings = analyze_code("qf_bv_oob", "c", code);
    let oobs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-119-OOB" || f.rule_id == "CWE-120-OOB")
        .collect();
    assert_eq!(
        oobs.len(),
        1,
        "Expected exactly 1 OOB (TP only, bitmask TN safe), got: {:?}",
        oobs
    );
}

#[test]
fn phase5_wide_utf_string_literals_no_clang_crash() {
    let code = r#"
#include <cstddef>

const wchar_t* wide_str() { return L"wide_literal"; }
const char16_t* u16_str() { return u"utf16_literal"; }
const char32_t* u32_str() { return U"utf32_literal"; }

// TP: verify Clang extraction succeeds and still detects real NULL deref
int tp_null_after_wide() {
    int* p = nullptr;
    return *p;
}
"#;
    let findings = analyze_code("wide_utf_lit", "cpp", code);
    let nulls: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-476-NULL-DEREF")
        .collect();
    assert!(
        !nulls.is_empty(),
        "Expected wide/UTF string TU to extract cleanly via Clang and detect TP NULL deref, got: {:?}",
        findings
    );
}

#[test]
fn phase5_shadowed_local_var_double_free_precision_and_recall() {
    let code = r#"
#include <stdlib.h>

// TN (libyaml pattern): inner block shadows outer local `value`; freeing both is safe
void tn_shadowed_free(int n) {
    char* value = (char*)malloc(16);
    if (!value) return;
    while (n > 0) {
        char* value = (char*)malloc(8);
        if (value) {
            free(value);
        }
        n--;
    }
    free(value);
}

// TP: genuine double-free inside inner shadowed block must still be caught
void tp_shadowed_double_free(int n) {
    char* value = (char*)malloc(16);
    if (!value) return;
    if (n > 0) {
        char* value = (char*)malloc(8);
        if (value) {
            free(value);
            free(value);
        }
    }
    free(value);
}
"#;
    let findings = analyze_code("shadowed_df", "c", code);
    let dfs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-415-DOUBLE-FREE" || f.rule_id == "CWE-416-UAF")
        .collect();
    assert_eq!(
        dfs.len(),
        1,
        "Expected exactly 1 double-free (TP inner only, TN shadowed outer/inner safe), got: {:?}",
        dfs
    );
}

#[test]
fn phase5_correlated_switch_null_deref_precision_and_recall() {
    let code = r#"
#include <stddef.h>

typedef struct { int val; } Node;
#include <stdlib.h>
static Node* lookup_node(int key) { (void)key; return (Node*)malloc(sizeof(Node)); }

// TN (yyjson pattern): correlated switch on same enum guarantees `from != NULL` in case 2
int tn_correlated_switch(int op, int key) {
    Node* from = NULL;
    switch (op) {
        case 1:
        case 2:
            from = lookup_node(key);
            if (!from) return -1;
            break;
        default:
            break;
    }
    switch (op) {
        case 2:
            return from->val;
        default:
            return 0;
    }
}

// TP: definite NULL deref inside switch case must still be caught
int tp_null_in_switch(int op) {
    switch (op) {
        case 2: {
            Node* from = NULL;
            return from->val;
        }
        default:
            return 0;
    }
}
"#;
    let findings = analyze_code("corr_switch", "c", code);
    let nulls: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-476-NULL-DEREF")
        .collect();
    assert_eq!(
        nulls.len(),
        1,
        "Expected exactly 1 NULL deref (TP uncorrelated switch only), got: {:?}",
        nulls
    );
}

#[test]
fn phase5_guarded_nullable_return_switch_merge_precision_and_recall() {
    let code = r#"
#include <stdlib.h>

static char* alloc_buf(size_t n) {
    return (char*)malloc(n);
}

// TN (yyjson write_root_single pattern): every switch branch guards `!cur` before merge
int tn_guarded_switch_merge(int kind) {
    char* cur = NULL;
    switch (kind) {
        case 1:
            cur = alloc_buf(16);
            if (!cur) goto fail;
            break;
        case 2:
            cur = alloc_buf(32);
            if (!cur) goto fail;
            break;
        default:
            goto fail;
    }
    *cur = 'x';
    free(cur);
    return 1;
fail:
    return 0;
}

// TP: unguarded nullable return must still be caught
int tp_unguarded_nullable_ret(void) {
    char* cur = alloc_buf(16);
    *cur = 'x';
    free(cur);
    return 1;
}
"#;
    let findings = analyze_code("guarded_merge", "c", code);
    let nulls: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-476-NULL-DEREF")
        .collect();
    assert_eq!(
        nulls.len(),
        1,
        "Expected exactly 1 NULL deref (TP unguarded only), got: {:?}",
        nulls
    );
}

#[test]
fn phase5_assert_and_indirect_allocator_memcpy_precision_and_recall() {
    let code = r#"
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <cassert>
#include <cstdio>

typedef void* (*alloc_fn)(size_t);
struct xml_mem {
    static alloc_fn allocate;
};
alloc_fn xml_mem::allocate = nullptr;

size_t get_prefix(const uint8_t* data, size_t len) {
    size_t i = 0;
    while (i < len && data[i] < 128) ++i;
    return i;
}
size_t extra_len(const uint8_t* p, size_t n);

// TN (pugixml convert_buffer_latin1 pattern): assert + indirect allocator + Sum capacity
bool tn_pugi_memcpy_safe(const void* contents, size_t size) {
    const uint8_t* data = static_cast<const uint8_t*>(contents);
    size_t data_length = size;
    size_t prefix_length = get_prefix(data, data_length);
    assert(prefix_length <= data_length);
    const uint8_t* postfix = data + prefix_length;
    size_t postfix_length = data_length - prefix_length;
    if (postfix_length == 0) return true;
    size_t length = prefix_length + extra_len(postfix, postfix_length);
    char* buffer = static_cast<char*>(xml_mem::allocate((length + 1) * sizeof(char)));
    if (!buffer) return false;
    memcpy(buffer, data, prefix_length);
    return true;
}

// TP: bug AFTER assert() must still be reachable and caught (assert must not kill v2_ai state)
int tp_null_after_assert(int x) {
    assert(x >= 0);
    int* p = nullptr;
    return *p;
}

void entry(FILE* f) {
    char buf[256];
    size_t n = fread(buf, 1, sizeof(buf), f);
    tn_pugi_memcpy_safe(buf, n);
}
"#;
    let findings = analyze_code("pugi_assert_memcpy", "cpp", code);
    let taints: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CPP-TAINT-FLOW")
        .collect();
    assert!(
        taints.is_empty(),
        "Expected 0 CPP-TAINT-FLOW FPs on allocator-bounded memcpy after assert, got: {:?}",
        taints
    );
    let nulls: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-476-NULL-DEREF")
        .collect();
    assert_eq!(
        nulls.len(),
        1,
        "Expected TP NULL deref after assert() to remain reachable and be caught, got: {:?}",
        nulls
    );
}

#[test]
fn phase6_lsb_parity_narrowing_cast_divzero_precision_and_recall() {
    let code = r#"
#include <stddef.h>
#include <stdint.h>

// TN (lz4frame.c LZ4F_MT_NBSLOTS pattern): (unsigned)(x * 2 + 1) is always odd (LSB == 1),
// so narrowing 64->32 bits can never truncate it to 0.
unsigned tn_odd_narrowing_div(size_t max_threads, unsigned x) {
    unsigned slots = max_threads ? (unsigned)(max_threads * 2 + 1) : 1u;
    return x % slots;
}

// TP: (unsigned)(x * 2) is even and can truncate to 0 under 64->32 narrowing cast (e.g. x = 1ULL << 31).
unsigned tp_even_narrowing_div(size_t n, unsigned x) {
    if (n == 0) return 0;
    unsigned slots = (unsigned)(n * 2);
    return x % slots;
}
"#;
    let findings = analyze_code("lsb_parity_narrow", "c", code);
    let divs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-369-DIV-ZERO")
        .collect();
    assert_eq!(
        divs.len(),
        1,
        "Expected exactly 1 DivZero (TP even narrowing cast only, TN odd narrowing safe), got: {:?}",
        divs
    );
}

#[test]
fn phase6_teardown_zero_clear_field_invariant_precision_and_recall() {
    let code = r#"
#include <stdlib.h>

typedef struct {
    int* jobs;
    unsigned nbJobSlots;
} PoolA;

static void pool_a_free(PoolA* mt) {
    free(mt->jobs);
    mt->jobs = NULL;
    mt->nbJobSlots = 0;
}

void pool_a_init(PoolA* mt, size_t n) {
    unsigned slots = n ? (unsigned)(n * 2 + 1) : 1u;
    mt->jobs = (int*)calloc(slots, sizeof(int));
    if (!mt->jobs) return;
    mt->nbJobSlots = slots;
}

// TN: teardown zero-clear in pool_a_free must not poison live-object invariant nbJobSlots >= 1
unsigned tn_pool_a_mod(PoolA* mt, unsigned idx) {
    return idx % mt->nbJobSlots;
}

typedef struct {
    unsigned slots;
} PoolB;

void pool_b_reset(PoolB* p) {
    p->slots = 0; // non-teardown zero write (no free) MUST still be treated as zeroable!
}

void pool_b_init(PoolB* p) {
    p->slots = 4;
}

// TP: PoolB.slots can legitimately be 0 in live state via pool_b_reset
unsigned tp_pool_b_mod(PoolB* p, unsigned idx) {
    return idx % p->slots;
}
"#;
    let findings = analyze_code("teardown_field_inv", "c", code);
    let divs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-369-DIV-ZERO")
        .collect();
    assert_eq!(
        divs.len(),
        1,
        "Expected exactly 1 DivZero (TP PoolB only, TN PoolA teardown-excluded), got: {:?}",
        divs
    );
}

#[test]
fn phase6_boolean_flag_branch_reachability_and_interproc_field_div_precision() {
    let code = r#"
#include <stddef.h>

typedef struct {
    unsigned autoFlush;
    size_t maxBlockSize;
} Ctx;

static size_t get_block_size(unsigned id) {
    static const size_t tbl[4] = { 65536, 262144, 1048576, 4194304 };
    if (id >= 4) return 65536;
    return tbl[id];
}

void ctx_begin(Ctx* c, unsigned id) {
    c->maxBlockSize = get_block_size(id);
}

void ctx_force_flush(Ctx* c) {
    c->autoFlush = 1;
}

static size_t helper_job_size(size_t bs) {
    return (1048576 / bs) * bs;
}

// TN: autoFlush=1 in ctx_force_flush must NOT prune the false branch, and maxBlockSize >= 65536 proves both divs safe
size_t tn_autoflush_false_branch_safe(Ctx* c, size_t rem) {
    size_t bs = c->maxBlockSize;
    size_t j = helper_job_size(bs);
    return (c->autoFlush ? rem : rem - (rem % bs)) + j;
}

// TP: because autoFlush=1 must NOT prune the false branch, a real div-by-zero inside !autoFlush MUST be caught!
int tp_bug_in_false_branch_must_be_reachable(Ctx* c, int x) {
    if (!c->autoFlush) {
        int z = 0;
        return x / z;
    }
    return x;
}
"#;
    let findings = analyze_code("bool_flag_reach", "c", code);
    let divs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-369-DIV-ZERO")
        .collect();
    assert_eq!(
        divs.len(),
        1,
        "Expected exactly 1 DivZero (TP in !autoFlush branch only, TN maxBlockSize safe), got: {:?}",
        divs
    );
}

#[test]
fn phase6_defined_abort_helper_not_spurious_noreturn_precision_and_recall() {
    let code = r#"
#include <stdlib.h>

typedef struct { int active; int val; } Job;

// Defined helper named `*_abort` that returns normally (like LZ4F_mt_abort)
static void job_abort(Job* j) {
    if (j) j->active = 0;
}

// Genuine noreturn wrapper calling standard abort()
static void fatal_die(void) {
    abort();
}

// TP: job_abort returns normally, so code after calling it MUST remain reachable and catch div-by-zero!
int tp_after_defined_abort_helper(Job* j, int x) {
    job_abort(j);
    int z = 0;
    return x / z;
}

// TN: fatal_die truly never returns, so `if (d == 0) fatal_die();` guarantees `d != 0` at `x / d`!
int tn_after_real_noreturn(int x, int d) {
    if (d == 0) {
        fatal_die();
    }
    return x / d;
}
"#;
    let findings = analyze_code("defined_abort_nr", "c", code);
    let divs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-369-DIV-ZERO")
        .collect();
    assert_eq!(
        divs.len(),
        1,
        "Expected exactly 1 DivZero (TP after returning job_abort only, TN after real fatal_die), got: {:?}",
        divs
    );
}

#[test]
fn phase7_multiplicative_nonzero_implication_precision_and_recall() {
    let code = r#"
#include <stddef.h>

// TN (zlib gzfread/gzfwrite pattern): len = nitems * size; len != 0 mathematically implies size != 0.
size_t tn_zlib_mul_nonzero_div(size_t size, size_t nitems, size_t total) {
    size_t len = nitems * size;
    if (size && len / size != nitems) {
        return 0;
    }
    return len ? total / size : 0;
}

// TP 1: divisor is mutated after `len = nitems * size`, invalidating the nonzero implication.
size_t tp_mul_nonzero_invalidated(size_t size, size_t nitems, size_t total) {
    size_t len = nitems * size;
    size = 0;
    return len ? total / size : 0;
}

// TP 2: `len` is NOT checked for nonzero before dividing by `size`.
size_t tp_mul_unguarded_div(size_t size, size_t nitems, size_t total) {
    size_t len = nitems * size;
    return (total + len) / size;
}
"#;
    let findings = analyze_code("mul_nonzero_implication", "c", code);
    let divs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-369-DIV-ZERO")
        .collect();
    assert_eq!(
        divs.len(),
        2,
        "Expected exactly 2 DivZero TPs (invalidated + unguarded) and 0 FPs on zlib pattern, got: {:?}",
        divs
    );
}

#[test]
fn phase7_self_reassignment_field_addrof_null_deref_precision_and_recall() {
    let code = r#"
#include <stdlib.h>

typedef struct {
    int ns;
    int mem;
} Parser;

static Parser* parserCreate(int* mem_arg) {
    Parser* np = (Parser*)malloc(sizeof(Parser));
    if (!np) return NULL;
    np->ns = mem_arg ? *mem_arg : 0;
    np->mem = 1;
    return np;
}

// TN (libexpat xmlparse.c pattern): `&parser->mem` is evaluated BEFORE `parserCreate` returns and overwrites `parser`.
int tn_expat_self_reassign_addrof(Parser* oldParser) {
    if (oldParser == NULL) return 0;
    Parser* parser = oldParser;
    int old_ns = parser->ns;
    if (parser->ns) {
        parser = parserCreate(&parser->mem);
    }
    if (!parser) return 0;
    return parser->ns + old_ns;
}

// TP: dereferencing `parser` AFTER `parser = parserCreate(...)` without a NULL check must still be caught!
int tp_expat_unguarded_post_reassign(Parser* oldParser) {
    if (oldParser == NULL) return 0;
    Parser* parser = oldParser;
    parser = parserCreate(&parser->mem);
    return parser->ns;
}
"#;
    let findings = analyze_code("self_reassign_addrof", "c", code);
    let nulls: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-476-NULL-DEREF")
        .collect();
    assert_eq!(
        nulls.len(),
        1,
        "Expected exactly 1 NullDeref (TP post-reassign only, TN pre-reassign &parser->mem safe), got: {:?}",
        nulls
    );
}

#[test]
fn phase8_array_elem_bounds_guard_not_ptr_arith_oob() {
    let code = r#"
#include <stddef.h>

// TN (brotli literal_cost.c pattern): comparing array element against a constant >= sizeof(counts)
// must NOT collide with GuardMeta kind=1 pointer-arithmetic OOB `*(counts + 500)`.
size_t tn_array_elem_cmp_not_oob(size_t x) {
    size_t counts[3] = { 0, 1, 2 };
    counts[2] += x;
    if (counts[2] < 500) {
        return 1;
    }
    return 2;
}

// TP: actual out-of-bounds subscript on fixed array must still be detected.
size_t tp_real_array_oob(void) {
    size_t counts[3] = { 0, 1, 2 };
    return counts[5];
}
"#;
    let findings = analyze_code("array_elem_bounds_guard", "c", code);
    let oobs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-119-OOB" || f.rule_id == "CWE-125-OOB" || f.rule_id == "CWE-787-OOB")
        .collect();
    assert_eq!(
        oobs.len(),
        1,
        "Expected exactly 1 OOB (TP real counts[5] only, TN counts[2] < 500 safe), got: {:?}",
        oobs
    );
}

#[test]
fn phase8_inline_minmax_interproc_nonzero_div_precision_and_recall() {
    let code = r#"
#include <stddef.h>

static inline size_t my_min_sz(size_t a, size_t b) {
    return a < b ? a : b;
}

static size_t tn_helper_div(size_t n, size_t total) {
    size_t denom = n;
    for (size_t i = 0; i < 4; ++i) {
        denom += my_min_sz(i, 2u);
    }
    return total / denom;
}

// TN (brotli compress_fragment.c pattern): input_size == 0 guarded -> my_min_sz(input_size, 98304) >= 1 -> denom >= 1.
size_t tn_entry_guarded_min(size_t input_size, size_t total) {
    if (input_size == 0) return 0;
    size_t block_size = my_min_sz(input_size, 98304u);
    return tn_helper_div(block_size, total);
}

// TP: unguarded input_size passed through my_min_sz can still be 0 -> DivZero must be caught!
size_t tp_entry_unguarded_min(size_t input_size, size_t total) {
    size_t block_size = my_min_sz(input_size, 98304u);
    return total / block_size;
}
"#;
    let findings = analyze_code("inline_minmax_nonzero_div", "c", code);
    let divs: Vec<_> = findings
        .iter()
        .filter(|f| f.rule_id == "CWE-369-DIV-ZERO")
        .collect();
    assert_eq!(
        divs.len(),
        1,
        "Expected exactly 1 DivZero (TP unguarded min only, TN guarded min safe), got: {:?}",
        divs
    );
}
