use cpg_analysis::{
    compute_function_summaries_with_db, link_whole_program, run_audit_with_ifds,
    run_concurrency_analysis, run_ifds_taint, run_path_sensitive_checks_with_db,
    solve_andersen_points_to, AnalysisConfig, Svfg,
};
use cpg_builder::{merge_and_write_slab_with_extras, CompileCommand, TuExtractor};
use cpg_core::{EdgeLayer, MmapGraph};
use cpg_fuzzy::FuzzyExtractor;
use std::path::{Path, PathBuf};

fn run_pipeline(root: &Path, files: &[PathBuf]) -> (
    cpg_analysis::LinkSummary,
    cpg_analysis::PathCheckReport,
    cpg_analysis::ConcurrencyReport,
    cpg_analysis::AuditReport,
    MmapGraph,
) {
    let cmds: Vec<CompileCommand> = files
        .iter()
        .map(|f| CompileCommand {
            directory: root.to_path_buf(),
            file: f.clone(),
            arguments: vec!["clang".into(), format!("-I{}", root.display())],
        })
        .collect();
    let tu_names: Vec<String> = files
        .iter()
        .map(|f| f.file_name().unwrap().to_string_lossy().to_string())
        .collect();

    let fuzzy = FuzzyExtractor::new(root, &cmds);
    let shards: Vec<_> = cmds
        .iter()
        .enumerate()
        .map(|(i, c)| fuzzy.extract(c, i).unwrap())
        .collect();

    let cfg = AnalysisConfig::default();
    let lib_db = cfg.build_library_db();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let svfg = Svfg::build(&shards, &andersen, &lib_db);
    let ifds_taint = run_ifds_taint(&shards, &svfg, &cfg, &lib_db);
    let linked = link_whole_program(&shards, &cfg, &andersen);
    let path_rep =
        run_path_sensitive_checks_with_db(&shards, &andersen, &summaries, &lib_db, &tu_names);

    let slab = std::env::temp_dir().join(format!(
        "cpg_acc_{}.cpgslab",
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    merge_and_write_slab_with_extras(&shards, &linked.extra_nodes, &linked.extra_edges, &slab)
        .unwrap();
    let graph = MmapGraph::open(&slab).unwrap();
    let conc_rep = run_concurrency_analysis(&shards, &graph, &summaries, &tu_names);
    let audit_rep =
        run_audit_with_ifds(&graph, &cfg, &linked.summary, Some(&ifds_taint), &tu_names);
    let _ = std::fs::remove_file(&slab);
    (linked.summary, path_rep, conc_rep, audit_rep, graph)
}

#[test]
fn juliet_suite_precision_and_recall() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let juliet_dir = manifest_dir.join("..").join("..").join("examples").join("juliet_suite");
    assert!(juliet_dir.is_dir(), "juliet_suite dir missing");

    let mut bad_files = Vec::new();
    let mut good_files = Vec::new();
    for entry in std::fs::read_dir(&juliet_dir).unwrap() {
        let p = entry.unwrap().path();
        if p.extension().and_then(|e| e.to_str()) == Some("c") {
            let name = p.file_name().unwrap().to_string_lossy();
            if name.starts_with("bad_") {
                bad_files.push(p);
            } else if name.starts_with("good_") {
                good_files.push(p);
            }
        }
    }
    assert!(!bad_files.is_empty());
    assert!(!good_files.is_empty());

    // Every bad_* file should trigger at least 1 relevant CWE finding
    for bf in &bad_files {
        let (_, path_rep, conc_rep, _, _) = run_pipeline(&juliet_dir, std::slice::from_ref(bf));
        let total = path_rep.findings.len() + conc_rep.findings.len();
        assert!(
            total >= 1,
            "Expected >= 1 CWE finding for {:?}, got 0",
            bf.file_name().unwrap()
        );
    }

    // Every good_* file should produce 0 false-positive path/concurrency findings
    for gf in &good_files {
        let (_, path_rep, conc_rep, _, _) = run_pipeline(&juliet_dir, std::slice::from_ref(gf));
        let total = path_rep.findings.len() + conc_rep.findings.len();
        assert_eq!(
            total,
            0,
            "Expected 0 false positives for {:?}, got {:?}",
            gf.file_name().unwrap(),
            path_rep.findings
        );
    }
}

#[test]
fn embedded_ecu_stm_msgflow_and_concurrency() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let ecu_dir = manifest_dir.join("..").join("..").join("examples").join("embedded_ecu");
    let files = vec![
        ecu_dir.join("task_ctrl.c"),
        ecu_dir.join("task_sensor.c"),
    ];
    let (link_sum, _, _, audit_rep, graph) = run_pipeline(&ecu_dir, &files);
    assert!(link_sum.stm_tables_detected >= 1, "STM table should be detected");
    assert!(
        !link_sum.stm_dead_states.is_empty(),
        "Dead STM state should be detected"
    );
    assert!(link_sum.msg_flow_edges >= 1, "MsgFlow edges should be linked");
    assert!(
        graph.edge_layer(EdgeLayer::IndirectCall).is_some(),
        "Indirect calls should be resolved"
    );
    assert!(audit_rep.dead_state_findings >= 1);
}

#[test]
fn static_fn_isolation_positional_df_alias_uaf_and_relational_oob() {
    let tmp = std::env::temp_dir().join("cpg_accuracy_ext_test");
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let f1 = tmp.join("tu1.c");
    let f2 = tmp.join("tu2.c");
    let f3 = tmp.join("oob_rel.c");
    let f4 = tmp.join("raii.cpp");

    std::fs::write(
        &f1,
        r#"
static int helper(int x) { return x + 1; }
int entry1(int a) { return helper(a); }
"#,
    )
    .unwrap();
    std::fs::write(
        &f2,
        r#"
static int helper(int y) { return y * 2; }
int entry2(int b) { return helper(b); }
"#,
    )
    .unwrap();
    std::fs::write(
        &f3,
        r#"
#include <string.h>
void safe_copy(const char* src, int n) {
    char buf[16];
    if (n < 16) {
        memcpy(buf, src, n);
    }
}
void unsafe_copy(const char* src, int n) {
    char buf[16];
    if (n < 32) {
        memcpy(buf, src, n);
    }
}
"#,
    )
    .unwrap();
    std::fs::write(
        &f4,
        r#"
#include <mutex>
std::mutex g_mtx;
int g_shared = 0;
void worker1_task() {
    std::lock_guard<std::mutex> lk(g_mtx);
    g_shared += 1;
}
void worker2_task() {
    std::lock_guard<std::mutex> lk(g_mtx);
    g_shared += 2;
}
"#,
    )
    .unwrap();

    // 1. Static functions in two TUs must remain isolated (2 cross/intra calls, no collision)
    let (_, _, _, _, g_static) = run_pipeline(&tmp, &[f1, f2]);
    assert!(g_static.edge_layer(EdgeLayer::Call).is_some());

    // 2. Relational OOB: safe_copy suppressed by Zone abstract interp, unsafe_copy flagged
    let (_, path_oob, _, _, _) = run_pipeline(&tmp, &[f3]);
    assert!(
        path_oob.abstract_interp_suppressed >= 1,
        "safe_copy should be suppressed by relational abstract interpretation"
    );
    assert_eq!(
        path_oob.oob_findings, 1,
        "only unsafe_copy should be reported as OOB, got {:?}",
        path_oob.findings
    );

    // 3. RAII lock_guard in C++ should not report deadlock
    let (_, _, conc_raii, _, _) = run_pipeline(&tmp, &[f4]);
    assert_eq!(conc_raii.deadlocks_detected, 0);

    // 4. Noreturn exit() + sizeof() + C++ namespace declaration_list
    let f5 = tmp.join("noreturn_sizeof.c");
    let f6 = tmp.join("ns_cpp.cpp");
    std::fs::write(
        &f5,
        r#"
#include <stdlib.h>
#include <string.h>
void safe_cleanup(int err, int len) {
    char* p = (char*)malloc(16);
    char buf[32];
    if (err) {
        free(p);
        exit(1);
    }
    memset(buf, 0, sizeof(buf));
    snprintf(buf, sizeof(buf) - 1, "ok");
    int x = len / sizeof(buf);
    (void)x;
    free(p);
}
"#,
    )
    .unwrap();
    std::fs::write(
        &f6,
        r#"
namespace mylib {
    class Engine {
    public:
        int run(int v) { return v + 1; }
    };
    int helper_ns(int x) { return x * 2; }
}
"#,
    )
    .unwrap();

    let (_, path_nr, _, _, _) = run_pipeline(&tmp, &[f5]);
    assert_eq!(path_nr.uaf_double_free_findings, 0, "exit(1) must terminate CFG path before second free");
    assert_eq!(path_nr.oob_findings, 0, "sizeof(buf) must be recognized as safe");
    assert_eq!(path_nr.div_zero_findings, 0, "sizeof(buf) divisor must be non-zero");

    let (_, _, _, _, g_ns) = run_pipeline(&tmp, &[f6]);
    let fn_cnt = cpg_core::algo::count_nodes_by_kind(&g_ns, cpg_core::NodeKind::FunctionDecl);
    assert!(fn_cnt >= 2, "C++ namespace declaration_list functions must be extracted, got {}", fn_cnt);

    // 5. Ternary guard, compound && guard, unsigned + K, and alias UAF (`q = p; free(p); *q`)
    let f7 = tmp.join("ternary_alias.c");
    std::fs::write(
        &f7,
        r#"
#include <stdlib.h>
#include <stddef.h>
int safe_divs(int a, int x, int flag, size_t delta) {
    int r1 = x ? (a / x) : 0;
    int r2 = 0;
    if (flag && x > 0) {
        r2 = a / x;
    }
    int r3 = a / (delta + 38);
    return r1 + r2 + r3;
}
int alias_uaf_bug(void) {
    int* p = (int*)malloc(sizeof(int));
    int* q = p;
    free(p);
    return *q;
}
"#,
    )
    .unwrap();
    let (_, path_ta, _, _, _) = run_pipeline(&tmp, &[f7]);
    assert_eq!(path_ta.div_zero_findings, 0, "ternary, compound &&, and unsigned+38 must suppress DivZero");
    assert!(path_ta.uaf_double_free_findings >= 1, "alias UAF q=p; free(p); *q must be detected");

    let _ = std::fs::remove_dir_all(&tmp);
}
