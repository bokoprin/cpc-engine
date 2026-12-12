mod common;

use cpg_analysis::{
    compute_function_summaries, link_whole_program, run_path_sensitive_checks,
    solve_andersen_points_to, AnalysisConfig,
};
use cpg_builder::{CompileCommand, TuExtractor, TuShard};
use cpg_clang::ClangNativeExtractor;
use cpg_core::{EdgeLayer, NodeFlags, NodeKind};

fn extract(name: &str, source: &str) -> TuShard {
    let directory = std::env::temp_dir();
    let file = directory.join(format!("cpc-r3-{}-{name}.cpp", std::process::id()));
    std::fs::write(&file, source).unwrap();
    let cmd = CompileCommand {
        directory,
        file: file.clone(),
        arguments: vec![
            "clang++".into(),
            "-std=c++17".into(),
            file.to_string_lossy().into_owned(),
        ],
    };
    let result = ClangNativeExtractor::new(common::clang_bin()).extract(&cmd, 0);
    std::fs::remove_file(file).unwrap();
    result.unwrap()
}

#[test]
fn friend_definition_and_range_initializer_are_visited_once() {
    let s = extract(
        "range",
        r#"
        struct Values {
            int data[2];
            friend int (&items(Values &v))[2] { return v.data; }
        };
        int sum(Values &v) {
            int total = 0;
            for (int x : items(v)) total += x;
            return total;
        }"#,
    );
    let definitions = (0..s.num_nodes())
        .filter(|&i| {
            s.node_kind[i] == NodeKind::FunctionDecl.as_u8()
                && s.node_flags[i] & NodeFlags::IS_DEFINITION != 0
                && s.symbol_str(s.node_sym[i].0) == "items"
        })
        .count();
    assert_eq!(definitions, 1);
    assert_eq!(
        s.call_sites
            .iter()
            .filter(|c| s.symbol_str(c.callee_sym) == "items")
            .count(),
        1
    );
}

#[test]
fn final_receiver_is_exact_but_parameter_stays_polymorphic() {
    let s = extract(
        "virtual",
        r#"
        struct Shape { virtual int size() = 0; };
        struct Small final : Shape { int size() override {return 1;} };
        struct Large final : Shape { int size() override {return 2;} };
        int f(Shape &other) {
            Small v; Shape &bound = v;
            return bound.size() + other.size();
        }"#,
    );
    let shards = std::slice::from_ref(&s);
    let linked = link_whole_program(
        shards,
        &AnalysisConfig::default(),
        &solve_andersen_points_to(shards),
    );
    let mut edges: Vec<_> = linked
        .extra_edges
        .iter()
        .filter(|l| l.layer_id == EdgeLayer::IndirectCall.as_u32())
        .flat_map(|l| &l.edges)
        .map(|&(a, b)| {
            (
                s.node_span[a as usize].start_byte,
                s.symbol_str(s.node_sym[b as usize].0),
            )
        })
        .collect();
    edges.sort_unstable();
    assert_eq!(
        edges.iter().map(|x| x.1).collect::<Vec<_>>(),
        ["Small::size", "Large::size", "Small::size"]
    );
    assert!(edges[0].0 < edges[1].0);
    assert_eq!(edges[1].0, edges[2].0);
}

#[test]
fn stores_and_switch_arms_preserve_pointer_lifetime() {
    for (name, body, expected) in [
        ("element", "free(p); p[2]=8;", 1),
        (
            "switch",
            "switch (x) { case 7: free(p); return *p; default: return 1; }",
            1,
        ),
        (
            "fallthrough",
            "switch(x) { case 1: free(p); case 2: p[1]=9; break; default: return 2; }",
            1,
        ),
        (
            "separate",
            "switch(x) { case 1: free(p); break; default: p[1]=9; free(p); }",
            0,
        ),
        ("replace", "free(p); p=&x; *p=8;", 0),
    ] {
        let s=extract(name,&format!("#include <stdlib.h>\nint f(int x) {{ int *p=(int*)calloc(3,sizeof(int)); if (!p) return 0; {body} return 0; }}"));
        let shards = std::slice::from_ref(&s);
        let result = run_path_sensitive_checks(
            shards,
            &solve_andersen_points_to(shards),
            &compute_function_summaries(shards),
            &[],
        );
        assert_eq!(
            result
                .findings
                .iter()
                .filter(|f| f.rule_id == "CWE-416-UAF")
                .count(),
            expected,
            "{name}"
        );
    }
}

#[test]
fn conversion_operators_have_distinct_keys_for_template_arguments() {
    let s = extract(
        "conversion",
        r#"
        template<class T> struct Unit {};
        struct Number {
            operator Unit<int>() const { return {}; }
            operator Unit<long>() const { return {}; }
        };
        Unit<int> as_int(Number n) {return n;}
        Unit<long> as_long(Number n) {return n;}
    "#,
    );
    let keys = |kind: NodeKind| {
        s.symbol_usrs
            .iter()
            .filter(|m| s.node_kind[m.node_id as usize] == kind.as_u8())
            .map(|m| s.symbol_str(m.usr_sym))
            .collect::<std::collections::BTreeSet<_>>()
    };
    let methods = keys(NodeKind::MethodDecl);
    assert_eq!(methods.len(), 2);
    assert_eq!(methods, keys(NodeKind::CallExpr));
}

#[test]
fn constant_xor_tracks_zero_and_nonzero_divisors() {
    for (expr, count) in [("12u ^ 12u", 1), ("12u ^ 7u", 0)] {
        let s = extract(
            "xor",
            &format!("unsigned f(unsigned x) {{unsigned k={expr};return x%k;}}"),
        );
        let shards = std::slice::from_ref(&s);
        let result = run_path_sensitive_checks(
            shards,
            &solve_andersen_points_to(shards),
            &compute_function_summaries(shards),
            &[],
        );
        assert_eq!(result.div_zero_findings, count, "{expr}");
    }
}

#[test]
fn statement_expression_visits_evaluated_calls_once() {
    let s = extract(
        "statement_expression",
        r#"
        int read_value(int n) { return n + 2; }
        #define APPLY(n) ((void)sizeof(read_value(n)), __extension__ ({ \
            int local = read_value(n); if (local > 4) local = read_value(local); local; }))
        int f(int n) { return APPLY(n); }
        "#,
    );
    assert_eq!(
        s.call_sites
            .iter()
            .filter(|c| s.symbol_str(c.callee_sym) == "read_value")
            .count(),
        2
    );
}
