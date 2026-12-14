mod common;

use cpg_analysis::{link_whole_program, solve_andersen_points_to, AnalysisConfig};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;
use cpg_core::EdgeLayer;
use std::collections::BTreeSet;

fn calls(name: &str, sources: &[&str]) -> BTreeSet<(String, String)> {
    let extractor = ClangNativeExtractor::new(common::clang_bin());
    let mut shards = Vec::new();
    for (i, source) in sources.iter().enumerate() {
        let directory = std::env::temp_dir();
        let file = directory.join(format!("cpc-{name}-{}-{i}.c", std::process::id()));
        std::fs::write(&file, source).unwrap();
        let cmd = CompileCommand {
            directory,
            file: file.clone(),
            arguments: vec![
                "clang".into(),
                "-std=c11".into(),
                file.to_string_lossy().into_owned(),
            ],
        };
        let result = extractor.extract(&cmd, i);
        std::fs::remove_file(file).unwrap();
        shards.push(result.unwrap());
    }
    let points = solve_andersen_points_to(&shards);
    let linked = link_whole_program(&shards, &AnalysisConfig::default(), &points);
    let names: Vec<_> = shards
        .iter()
        .flat_map(|s| s.node_sym.iter().map(|id| s.symbol_str(id.0)))
        .collect();
    let mut owners = std::collections::HashMap::new();
    let mut base = 0;
    for s in &shards {
        for site in &s.call_sites {
            if site.is_indirect != 0 {
                owners.insert(
                    base + site.call_node,
                    s.symbol_str(s.node_sym[site.enclosing_fn as usize].0),
                );
            }
        }
        base += s.num_nodes() as u32;
    }
    linked
        .extra_edges
        .iter()
        .filter(|l| l.layer_id == EdgeLayer::IndirectCall.as_u32())
        .flat_map(|l| &l.edges)
        .map(|&(a, b)| (owners[&a].to_owned(), names[b as usize].to_owned()))
        .collect()
}

#[test]
fn external_registration_does_not_reach_a_file_local_namesake() {
    let mut units = [
        "void (*slot)(void); void set(void (*cb)(void)) { slot = cb; }",
        "extern void (*slot)(void); void shared(void) { if (slot) slot(); }",
        "static void (*slot)(void); void private_use(void) { if (slot) slot(); }",
        "void set(void (*cb)(void)); static void selected(void) {} void init(void){ set(selected); }",
    ];
    let expected = BTreeSet::from([("shared".into(), "selected".into())]);
    assert_eq!(calls("external", &units), expected);
    units.reverse();
    assert_eq!(calls("external-reversed", &units), expected);
}

#[test]
fn same_arity_is_insufficient_for_unrelated_callback_fields() {
    let source = r#"
        typedef void *Handle;
        struct A { void (*visit)(int, int); };
        struct B { void (*visit)(int, Handle); };
        void integer(int a, int b) {}
        void pointer(int a, Handle b) {}
        struct A configured = {integer};
        void unknown(struct B *b) { b->visit(1, 0); }
        void known(struct B *b) { b->visit = pointer; b->visit(2, 0); }
        void matched(struct A *a) { a->visit(3, 4); }
    "#;
    let pairs = calls("fields", &[source]);
    assert!(
        !pairs.contains(&("unknown".into(), "integer".into())),
        "{pairs:?}"
    );
    assert!(
        pairs.contains(&("known".into(), "pointer".into())),
        "{pairs:?}"
    );
    assert!(
        pairs.contains(&("matched".into(), "integer".into())),
        "{pairs:?}"
    );
}
