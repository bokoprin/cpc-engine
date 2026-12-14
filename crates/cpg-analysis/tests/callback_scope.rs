mod common;

use cpg_analysis::{link_whole_program, solve_andersen_points_to, AnalysisConfig};
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;
use cpg_core::EdgeLayer;

#[test]
fn helper_local_callback_does_not_overwrite_same_named_global() {
    let extractor = ClangNativeExtractor::new(common::clang_bin());
    for local in ["CB active = second;", "CB active; active = second;"] {
        let source = format!(
            "typedef void (*CB)(void);
             static void first(void) {{}}
             static void second(void) {{}}
             static CB active = first;
             void helper(void) {{ {local} active(); }}
             int main(void) {{ active(); helper(); active(); }}"
        );
        let directory = std::env::temp_dir();
        let file = directory.join(format!("cpc-callback-scope-{}.c", std::process::id()));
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
        let shard = extractor.extract(&cmd, 0);
        std::fs::remove_file(file).unwrap();
        let shard = shard.unwrap();
        let shards = std::slice::from_ref(&shard);
        let pointers = solve_andersen_points_to(shards);
        let linked = link_whole_program(shards, &AnalysisConfig::default(), &pointers);
        let indirect = linked
            .extra_edges
            .iter()
            .find(|e| e.layer_id == EdgeLayer::IndirectCall.as_u32())
            .unwrap();
        let mut calls: Vec<_> = indirect
            .edges
            .iter()
            .map(|&(from, to)| {
                (
                    shard.node_span[from as usize].start_byte,
                    shard.symbol_str(shard.node_sym[to as usize].0),
                )
            })
            .collect();
        calls.sort_unstable();
        assert_eq!(
            calls.iter().map(|x| x.1).collect::<Vec<_>>(),
            ["second", "first", "first"],
            "{local}"
        );
    }
}

#[test]
fn registrations_follow_the_written_global_and_argument_position() {
    use std::collections::BTreeSet;
    let extractor = ClangNativeExtractor::new(common::clang_bin());
    let sources = [
        "typedef void (*CB)(void);
         static CB active;
         void install_a(CB ignored, CB cb) { active = cb; }
         void local(CB cb) { CB active; active = cb; }
         void run_a(void) { active(); }",
        "typedef void (*CB)(void);
         static CB active;
         void install_b(CB cb) { active = cb; }
         void run_b(void) { active(); }",
        "typedef void (*CB)(void);
         void install_a(CB, CB); void install_b(CB); void local(CB);
         void run_a(void); void run_b(void);
         void left(void) {} void right(void) {} void other(void) {}
         int main(void) {
             install_a(other, left); install_b(right); local(other);
             run_a(); run_b(); return 0;
         }",
    ];
    let mut shards = Vec::new();
    for (i, source) in sources.iter().enumerate() {
        let directory = std::env::temp_dir();
        let file = directory.join(format!("cpc-register-{}-{i}.c", std::process::id()));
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
    let split = shards[0].num_nodes();
    let get_targets = |left: bool| {
        linked
            .extra_edges
            .iter()
            .filter(|e| e.layer_id == EdgeLayer::IndirectCall.as_u32())
            .flat_map(|layer| &layer.edges)
            .filter(|&&(site, _)| ((site as usize) < split) == left)
            .map(|&(_, to)| names[to as usize])
            .collect::<BTreeSet<_>>()
    };
    assert_eq!(get_targets(true), BTreeSet::from(["left"]));
    assert_eq!(get_targets(false), BTreeSet::from(["right"]));
}

#[test]
fn setter_forwards_local_function_even_when_it_shadows_the_argument() {
    let extractor = ClangNativeExtractor::new(common::clang_bin());
    for (body, expected) in [
        ("{ CB cb = first; active = cb; }", Some("first")),
        ("CB tmp = first; active = tmp;", Some("first")),
        ("CB tmp = first; tmp = second; active = tmp;", None),
        ("CB tmp = first; replace(&tmp); active = tmp;", None),
    ] {
        let source = format!(
            "typedef int (*CB)(void);
             static CB active;
             static int first(void) {{ return 1; }}
             static int second(void) {{ return 2; }}
             static void replace(CB *p) {{ *p = second; }}
             static void install(CB cb) {{ {body} }}
             int main(void) {{ install(second); return active(); }}"
        );
        let directory = std::env::temp_dir();
        let file = directory.join(format!("cpc-alias-{}.c", std::process::id()));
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
        let result = extractor.extract(&cmd, 0);
        std::fs::remove_file(file).unwrap();
        let shard = result.unwrap();
        let shards = std::slice::from_ref(&shard);
        let points = solve_andersen_points_to(shards);
        let linked = link_whole_program(shards, &AnalysisConfig::default(), &points);
        let targets: Vec<_> = linked
            .extra_edges
            .iter()
            .filter(|e| e.layer_id == EdgeLayer::IndirectCall.as_u32())
            .flat_map(|e| e.edges.iter())
            .map(|&(_, to)| shard.symbol_str(shard.node_sym[to as usize].0))
            .collect();
        if let Some(target) = expected {
            assert_eq!(targets, [target], "{body}");
        } else {
            assert!(!targets.contains(&"first"), "stale initializer for {body}");
        }
    }
}

#[test]
fn factory_returned_callbacks_and_unknown_overwrite() {
    let source = "typedef void (*CB)(void);
static void first(void){}
static void second(void){}
static CB get(void){return first;}
static CB get2(void){return &second;}
static CB variable(int x){return x ? first : second;}
struct Box { CB act; };
void run(int x){
 CB fp=get(); fp();
 fp=get2(); fp();
 struct Box box;
 box.act=get(); box.act();
 box.act=get2(); box.act();
 fp=variable(x); fp();
}";
    let directory = std::env::temp_dir();
    let file = directory.join(format!("cpc-factory-{}.c", std::process::id()));
    std::fs::write(&file, source).unwrap();
    let cmd = CompileCommand {
        directory,
        file: file.clone(),
        arguments: vec!["clang".into(), "-std=c11".into(), file.to_string_lossy().into_owned()],
    };
    let shard = ClangNativeExtractor::new(common::clang_bin()).extract(&cmd, 0);
    std::fs::remove_file(file).unwrap();
    let shard = shard.unwrap();
    let shards = std::slice::from_ref(&shard);
    let linked = link_whole_program(shards, &AnalysisConfig::default(), &solve_andersen_points_to(shards));
    let mut calls = Vec::new();
    for layer in &linked.extra_edges {
        if layer.layer_id == EdgeLayer::IndirectCall.as_u32() {
            for &(from, to) in &layer.edges {
                let offset = shard.node_span[from as usize].start_byte as usize;
                let line = source[..offset].bytes().filter(|&b| b == b'\n').count() + 1;
                calls.push((line, shard.symbol_str(shard.node_sym[to as usize].0)));
            }
        }
    }
    calls.sort_unstable();
    assert_eq!(calls, [(9, "first"), (10, "second"), (12, "first"),
                       (13, "second"), (14, "first"), (14, "second")]);
}
