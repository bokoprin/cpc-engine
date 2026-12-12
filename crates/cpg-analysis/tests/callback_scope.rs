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
