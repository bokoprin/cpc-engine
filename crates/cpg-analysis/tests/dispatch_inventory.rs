mod common;

use cpg_builder::{CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;

#[test]
fn nested_callees_are_visited_once_and_keep_their_dispatch_kind() {
    let code = r#"
using Fn = int (*)();
struct C { Fn field; virtual int value(); };
C& receiver();
Fn factory();
Fn global;
Fn slots[3];
template<class T> int dependent(T& obj) { return obj.get().size(); }
int use(Fn param, Fn other, int i) {
    Fn local = param;
    return receiver().field() + receiver().value() + factory()()
         + global() + slots[i]() + (*param)() + local() + (i ? param : other)();
}
"#;
    let directory = std::env::temp_dir();
    let file = directory.join(format!("cpc-nested-{}.cpp", std::process::id()));
    std::fs::write(&file, code).unwrap();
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
    let shard = result.unwrap();
    let mut calls = Vec::new();
    for call in &shard.call_sites {
        let span = shard.node_span[call.call_node as usize];
        let start = span.start_byte as usize;
        let text = &code[start..start + span.len as usize];
        let kind = if call.is_indirect == 0 {
            "direct"
        } else {
            call.dispatch_kind()
        };
        calls.push((text, kind));
    }
    let mut expected = vec![
        ("obj.get()", "dependent"),
        ("obj.get().size()", "dependent"),
        ("receiver()", "direct"),
        ("receiver().field()", "member"),
        ("receiver()", "direct"),
        ("receiver().value()", "virtual"),
        ("factory()", "direct"),
        ("factory()()", "expression"),
        ("global()", "static_storage"),
        ("slots[i]()", "index"),
        ("(*param)()", "parameter"),
        ("local()", "local"),
        ("(i ? param : other)()", "expression"),
    ];
    calls.sort_unstable();
    expected.sort_unstable();
    assert_eq!(calls, expected);
}

#[test]
fn default_argument_calls_belong_only_to_callers_omitting_the_argument() {
    let code = r#"
int seed();
int helper(int value = seed());
int run(int value = helper());
int first() { return run(); }
int second() { return run() + run(); }
int explicit_value() { return run(7); }
int unused(int value = seed());
int nested() { return run(run()); }
int late(int);
int late(int value = seed());
int redeclared() { return late(); }
int repeated(int value = seed() + seed());
int twice() { return repeated() + repeated(); }
"#;
    let directory = std::env::temp_dir();
    let file = directory.join(format!("cpc-default-{}.cpp", std::process::id()));
    std::fs::write(&file, code).unwrap();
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
    let shard = result.unwrap();
    let mut owners = Vec::new();
    for site in &shard.call_sites {
        let name = shard.symbol_str(site.callee_sym);
        if name == "seed" || name == "helper" {
            let owner = shard.symbol_str(shard.node_sym[site.enclosing_fn as usize].0);
            owners.push((owner, name));
        }
    }
    owners.sort_unstable();
    assert_eq!(
        owners,
        [
            ("first", "helper"),
            ("first", "seed"),
            ("nested", "helper"),
            ("nested", "seed"),
            ("redeclared", "seed"),
            ("second", "helper"),
            ("second", "helper"),
            ("second", "seed"),
            ("second", "seed"),
            ("twice", "seed"),
            ("twice", "seed"),
            ("twice", "seed"),
            ("twice", "seed"),
        ]
    );
}
