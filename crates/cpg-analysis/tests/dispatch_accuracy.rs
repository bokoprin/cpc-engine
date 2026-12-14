mod common;

use cpg_analysis::{
    link_whole_program, run_misra_cert_rules, solve_andersen_points_to, AnalysisConfig,
};
use cpg_builder::{merge_and_write_slab, CompileCommand, TuExtractor, TuShard, TuShardBuilder};
use cpg_clang::ClangNativeExtractor;
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeKind, Span};
use std::collections::{BTreeMap, BTreeSet};

fn extract(name: &str, code: &str) -> TuShard {
    let directory = std::env::temp_dir();
    let file = directory.join(format!("cpc-{}-{name}.cpp", std::process::id()));
    std::fs::write(&file, code).unwrap();
    let cmd = CompileCommand {
        directory,
        file: file.clone(),
        arguments: vec![
            "clang++".into(),
            "-std=c++20".into(),
            file.to_string_lossy().into_owned(),
        ],
    };
    let result = ClangNativeExtractor::new(common::clang_bin()).extract(&cmd, 0);
    std::fs::remove_file(file).unwrap();
    result.unwrap()
}

fn virtual_targets(name: &str, code: &str) -> Vec<Vec<String>> {
    let shard = extract(name, code);
    let shards = std::slice::from_ref(&shard);
    let linked = link_whole_program(
        shards,
        &AnalysisConfig::default(),
        &solve_andersen_points_to(shards),
    );
    let mut by_site = BTreeMap::<(u32, u32), BTreeSet<String>>::new();
    for layer in linked.extra_edges {
        if layer.layer_id != EdgeLayer::IndirectCall.as_u32() {
            continue;
        }
        for (site, target) in layer.edges {
            let pos = shard.node_span[site as usize].start_byte;
            by_site
                .entry((pos, site))
                .or_default()
                .insert(shard.symbol_str(shard.node_sym[target as usize].0).into());
        }
    }
    by_site
        .into_values()
        .map(|s| s.into_iter().collect())
        .collect()
}

#[test]
fn pointers_and_reference_copies_preserve_exact_receivers() {
    let got = virtual_targets(
        "aliases",
        r#"
    struct B { virtual int f(){return 1;} };
    struct A:B { int f()override{return 2;} };
    struct D:A { int f()override{return 3;} };
    int run(B& unknown){
        A a; B* p=&a; auto q=p; B& r=*q;
        return p->f()+(*q).f()+r.f()+unknown.B::f()+unknown.f();
    }"#,
    );
    assert_eq!(
        got,
        [
            vec!["A::f"],
            vec!["A::f"],
            vec!["A::f"],
            vec!["B::f"],
            vec!["A::f", "B::f", "D::f"]
        ]
    );
}

#[test]
fn rebinding_escape_and_unknown_input_keep_feasible_overrides() {
    let got = virtual_targets(
        "escape",
        r#"
    struct B { virtual int f()=0; };
    struct A final:B { int f()override{return 1;} };
    struct D final:B { int f()override{return 2;} };
    void change(B*&);
    int run(B* other,bool flag){
        A a; D d; B* p=&a; if(flag)p=&d;
        B* q=&a; change(q);
        B* x=&a; B** pp=&x; *pp=&d;
        return p->f()+q->f()+x->f()+other->f();
    }"#,
    );
    assert_eq!(got, vec![vec!["A::f", "D::f"]; 4]);
}

#[test]
fn pure_intermediate_and_internal_linkage() {
    let got = virtual_targets(
        "internal",
        r#"
    namespace {
    struct I { virtual int f()=0; };
    struct M:I { int f() override=0; };
    struct A:M { int f()override{return 1;} };
    struct D:M { int f()override{return 2;} };
    int run(I& x){return x.f();}
    }"#,
    );
    assert_eq!(got.len(), 1);
    assert_eq!(got[0].len(), 2);
    for suffix in ["A::f", "D::f"] {
        assert!(got[0].iter().any(|s| s.ends_with(suffix)), "{got:?}");
    }
}

#[test]
fn control_initializers_and_attributed_statements_are_evaluated_once() {
    let s = extract(
        "statements",
        r#"
    int get();
    int run();
    int run() {
        if(int i=get();i) [[likely]] get();
        if(int j=get()) get();
        switch(int k=get();k){default:break;}
        while(int l=get()) break;
        for(; int m=get();) break;
        #pragma clang loop unroll(disable)
        for(int i=0;i<2;++i) get();
        return 0;
    }"#,
    );
    let sites: Vec<_> = s
        .call_sites
        .iter()
        .filter(|c| s.symbol_str(c.callee_sym) == "get")
        .collect();
    let positions: BTreeSet<_> = sites
        .iter()
        .map(|cs| s.node_span[cs.call_node as usize].start_byte)
        .collect();
    assert_eq!(positions.len(), 8);
    assert_eq!(sites.len(), 8);
    assert!(sites
        .iter()
        .all(|cs| s.node_flags[cs.enclosing_fn as usize] & NodeFlags::IS_DEFINITION != 0));
}

#[test]
fn nested_function_boundaries_do_not_depend_on_order_or_depth() {
    let path = std::env::temp_dir().join(format!("cpc-owner-{}.slab", std::process::id()));
    for pad in 0..16 {
        for reverse in [false, true] {
            for depth in 0..3 {
                for case in 0..4 {
                    let mut b = TuShardBuilder::with_capacity("sample.cpp", 48, 48);
                    let ty = b.intern("int ()");
                    let mut node = |kind, flags, name, pos| {
                        let sym = b.intern(name);
                        b.add_node(
                            kind,
                            flags,
                            sym,
                            ty,
                            Span {
                                file_id: 0,
                                start_byte: pos,
                                len: 1,
                            },
                        )
                    };
                    for _ in 0..pad {
                        node(NodeKind::BlockStmt, 0, "pad", 1);
                    }
                    let mut function = |inner| {
                        if inner {
                            node(NodeKind::MethodDecl, NodeFlags::IS_DEFINITION, "inner", 20)
                        } else {
                            node(
                                NodeKind::FunctionDecl,
                                NodeFlags::IS_DEFINITION,
                                "outer",
                                10,
                            )
                        }
                    };
                    let first = function(reverse);
                    let second = function(!reverse);
                    let (outer, inner) = if reverse {
                        (second, first)
                    } else {
                        (first, second)
                    };
                    let call = node(NodeKind::CallExpr, 0, "callee", 40);
                    let other = node(NodeKind::CallExpr, 0, "second", 41);
                    let blocks: Vec<_> = (0..depth)
                        .map(|i| node(NodeKind::BlockStmt, 0, "body", 30 + i))
                        .collect();
                    b.add_edge(EdgeLayer::Ast, outer, inner);
                    let mut parent = if case == 2 { outer } else { inner };
                    for block in blocks {
                        b.add_edge(EdgeLayer::Ast, parent, block);
                        parent = block;
                    }
                    b.add_edge(EdgeLayer::Ast, parent, call);
                    b.add_edge(EdgeLayer::Call, call, if case == 1 { inner } else { outer });
                    if case == 3 {
                        b.add_edge(EdgeLayer::Ast, outer, other);
                        b.add_edge(EdgeLayer::IndirectCall, other, inner);
                    }
                    merge_and_write_slab(&[b.finish()], &path).unwrap();
                    let g = MmapGraph::open(&path).unwrap();
                    let report = run_misra_cert_rules(&g, &[]);
                    drop(g);
                    std::fs::remove_file(&path).unwrap();
                    assert_eq!(
                        report.recursive_cycles,
                        usize::from(case != 0),
                        "{pad}/{reverse}/{depth}/{case}"
                    );
                    if case == 3 {
                        assert!(report.findings[0].message.contains("2 function"));
                    }
                }
            }
        }
    }
}

#[test]
fn included_definitions_keep_initializer_calls_without_a_fake_caller() {
    let name = format!("cpc-init-{}.inc", std::process::id());
    let path = std::env::temp_dir().join(&name);
    std::fs::write(
        &path,
        r#"
        extern int setting;
        inline int setting = read_setting();
        namespace { int local = read_setting(); }
        "#,
    )
    .unwrap();
    let s = extract(
        "globals",
        &format!("int read_setting() {{return 42;}}\n#include \"{name}\"\n"),
    );
    std::fs::remove_file(path).unwrap();
    let sites: Vec<_> = s
        .call_sites
        .iter()
        .filter(|cs| s.symbol_str(cs.callee_sym) == "read_setting")
        .collect();
    assert_eq!(sites.len(), 2);
    assert!(sites.iter().all(|cs| cs.enclosing_fn == u32::MAX));
}

#[test]
fn value_receivers_exclude_subclasses_but_references_keep_them() {
    let got = virtual_targets(
        "value-receivers",
        r#"
    struct B { virtual int f(){return 0;} };
    struct A:B { int f()override{return 1;} };
    struct D:A { int f()override{return 2;} };
    struct E:B { int f()override{return 3;} };
    A make();
    A& borrow();
    struct Box { A item; A& ref; };
    int run(Box& box){
        return make().f()+borrow().f()+box.item.f()+box.ref.f();
    }"#,
    );
    assert_eq!(
        got,
        [
            vec!["A::f"],
            vec!["A::f", "D::f"],
            vec!["A::f"],
            vec!["A::f", "D::f"]
        ]
    );
}

#[test]
fn template_instantiations_share_only_their_own_pattern() {
    let shard = extract(
        "origins",
        r#"
    struct A { virtual int f(){ return 1; } };
    struct D:A { int f()override{ return 2; } };
    struct Plain { int f(){ return 3; } };
    template<class T> int invoke(){ return T{}.f(); }
    template<class T> int unused(T& t){ return t.f(); }
    int test(){ return invoke<A>() + invoke<D>() + invoke<Plain>(); }
    "#,
    );
    let mut groups = BTreeMap::new();
    for call in &shard.call_sites {
        if let Some((id, instantiated)) = call.template_origin() {
            let kind = if call.is_indirect == 0 {
                "direct"
            } else {
                call.dispatch_kind()
            };
            groups
                .entry(id)
                .or_insert_with(Vec::new)
                .push((instantiated, kind));
        }
    }
    let mut actual: Vec<_> = groups.into_values().collect();
    for row in &mut actual {
        row.sort_unstable();
    }
    actual.sort_unstable();
    assert_eq!(
        actual,
        [
            vec![(false, "dependent")],
            vec![
                (false, "dependent"),
                (true, "direct"),
                (true, "virtual"),
                (true, "virtual")
            ],
        ]
    );
}

#[test]
fn member_pointer_arguments_follow_forwarding_without_crossing_specializations() {
    let got = virtual_targets(
        "member-parameters",
        r#"
    struct A {
        int first(){return 1;}
        virtual int second(){return 2;}
        int unused(){return 3;}
    };
    struct D:A { int second()override{return 4;} };
    struct B { int other(){return 5;} };
    template<class T> int inner(T* p, int (T::*fn)()){return (p->*fn)();}
    template<class T> int outer(T* p, int (T::*fn)()){return inner(p, fn);}
    int run(A* a, B* b) {
        return outer(a,&A::first)+outer(a,&A::second)+outer(b,&B::other);
    }
    int separate(A& a, int (A::*p)()){return (a.*p)();}
    int test(A& a){return separate(a, &A::first);}
    "#,
    );
    // Separate call nodes even when both specializations share one source span.
    assert_eq!(
        got,
        [
            vec!["A::first", "A::second", "D::second"],
            vec!["B::other"],
            vec!["A::first"]
        ]
    );
}

#[test]
fn scalar_destruction_is_not_a_missing_method() {
    let s = extract(
        "destructors",
        r#"
    struct X { ~X(){} };
    struct Wrap { X x; };
    template<class T> void destroy(T* x) { x->~T(); }
    void run(int* a, X* b, Wrap* c){ destroy(a); destroy(b); destroy(c); }
    "#,
    );
    let mut origins: Vec<_> = s
        .call_sites
        .iter()
        .filter(|c| matches!(c.template_origin(), Some((_, true))))
        .map(|c| c.callee_origin())
        .collect();
    origins.sort_unstable();
    assert_eq!(
        origins,
        [
            "definition_in_tu",
            "implicit_destructor",
            "pseudo_destructor"
        ]
    );
}

#[test]
fn reassigned_member_argument_does_not_reuse_original_binding() {
    let got = virtual_targets(
        "reassigned-member",
        r#"
    struct A { int first(){return 1;} int other(){return 2;} };
    int invoke(A& a, int (A::*p)()){p = &A::other; return (a.*p)();}
    int run(A& a){return invoke(a,&A::first);}
    "#,
    );
    assert!(!got.iter().flatten().any(|s| s == "A::first"));
}

#[test]
fn uninstantiated_override_is_not_a_concrete_member_pointer_target() {
    let got = virtual_targets(
        "dependent-override",
        r#"
    struct Base { virtual int value() = 0; };
    template<class T> struct Unused : Base { int value()override{return T::k;} };
    struct Actual : Base { int value()override{return 4;} };
    int invoke(Base* x, int (Base::*p)()) { return (x->*p)(); }
    int run(Actual* x) { return invoke(x, &Base::value); }
    "#,
    );
    assert_eq!(got, [vec!["Actual::value"]]);
}
