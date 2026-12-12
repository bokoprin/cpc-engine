use cpg_analysis::{link_whole_program, solve_andersen_points_to, AnalysisConfig};
use cpg_builder::{
    merge_and_write_slab_with_extras, CallSiteMeta, SymbolUsrMeta, TuShard, TuShardBuilder,
    NO_INT_VAL,
};
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeKind, Span, SymbolId};
use std::collections::BTreeSet;

fn make_internal_and_external_shard(
    tu_name: &str,
    header_file_id: u32,
    tu_file_id: u32,
    own_internal_name: &str,
    define_external: bool,
) -> TuShard {
    let mut b = TuShardBuilder::with_capacity(tu_name, 32, 32);

    let sym_same = b.intern("same");
    let sym_own = b.intern(own_internal_name);
    let sym_ext = b.intern("ext_shared");
    let sym_caller = b.intern(if define_external { "caller_b" } else { "caller_a" });
    let sym_ty = b.intern("int ()");
    // Deliberately use the exact same colliding raw Clang USR for `same` in both TUs.
    let sym_colliding_usr = b.intern("c:common.h@F@same");
    let sym_own_usr = b.intern(&format!("c:{tu_name}@F@{own_internal_name}"));
    let sym_ext_usr = b.intern("c:@F@ext_shared");
    let sym_scoped_same = b.intern(&format!("{tu_name}::same"));
    let sym_scoped_own = b.intern(&format!("{tu_name}::{own_internal_name}"));

    // 0: static inline int same() in header_file_id
    let same_fn = b.add_node(
        NodeKind::FunctionDecl,
        NodeFlags::IS_DEFINITION | NodeFlags::IS_STATIC,
        sym_same,
        sym_ty,
        Span { file_id: header_file_id, start_byte: 0, len: 10 },
    );
    b.add_symbol_usr(SymbolUsrMeta {
        node_id: same_fn.0,
        usr_sym: sym_colliding_usr.0,
        scoped_sym: sym_scoped_same.0,
        is_static: 1,
        _pad: [0; 3],
    });

    // 1: distinct internal function in TU
    let own_fn = b.add_node(
        NodeKind::FunctionDecl,
        NodeFlags::IS_DEFINITION | NodeFlags::IS_STATIC,
        sym_own,
        sym_ty,
        Span { file_id: tu_file_id, start_byte: 10, len: 10 },
    );
    b.add_symbol_usr(SymbolUsrMeta {
        node_id: own_fn.0,
        usr_sym: sym_own_usr.0,
        scoped_sym: sym_scoped_own.0,
        is_static: 1,
        _pad: [0; 3],
    });

    // 2: external function (prototype in TU A, definition in TU B)
    let ext_flags = if define_external {
        NodeFlags::IS_DEFINITION
    } else {
        NodeFlags::NONE
    };
    let ext_fn = b.add_node(
        NodeKind::FunctionDecl,
        ext_flags,
        sym_ext,
        sym_ty,
        Span { file_id: tu_file_id, start_byte: 20, len: 10 },
    );
    b.add_symbol_usr(SymbolUsrMeta {
        node_id: ext_fn.0,
        usr_sym: sym_ext_usr.0,
        scoped_sym: sym_ext.0,
        is_static: 0,
        _pad: [0; 3],
    });

    // 3: caller function
    let caller_fn = b.add_node(
        NodeKind::FunctionDecl,
        NodeFlags::IS_DEFINITION,
        sym_caller,
        sym_ty,
        Span { file_id: tu_file_id, start_byte: 30, len: 10 },
    );

    // 4: call to `same`
    let call_same = b.add_node(
        NodeKind::CallExpr,
        NodeFlags::NONE,
        sym_same,
        SymbolId::NONE,
        Span { file_id: tu_file_id, start_byte: 40, len: 6 },
    );
    b.add_edge(EdgeLayer::Call, call_same, same_fn);
    b.add_symbol_usr(SymbolUsrMeta {
        node_id: call_same.0,
        usr_sym: sym_colliding_usr.0,
        scoped_sym: sym_same.0,
        is_static: 1,
        _pad: [0; 3],
    });
    b.add_call_site(CallSiteMeta {
        call_node: call_same.0,
        enclosing_fn: caller_fn.0,
        callee_sym: sym_same.0,
        arg0_sym: SymbolId::NONE.0,
        arg1_sym: SymbolId::NONE.0,
        arg2_sym: SymbolId::NONE.0,
        arg0_int: NO_INT_VAL,
        arg1_int: NO_INT_VAL,
        arg2_int: NO_INT_VAL,
        is_indirect: 0,
        _pad: [0; 7],
    });

    // 5: call to own distinct internal function
    let call_own = b.add_node(
        NodeKind::CallExpr,
        NodeFlags::NONE,
        sym_own,
        SymbolId::NONE,
        Span { file_id: tu_file_id, start_byte: 50, len: 6 },
    );
    b.add_edge(EdgeLayer::Call, call_own, own_fn);
    b.add_symbol_usr(SymbolUsrMeta {
        node_id: call_own.0,
        usr_sym: sym_own_usr.0,
        scoped_sym: sym_own.0,
        is_static: 1,
        _pad: [0; 3],
    });
    b.add_call_site(CallSiteMeta {
        call_node: call_own.0,
        enclosing_fn: caller_fn.0,
        callee_sym: sym_own.0,
        arg0_sym: SymbolId::NONE.0,
        arg1_sym: SymbolId::NONE.0,
        arg2_sym: SymbolId::NONE.0,
        arg0_int: NO_INT_VAL,
        arg1_int: NO_INT_VAL,
        arg2_int: NO_INT_VAL,
        is_indirect: 0,
        _pad: [0; 7],
    });

    // 6: call to external function (cross-TU when !define_external)
    let call_ext = b.add_node(
        NodeKind::CallExpr,
        NodeFlags::NONE,
        sym_ext,
        SymbolId::NONE,
        Span { file_id: tu_file_id, start_byte: 60, len: 6 },
    );
    b.add_edge(EdgeLayer::Call, call_ext, ext_fn);
    b.add_symbol_usr(SymbolUsrMeta {
        node_id: call_ext.0,
        usr_sym: sym_ext_usr.0,
        scoped_sym: sym_ext.0,
        is_static: 0,
        _pad: [0; 3],
    });
    b.add_call_site(CallSiteMeta {
        call_node: call_ext.0,
        enclosing_fn: caller_fn.0,
        callee_sym: sym_ext.0,
        arg0_sym: SymbolId::NONE.0,
        arg1_sym: SymbolId::NONE.0,
        arg2_sym: SymbolId::NONE.0,
        arg0_int: NO_INT_VAL,
        arg1_int: NO_INT_VAL,
        arg2_int: NO_INT_VAL,
        is_indirect: 0,
        _pad: [0; 7],
    });

    b.finish()
}

fn collect_call_edges(shards: &[TuShard], tag: &str) -> BTreeSet<(u32, String, u32, String, bool)> {
    let cfg = AnalysisConfig::default();
    let andersen = solve_andersen_points_to(shards);
    let linked = link_whole_program(shards, &cfg, &andersen);
    let slab = std::env::temp_dir().join(format!(
        "cpg_round2_p0_{}_{}.cpgslab",
        tag,
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    merge_and_write_slab_with_extras(shards, &linked.extra_nodes, &linked.extra_edges, &slab)
        .unwrap();
    let g = MmapGraph::open(&slab).unwrap();
    let kinds = g.node_kinds();
    let flags = g.node_flags();
    let syms = g.node_syms();
    let spans = g.node_spans();
    let call_csr = g.edge_layer(EdgeLayer::Call).expect("Call edge layer");
    let mut edges = BTreeSet::new();
    for u in 0..g.num_nodes() {
        if kinds[u] != NodeKind::CallExpr.as_u8() {
            continue;
        }
        let u_file = spans[u].file_id;
        let u_sym = g.symbol_str(syms[u]).to_string();
        for &v in call_csr.neighbors(cpg_core::NodeId(u as u32)) {
            let vi = v.0 as usize;
            let v_file = spans[vi].file_id;
            let v_sym = g.symbol_str(syms[vi]).to_string();
            let v_def = (flags[vi] & NodeFlags::IS_DEFINITION) != 0;
            edges.insert((u_file, u_sym.clone(), v_file, v_sym, v_def));
        }
    }
    let _ = std::fs::remove_file(&slab);
    edges
}

#[test]
fn p0_internal_linkage_order_invariance_and_external_link() {
    // Distinct file IDs: 1 = one.c, 2 = a/common.h, 3 = two.c, 4 = b/common.h
    let forward = collect_call_edges(
        &[
            make_internal_and_external_shard("one.c", 2, 1, "helper_a", false),
            make_internal_and_external_shard("two.c", 4, 3, "helper_b", true),
        ],
        "fwd",
    );
    let reverse = collect_call_edges(
        &[
            make_internal_and_external_shard("two.c", 4, 3, "helper_b", true),
            make_internal_and_external_shard("one.c", 2, 1, "helper_a", false),
        ],
        "rev",
    );

    assert_eq!(forward, reverse, "call graph must be invariant to TU order");

    // 1. Same-name internal functions stay strictly isolated to their own TU's header.
    let same_edges: Vec<_> = forward
        .iter()
        .filter(|(_, u_sym, _, _, _)| u_sym == "same")
        .collect();
    assert_eq!(
        same_edges,
        vec![
            &(1, "same".to_string(), 2, "same".to_string(), true),
            &(3, "same".to_string(), 4, "same".to_string(), true),
        ],
        "same-name internal functions must not cross-link across TUs"
    );

    // 2. Distinct internal functions resolve cleanly within their own TU.
    assert!(forward.contains(&(1, "helper_a".to_string(), 1, "helper_a".to_string(), true)));
    assert!(forward.contains(&(3, "helper_b".to_string(), 3, "helper_b".to_string(), true)));

    // 3. External function declared in one.c links across TUs to its definition in two.c.
    assert!(
        forward.contains(&(1, "ext_shared".to_string(), 3, "ext_shared".to_string(), true)),
        "external function call from one.c must link to definition in two.c"
    );
}
