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

#[test]
fn p2_struct_callback_register_reregister_reset_and_object_isolation() {
    use cpg_builder::{CallArgMeta, PtrConstraint};

    let mut b = TuShardBuilder::with_capacity("cb_struct.c", 64, 64);
    let sym_ty = b.intern("void ()");
    let sym_f1 = b.intern("f1");
    let sym_f2 = b.intern("f2");
    let sym_f3 = b.intern("f3");
    let sym_reg = b.intern("reg");
    let sym_reset = b.intern("reset");
    let sym_main = b.intern("main");
    let sym_obj = b.intern("obj");
    let sym_cb = b.intern("cb");
    let sym_null = b.intern("__null");
    let sym_a = b.intern("a");
    let sym_b = b.intern("b");
    let sym_amp_a = b.intern("&a");
    let sym_amp_b = b.intern("&b");
    let sym_a_cb = b.intern("a.cb");
    let sym_b_cb = b.intern("b.cb");

    let f1 = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION | NodeFlags::IS_STATIC, sym_f1, sym_ty, Span { file_id: 1, start_byte: 0, len: 5 });
    let f2 = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION | NodeFlags::IS_STATIC, sym_f2, sym_ty, Span { file_id: 1, start_byte: 10, len: 5 });
    let f3 = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION | NodeFlags::IS_STATIC, sym_f3, sym_ty, Span { file_id: 1, start_byte: 20, len: 5 });

    // void reg(Obj *obj, Fn cb) { obj->cb = cb; }
    let reg_fn = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION | NodeFlags::IS_STATIC, sym_reg, sym_ty, Span { file_id: 1, start_byte: 30, len: 20 });
    let reg_p0 = b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, sym_obj, sym_ty, Span { file_id: 1, start_byte: 32, len: 3 });
    let reg_p1 = b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, sym_cb, sym_ty, Span { file_id: 1, start_byte: 36, len: 2 });
    b.add_edge(EdgeLayer::Ast, reg_fn, reg_p0);
    b.add_edge(EdgeLayer::Ast, reg_fn, reg_p1);
    let reg_store = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, sym_cb, SymbolId::NONE, Span { file_id: 1, start_byte: 40, len: 8 });
    b.add_ptr_constraint(PtrConstraint {
        node_id: reg_store.0,
        enclosing_fn: reg_fn.0,
        lhs_sym: sym_obj.0,
        rhs_sym: sym_cb.0,
        field_sym: sym_cb.0,
        kind: 6,
        _pad: [0; 3],
    });

    // void reset(Obj *obj) { obj->cb = NULL; }
    let reset_fn = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION | NodeFlags::IS_STATIC, sym_reset, sym_ty, Span { file_id: 1, start_byte: 60, len: 20 });
    let reset_p0 = b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, sym_obj, sym_ty, Span { file_id: 1, start_byte: 62, len: 3 });
    b.add_edge(EdgeLayer::Ast, reset_fn, reset_p0);
    let reset_store = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, sym_cb, SymbolId::NONE, Span { file_id: 1, start_byte: 70, len: 8 });
    b.add_ptr_constraint(PtrConstraint {
        node_id: reset_store.0,
        enclosing_fn: reset_fn.0,
        lhs_sym: sym_obj.0,
        rhs_sym: sym_null.0,
        field_sym: sym_cb.0,
        kind: 6,
        _pad: [0; 3],
    });

    // main:
    //   reg(&a, f1); reg(&b, f2); a.cb(); b.cb();
    //   reg(&a, f3); a.cb();
    //   reset(&a); a.cb(); b.cb();
    let main_fn = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, sym_main, sym_ty, Span { file_id: 1, start_byte: 100, len: 200 });

    let mk_reg_call = |b: &mut TuShardBuilder, off: u32, obj_sym: SymbolId, fn_sym: SymbolId| {
        let c = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, sym_reg, SymbolId::NONE, Span { file_id: 1, start_byte: off, len: 8 });
        b.add_edge(EdgeLayer::Call, c, reg_fn);
        b.add_call_site(CallSiteMeta {
            call_node: c.0, enclosing_fn: main_fn.0, callee_sym: sym_reg.0,
            arg0_sym: obj_sym.0, arg1_sym: fn_sym.0, arg2_sym: SymbolId::NONE.0,
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            is_indirect: 0, _pad: [0; 7],
        });
        b.add_call_arg(CallArgMeta { call_node: c.0, arg_node: c.0, arg_sym: obj_sym.0, arg_index: 0, arg_int: NO_INT_VAL, _pad: [0; 2] });
        b.add_call_arg(CallArgMeta { call_node: c.0, arg_node: c.0, arg_sym: fn_sym.0, arg_index: 1, arg_int: NO_INT_VAL, _pad: [0; 2] });
        c
    };
    let mk_ind_call = |b: &mut TuShardBuilder, off: u32, callee: SymbolId| {
        let c = b.add_node(NodeKind::CallExpr, NodeFlags::IS_INDIRECT, callee, SymbolId::NONE, Span { file_id: 1, start_byte: off, len: 6 });
        b.add_call_site(CallSiteMeta {
            call_node: c.0, enclosing_fn: main_fn.0, callee_sym: callee.0,
            arg0_sym: SymbolId::NONE.0, arg1_sym: SymbolId::NONE.0, arg2_sym: SymbolId::NONE.0,
            arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
            is_indirect: 1, _pad: [0; 7],
        });
        c
    };

    let _ = (f1, f2, f3, sym_a, sym_b);
    mk_reg_call(&mut b, 110, sym_amp_a, sym_f1);
    mk_reg_call(&mut b, 120, sym_amp_b, sym_f2);
    let call_a1 = mk_ind_call(&mut b, 130, sym_a_cb);
    let call_b1 = mk_ind_call(&mut b, 140, sym_b_cb);
    mk_reg_call(&mut b, 150, sym_amp_a, sym_f3);
    let call_a2 = mk_ind_call(&mut b, 160, sym_a_cb);

    let c_rst = b.add_node(NodeKind::CallExpr, NodeFlags::NONE, sym_reset, SymbolId::NONE, Span { file_id: 1, start_byte: 170, len: 8 });
    b.add_edge(EdgeLayer::Call, c_rst, reset_fn);
    b.add_call_site(CallSiteMeta {
        call_node: c_rst.0, enclosing_fn: main_fn.0, callee_sym: sym_reset.0,
        arg0_sym: sym_amp_a.0, arg1_sym: SymbolId::NONE.0, arg2_sym: SymbolId::NONE.0,
        arg0_int: NO_INT_VAL, arg1_int: NO_INT_VAL, arg2_int: NO_INT_VAL,
        is_indirect: 0, _pad: [0; 7],
    });
    b.add_call_arg(CallArgMeta { call_node: c_rst.0, arg_node: c_rst.0, arg_sym: sym_amp_a.0, arg_index: 0, arg_int: NO_INT_VAL, _pad: [0; 2] });

    let call_a3 = mk_ind_call(&mut b, 180, sym_a_cb);
    let call_b2 = mk_ind_call(&mut b, 190, sym_b_cb);

    let shard = b.finish();
    let cfg = AnalysisConfig::default();
    let andersen = solve_andersen_points_to(std::slice::from_ref(&shard));
    let linked = link_whole_program(std::slice::from_ref(&shard), &cfg, &andersen);
    let slab = std::env::temp_dir().join(format!(
        "cpg_round2_p2_cb_{}.cpgslab",
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    merge_and_write_slab_with_extras(std::slice::from_ref(&shard), &linked.extra_nodes, &linked.extra_edges, &slab).unwrap();
    let g = MmapGraph::open(&slab).unwrap();
    let syms = g.node_syms();
    let ind_csr = g.edge_layer(EdgeLayer::IndirectCall).expect("IndirectCall layer");
    let targets_of = |n: cpg_core::NodeId| -> Vec<String> {
        let mut out: Vec<String> = ind_csr
            .neighbors(n)
            .iter()
            .map(|v| g.symbol_str(syms[v.0 as usize]).to_string())
            .collect();
        out.sort();
        out
    };

    assert_eq!(targets_of(call_a1), vec!["f1"], "a.cb after reg(&a, f1)");
    assert_eq!(targets_of(call_b1), vec!["f2"], "b.cb isolated from a.cb");
    assert_eq!(targets_of(call_a2), vec!["f3"], "a.cb replaced after reg(&a, f3)");
    assert!(targets_of(call_a3).is_empty(), "a.cb cleared after reset(&a)");
    assert_eq!(targets_of(call_b2), vec!["f2"], "b.cb unaffected by reset(&a)");

    let _ = std::fs::remove_file(&slab);
}

#[test]
fn p3_conditional_null_assignment_vs_correlated_branch() {
    use cpg_analysis::run_path_sensitive_checks;
    use cpg_builder::{GuardMeta, PathCondMeta};

    let build_case = |correlated_safe: bool| {
        let mut b = TuShardBuilder::with_capacity("p3_cond_null.c", 32, 32);
        let sym_fn = b.intern("f");
        let sym_ty = b.intern("int ()");
        let sym_p = b.intern("p");
        let sym_cond = b.intern("cond");
        let sym_null = b.intern("NULL");

        let fn_n = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, sym_fn, sym_ty, Span { file_id: 1, start_byte: 0, len: 100 });
        let if1 = b.add_node(NodeKind::IfStmt, NodeFlags::NONE, sym_cond, SymbolId::NONE, Span { file_id: 1, start_byte: 10, len: 20 });
        let null_assign = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, sym_p, SymbolId::NONE, Span { file_id: 1, start_byte: 20, len: 8 });
        let if2 = b.add_node(NodeKind::IfStmt, NodeFlags::NONE, sym_cond, SymbolId::NONE, Span { file_id: 1, start_byte: 40, len: 20 });
        let deref = b.add_node(NodeKind::UnaryOp, NodeFlags::NONE, sym_p, SymbolId::NONE, Span { file_id: 1, start_byte: 50, len: 4 });

        b.add_edge(EdgeLayer::Ast, fn_n, if1);
        b.add_edge(EdgeLayer::Ast, if1, null_assign);
        b.add_edge(EdgeLayer::Ast, fn_n, if2);
        b.add_edge(EdgeLayer::Ast, if2, deref);

        b.add_edge(EdgeLayer::Cfg, fn_n, if1);
        b.add_edge(EdgeLayer::Cfg, if1, null_assign);
        b.add_edge(EdgeLayer::Cfg, if1, if2);
        b.add_edge(EdgeLayer::Cfg, null_assign, if2);
        b.add_edge(EdgeLayer::Cfg, if2, deref);

        // `if (cond) p = NULL;` -> cond != 0 on edge (if1 -> null_assign)
        b.add_path_cond(PathCondMeta {
            const_val: 0,
            branch_node: if1.0,
            target_node: null_assign.0,
            enclosing_fn: fn_n.0,
            lhs_sym: sym_cond.0,
            rhs_sym: SymbolId::NONE.0,
            op: 6, // truthy (cond != 0)
            is_true_branch: 1,
            _pad: [0; 2],
        });
        if correlated_safe {
            // `if (!cond) *p;` -> cond == 0 on edge (if2 -> deref)
            b.add_path_cond(PathCondMeta {
                const_val: 0,
                branch_node: if2.0,
                target_node: deref.0,
                enclosing_fn: fn_n.0,
                lhs_sym: sym_cond.0,
                rhs_sym: SymbolId::NONE.0,
                op: 7, // falsy (cond == 0)
                is_true_branch: 1,
                _pad: [0; 2],
            });
        }

        b.add_guard_meta(GuardMeta {
            const_val: 0,
            node_id: null_assign.0,
            enclosing_fn: fn_n.0,
            var_sym: sym_p.0,
            aux_sym: sym_null.0,
            kind: 7,
            is_guarded: 0,
            _pad: [0; 6],
        });
        b.add_guard_meta(GuardMeta {
            const_val: 0,
            node_id: deref.0,
            enclosing_fn: fn_n.0,
            var_sym: sym_p.0,
            aux_sym: SymbolId::NONE.0,
            kind: 2,
            is_guarded: 0,
            _pad: [0; 6],
        });

        let shard = b.finish();
        let andersen = solve_andersen_points_to(std::slice::from_ref(&shard));
        let summaries = cpg_analysis::compute_function_summaries(std::slice::from_ref(&shard));
        run_path_sensitive_checks(std::slice::from_ref(&shard), &andersen, &summaries, &["test.c".to_string()])
    };

    let bad = build_case(false);
    assert!(
        bad.findings.iter().any(|f| f.rule_id == "CWE-476-NULL-DEREF"),
        "unguarded deref after conditional `p = NULL` must report CWE-476-NULL-DEREF"
    );

    let safe = build_case(true);
    assert!(
        !safe.findings.iter().any(|f| f.rule_id == "CWE-476-NULL-DEREF"),
        "correlated `if (cond) p = NULL; if (!cond) *p;` must NOT report CWE-476-NULL-DEREF"
    );
}

#[test]
fn p3_switch_default_div_zero_vs_case_zero_guard() {
    use cpg_analysis::run_path_sensitive_checks;
    use cpg_builder::{GuardMeta, PathCondMeta};
    use cpg_io::Confidence;

    let build_switch = |case_val: i64| {
        let mut b = TuShardBuilder::with_capacity("p3_switch_dz.c", 32, 32);
        let sym_fn = b.intern("f");
        let sym_ty = b.intern("int ()");
        let sym_mode = b.intern("mode");

        let fn_n = b.add_node(NodeKind::FunctionDecl, NodeFlags::IS_DEFINITION, sym_fn, sym_ty, Span { file_id: 1, start_byte: 0, len: 100 });
        let sw_n = b.add_node(NodeKind::SwitchStmt, NodeFlags::NONE, sym_mode, SymbolId::NONE, Span { file_id: 1, start_byte: 10, len: 80 });
        let def_div = b.add_node(NodeKind::BinaryOp, NodeFlags::NONE, sym_mode, SymbolId::NONE, Span { file_id: 1, start_byte: 50, len: 10 });

        b.add_edge(EdgeLayer::Ast, fn_n, sw_n);
        b.add_edge(EdgeLayer::Ast, sw_n, def_div);
        b.add_edge(EdgeLayer::Cfg, fn_n, sw_n);
        b.add_edge(EdgeLayer::Cfg, sw_n, def_div);

        // default: branch has `mode != case_val`
        b.add_path_cond(PathCondMeta {
            const_val: case_val,
            branch_node: sw_n.0,
            target_node: def_div.0,
            enclosing_fn: fn_n.0,
            lhs_sym: sym_mode.0,
            rhs_sym: SymbolId::NONE.0,
            op: 5, // !=
            is_true_branch: 1,
            _pad: [0; 2],
        });
        b.add_guard_meta(GuardMeta {
            const_val: NO_INT_VAL,
            node_id: def_div.0,
            enclosing_fn: fn_n.0,
            var_sym: sym_mode.0,
            aux_sym: SymbolId::NONE.0,
            kind: 3, // DivZero
            is_guarded: if case_val == 0 { 1 } else { 0 },
            _pad: [0; 6],
        });

        let shard = b.finish();
        let andersen = solve_andersen_points_to(std::slice::from_ref(&shard));
        let summaries = cpg_analysis::compute_function_summaries(std::slice::from_ref(&shard));
        run_path_sensitive_checks(std::slice::from_ref(&shard), &andersen, &summaries, &["test.c".to_string()])
    };

    let bad = build_switch(1);
    let bad_dz: Vec<_> = bad.findings.iter().filter(|f| f.rule_id == "CWE-369-DIV-ZERO").collect();
    assert_eq!(bad_dz.len(), 1, "switch default without case 0 must report CWE-369-DIV-ZERO");
    assert_ne!(bad_dz[0].confidence, Confidence::Low, "switch default without case 0 must have May/Must confidence (not filtered in bug-only)");

    let safe = build_switch(0);
    assert!(
        !safe.findings.iter().any(|f| f.rule_id == "CWE-369-DIV-ZERO"),
        "switch default with case 0 handled must NOT report CWE-369-DIV-ZERO"
    );
}
