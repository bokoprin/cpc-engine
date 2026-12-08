use cpg_builder::{
    merge_and_write_slab, parse_compile_commands, CallArgMeta, CompileCommand, FieldLayoutMeta,
    PathCondMeta, RaiiDtorMeta, SymbolUsrMeta, TuCache, TuDiskCache, TuShardBuilder, TypeLayoutMeta,
};
use cpg_core::algo::{
    build_reverse_csr, count_nodes_by_kind, filter_nodes_by_kind, reachable_from,
    reachable_from_parallel,
};
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeId, NodeKind, Span};
use std::path::PathBuf;

#[test]
fn roundtrip_multi_tu_merge_and_mmap_read() {
    let mut b0 = TuShardBuilder::with_capacity("a.cpp", 8, 8);
    let sym_main = b0.intern("main");
    let sym_foo = b0.intern("foo");
    let ty_int = b0.intern("int");

    let n0 = b0.add_node(
        NodeKind::FunctionDecl,
        NodeFlags::IS_DEFINITION,
        sym_main,
        ty_int,
        Span { file_id: 0, start_byte: 0, len: 20 },
    );
    let n1 = b0.add_node(
        NodeKind::CallExpr,
        NodeFlags::NONE,
        sym_foo,
        ty_int,
        Span { file_id: 0, start_byte: 24, len: 5 },
    );
    b0.add_edge(EdgeLayer::Ast, n0, n1);
    b0.add_edge(EdgeLayer::Cfg, n0, n1);

    let mut b1 = TuShardBuilder::with_capacity("b.cpp", 8, 8);
    let sym_foo_b = b1.intern("foo");
    let ty_int_b = b1.intern("int");
    let m0 = b1.add_node(
        NodeKind::FunctionDecl,
        NodeFlags::IS_DEFINITION,
        sym_foo_b,
        ty_int_b,
        Span { file_id: 1, start_byte: 0, len: 18 },
    );
    let m1 = b1.add_node(
        NodeKind::ReturnStmt,
        NodeFlags::NONE,
        sym_foo_b,
        ty_int_b,
        Span { file_id: 1, start_byte: 20, len: 8 },
    );
    b1.add_edge(EdgeLayer::Cfg, m0, m1);

    let shards = vec![b0.finish(), b1.finish()];
    let slab_path = std::env::temp_dir().join("cpg_roundtrip_test_v2.cpgslab");
    let stats = merge_and_write_slab(&shards, &slab_path).unwrap();

    assert_eq!(stats.num_nodes, 4);
    assert_eq!(stats.num_symbols, 3);
    assert_eq!(stats.num_edges, 3);

    let g = MmapGraph::open(&slab_path).unwrap();
    assert_eq!(g.symbol_str(g.node_syms()[0]), "main");
    assert_eq!(g.symbol_str(g.node_syms()[1]), "foo");
    assert_eq!(g.node_syms()[1], g.node_syms()[2]);

    let ast = g.edge_layer(EdgeLayer::Ast).unwrap();
    assert_eq!(ast.neighbors(NodeId(0)), &[NodeId(1)]);

    let rev_cfg = build_reverse_csr(g.edge_layer(EdgeLayer::Cfg).unwrap());
    assert_eq!(rev_cfg.as_view().neighbors(NodeId(1)), &[NodeId(0)]);
    assert_eq!(rev_cfg.as_view().neighbors(NodeId(3)), &[NodeId(2)]);

    assert_eq!(count_nodes_by_kind(&g, NodeKind::FunctionDecl), 2);
    assert_eq!(filter_nodes_by_kind(&g, NodeKind::CallExpr), vec![NodeId(1)]);
    assert_eq!(
        reachable_from(&g, EdgeLayer::Cfg, &[NodeId(0)]),
        reachable_from_parallel(&g, EdgeLayer::Cfg, &[NodeId(0)])
    );

    let _ = std::fs::remove_file(&slab_path);
}

#[test]
fn compile_commands_and_disk_cache_roundtrip() {
    let json = r#"[
        {"directory": "/repo/build", "file": "/repo/src/a.cpp", "arguments": ["clang++", "-std=c++23", "-O2"]},
        {"directory": "/repo/build", "file": "/repo/src/b.cpp", "command": "clang++ -std=c++23 -Wall -c b.cpp"}
    ]"#;
    let cmds = parse_compile_commands(json).unwrap();
    assert_eq!(cmds.len(), 2);
    assert_eq!(cmds[0].arguments, vec!["clang++", "-std=c++23", "-O2"]);
    assert_eq!(cmds[1].arguments[0], "clang++");

    let cache_dir = std::env::temp_dir().join("cpg_disk_cache_test");
    let _ = std::fs::remove_dir_all(&cache_dir);
    let cache = TuDiskCache::open(&cache_dir).unwrap();

    let mut b = TuShardBuilder::with_capacity("a.cpp", 4, 4);
    let s = b.intern("hello");
    let n0 = b.add_node(NodeKind::FunctionDecl, 0, s, s, Span::default());
    let n1 = b.add_node(NodeKind::ReturnStmt, 0, s, s, Span::default());
    b.add_edge(EdgeLayer::Cfg, n0, n1);
    let shard = b.finish();

    let digest = TuCache::hash_tu(&CompileCommand {
        directory: PathBuf::from("."),
        file: PathBuf::from("nonexistent_a.cpp"),
        arguments: vec!["-O2".into()],
    })
    .unwrap();

    assert!(cache.load(&digest).unwrap().is_none());
    cache.save(&digest, &shard).unwrap();
    let loaded = cache.load(&digest).unwrap().unwrap();
    assert_eq!(loaded.num_nodes(), 2);
    assert_eq!(loaded.symbol_bytes(0), b"hello");
    assert_eq!(loaded.edges.len(), 1);

    let _ = std::fs::remove_dir_all(&cache_dir);
}

#[test]
fn tushard4_metadata_header_cache_and_quoted_compile_commands() {
    let json = r#"[
        {"directory": "/repo/build", "file": "/repo/src/c.cpp", "command": "clang++ -I\"/path with space/inc\" -DFOO=\"bar baz\" -c c.cpp"}
    ]"#;
    let cmds = parse_compile_commands(json).unwrap();
    assert_eq!(cmds.len(), 1);
    assert_eq!(cmds[0].arguments[0], "clang++");
    assert_eq!(cmds[0].arguments[1], "-I/path with space/inc");
    assert_eq!(cmds[0].arguments[2], "-DFOO=bar baz");

    let tmp_proj = std::env::temp_dir().join("cpg_hdr_hash_test");
    let _ = std::fs::remove_dir_all(&tmp_proj);
    std::fs::create_dir_all(&tmp_proj).unwrap();
    let hdr = tmp_proj.join("defs.h");
    let src = tmp_proj.join("main.c");
    std::fs::write(&hdr, "#define BUF_SZ 16\n").unwrap();
    std::fs::write(&src, "#include \"defs.h\"\nint main() { return BUF_SZ; }\n").unwrap();

    let cmd = CompileCommand {
        directory: tmp_proj.clone(),
        file: src.clone(),
        arguments: vec!["clang".into(), format!("-I{}", tmp_proj.display())],
    };
    let h1 = TuCache::hash_tu(&cmd).unwrap();
    std::fs::write(&hdr, "#define BUF_SZ 32\n").unwrap();
    let h2 = TuCache::hash_tu(&cmd).unwrap();
    assert_ne!(h1, h2, "header modification must invalidate TU cache digest");

    let mut b = TuShardBuilder::with_capacity("main.c", 8, 8);
    let sym = b.intern("Foo");
    b.add_type_layout(TypeLayoutMeta {
        size_bytes: 16,
        type_sym: sym.0,
        base_sym: u32::MAX,
        align_bytes: 8,
        flags: 1,
        _pad: [0; 3],
    });
    b.add_field_layout(FieldLayoutMeta {
        offset_bytes: 8,
        size_bytes: 4,
        owner_type_sym: sym.0,
        field_sym: sym.0,
        field_type_sym: sym.0,
    });
    b.add_raii_dtor(RaiiDtorMeta {
        node_id: 1,
        enclosing_fn: 0,
        var_sym: sym.0,
        type_sym: sym.0,
        dtor_kind: 2,
        _pad: [0; 7],
    });
    b.add_call_arg(CallArgMeta {
        arg_int: 42,
        call_node: 2,
        arg_node: 3,
        arg_sym: sym.0,
        arg_index: 4,
        _pad: [0; 2],
    });
    b.add_path_cond(PathCondMeta {
        const_val: 16,
        branch_node: 1,
        target_node: 2,
        enclosing_fn: 0,
        lhs_sym: sym.0,
        rhs_sym: u32::MAX,
        op: 0,
        is_true_branch: 1,
        _pad: [0; 2],
    });
    b.add_symbol_usr(SymbolUsrMeta {
        node_id: 0,
        usr_sym: sym.0,
        scoped_sym: sym.0,
        is_static: 1,
        _pad: [0; 3],
    });
    let shard = b.finish();
    let cache = TuDiskCache::open(tmp_proj.join("cache")).unwrap();
    cache.save(&h2, &shard).unwrap();
    let loaded = cache.load(&h2).unwrap().unwrap();
    assert_eq!(loaded.type_layouts.len(), 1);
    assert_eq!(loaded.field_layouts.len(), 1);
    assert_eq!(loaded.raii_dtors.len(), 1);
    assert_eq!(loaded.call_args.len(), 1);
    assert_eq!(loaded.call_args[0].arg_index, 4);
    assert_eq!(loaded.path_conds.len(), 1);
    assert_eq!(loaded.symbol_usrs.len(), 1);

    let _ = std::fs::remove_dir_all(&tmp_proj);
}
