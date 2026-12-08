use cpg_builder::{
    merge_and_write_slab, parse_compile_commands, CompileCommand, TuCache, TuDiskCache,
    TuShardBuilder,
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
