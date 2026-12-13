use cpg_core::{EdgeLayer, MmapGraph, NodeId, NodeKind};

/// A function is a lexical boundary, even if nested inside another function.
/// Seed every boundary before the walk. Otherwise the order of AST roots can
/// move a lambda's calls to its enclosing function. Unowned nodes stay MAX.
pub(crate) fn function_owners(graph: &MmapGraph) -> Vec<u32> {
    let mut owner = vec![u32::MAX; graph.num_nodes()];
    let mut pending = Vec::new();
    for (i, &kind) in graph.node_kinds().iter().enumerate() {
        if kind == NodeKind::FunctionDecl.as_u8() || kind == NodeKind::MethodDecl.as_u8() {
            owner[i] = i as u32;
            pending.push(NodeId(i as u32));
        }
    }
    if let Some(ast) = graph.edge_layer(EdgeLayer::Ast) {
        while let Some(parent) = pending.pop() {
            let function = owner[parent.0 as usize];
            for &child in ast.neighbors(parent) {
                let slot = &mut owner[child.0 as usize];
                if *slot == u32::MAX {
                    *slot = function;
                    pending.push(child);
                }
            }
        }
    }
    owner
}
