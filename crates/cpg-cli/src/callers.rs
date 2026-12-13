//! Structural change-impact candidates. One shortest witness per caller;
//! this does not imply value flow or runtime feasibility.
use anyhow::Result;
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeId, NodeKind};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{json, Value};
use std::collections::VecDeque;
use std::path::Path;

#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
struct Use {
    caller: u32,
    indirect: bool,
    site: u32,
    target_count: usize,
}

fn is_method(g: &MmapGraph, id: u32) -> bool {
    let kind = g.node_kinds()[id as usize];
    kind == NodeKind::FunctionDecl.as_u8() || kind == NodeKind::MethodDecl.as_u8()
}

fn symbol(g: &MmapGraph, id: u32) -> &str {
    g.symbol_str(g.node_syms()[id as usize])
}

type Index = FxHashMap<u32, Vec<Use>>;

fn index(g: &MmapGraph, defs: &[u32]) -> Result<Index> {
    let ast = g
        .edge_layer(EdgeLayer::Ast)
        .ok_or_else(|| anyhow::anyhow!("missing AST"))?;
    let layers = [
        (false, g.edge_layer(EdgeLayer::Call)),
        (true, g.edge_layer(EdgeLayer::IndirectCall)),
    ];
    let mut result = Index::default();
    for &caller in defs {
        let mut stack = vec![NodeId(caller)];
        let mut seen = FxHashSet::default();
        while let Some(n) = stack.pop() {
            if !seen.insert(n.0) || (n.0 != caller && is_method(g, n.0)) {
                continue;
            }
            stack.extend_from_slice(ast.neighbors(n));
            if g.node_kinds()[n.0 as usize] != NodeKind::CallExpr.as_u8() {
                continue;
            }
            for (indirect, layer) in &layers {
                let Some(layer) = layer else { continue };
                let mut targets: Vec<_> = layer.neighbors(n).iter().map(|t| t.0).collect();
                targets.sort_unstable();
                targets.dedup();
                for &target in &targets {
                    result.entry(target).or_default().push(Use {
                        caller,
                        site: n.0,
                        indirect: *indirect,
                        target_count: targets.len(),
                    });
                }
            }
        }
    }
    for list in result.values_mut() {
        list.sort_unstable();
        list.dedup();
    }
    Ok(result)
}

fn search(index: &Index, roots: &[u32], depth: usize) -> Vec<(u32, Vec<(u32, Use)>)> {
    let mut seen: FxHashSet<_> = roots.iter().copied().collect();
    let mut queue: VecDeque<_> = roots.iter().map(|&r| (r, Vec::new())).collect();
    let mut out = Vec::new();
    while let Some((callee, path)) = queue.pop_front() {
        for &edge in index.get(&callee).into_iter().flatten() {
            if !seen.insert(edge.caller) {
                continue;
            }
            let mut next = path.clone();
            next.push((callee, edge));
            if next.len() < depth {
                queue.push_back((edge.caller, next.clone()));
            }
            out.push((edge.caller, next));
        }
    }
    out
}

pub fn export(
    g: &MmapGraph,
    files: &[String],
    root: &Path,
    dir: &Path,
    queries: &[String],
    depth: usize,
) -> Result<()> {
    let defs: Vec<_> = (0..g.num_nodes() as u32)
        .filter(|&n| is_method(g, n) && g.node_flags()[n as usize] & NodeFlags::IS_DEFINITION != 0)
        .collect();
    let reverse = index(g, &defs)?;
    let mut lines = FxHashMap::default();
    let mut location = |id: u32| -> Value {
        let span = g.node_spans()[id as usize];
        let file = files.get(span.file_id as usize);
        let line = file.and_then(|name| {
            let table = lines.entry(span.file_id).or_insert_with(|| {
                let source = std::fs::read(root.join(name)).ok()?;
                let breaks: Vec<_> = source
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &b)| (b == b'\n').then_some(i))
                    .collect();
                Some((source.len(), breaks))
            });
            let (len, breaks) = table.as_ref()?;
            let offset = span.start_byte as usize;
            (offset < *len).then(|| breaks.partition_point(|&i| i < offset) + 1)
        });
        json!({"id":id,"symbol":symbol(g,id),"file":file,"line":line,"offset":span.start_byte})
    };
    let mut reports = Vec::new();
    for query in queries {
        let roots: Vec<_> = defs
            .iter()
            .copied()
            .filter(|&n| symbol(g, n) == query)
            .collect();
        let mut candidates = Vec::new();
        for (caller, path) in search(&reverse, &roots, depth) {
            let mut steps = Vec::new();
            for (callee, edge) in &path {
                steps.push(json!({"from":location(*callee),"to":location(edge.caller),
                    "site":location(edge.site),"kind":if edge.indirect {"indirect"} else {"direct"},
                    "target_count":edge.target_count}));
            }
            candidates.push(json!({"caller":location(caller),"distance":path.len(),"path":steps}));
        }
        reports.push(json!({"symbol":query,"status":if roots.is_empty() {"not_found"} else {"ok"},
            "definitions":roots.into_iter().map(&mut location).collect::<Vec<_>>(),"candidates":candidates}));
    }
    let result =
        json!({"schema":1,"relation":"potential_callers","max_depth":depth,"queries":reports});
    std::fs::write(dir.join("impact.json"), serde_json::to_vec_pretty(&result)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shortest_paths_respect_cycles_and_depth() {
        let edge = |caller| Use {
            caller,
            site: caller + 10,
            indirect: false,
            target_count: 1,
        };
        let mut index = Index::default();
        index.insert(1, vec![edge(2), edge(3)]);
        index.insert(2, vec![edge(1), edge(3), edge(4)]);
        assert_eq!(search(&index, &[1], 1).len(), 2);
        let paths = search(&index, &[1], 8);
        assert_eq!(
            paths.iter().map(|(n, p)| (*n, p.len())).collect::<Vec<_>>(),
            vec![(2, 1), (3, 1), (4, 2)]
        );
        assert!(search(&index, &[], 8).is_empty());
    }
}
