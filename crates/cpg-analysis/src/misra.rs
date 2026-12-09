use cpg_core::algo::filter_nodes_by_kind;
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeId, NodeKind};
use cpg_io::Finding;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Debug, Clone, Default)]
pub struct MisraReport {
    pub findings: Vec<Finding>,
    pub recursive_cycles: usize,
    pub dynamic_alloc_violations: usize,
    pub unsafe_string_violations: usize,
}

/// Evaluates MISRA C:2012 / CERT C rules on `MmapGraph`, including O(V+E) Tarjan SCC
/// direct & mutual recursion detection (`MISRA-C-17.2`).
pub fn run_misra_cert_rules(graph: &MmapGraph, tu_files: &[String]) -> MisraReport {
    let mut report = MisraReport::default();
    let syms = graph.node_syms();
    let spans = graph.node_spans();

    // 1. Build function-level Call + IndirectCall adjacency via AST parent function
    //    For fast SCC: map FunctionDecl -> FunctionDecl via CallExpr children
    let mut fn_adj: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut fn_nodes_set: FxHashSet<u32> = FxHashSet::default();
    let kinds = graph.node_kinds();
    let flags = graph.node_flags();

    for i in 0..graph.num_nodes() {
        let k = kinds[i];
        if (k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8())
            && (flags[i] & NodeFlags::IS_DEFINITION) != 0
        {
            fn_nodes_set.insert(i as u32);
        }
    }

    // Propagate owning FunctionDecl down AST edges (single linear BFS)
    let mut owner_fn = vec![u32::MAX; graph.num_nodes()];
    if let Some(ast) = graph.edge_layer(EdgeLayer::Ast) {
        let mut stack: Vec<(u32, u32)> = fn_nodes_set.iter().map(|&f| (f, f)).collect();
        while let Some((u, fn_id)) = stack.pop() {
            if owner_fn[u as usize] != u32::MAX {
                continue;
            }
            owner_fn[u as usize] = fn_id;
            for &v in ast.neighbors(NodeId(u)) {
                if owner_fn[v.0 as usize] == u32::MAX {
                    stack.push((v.0, fn_id));
                }
            }
        }
    }

    for layer in [EdgeLayer::Call, EdgeLayer::IndirectCall] {
        if let Some(csr) = graph.edge_layer(layer) {
            for call_u in 0..graph.num_nodes() {
                let caller_fn = owner_fn[call_u];
                if caller_fn == u32::MAX {
                    continue;
                }
                for &callee in csr.neighbors(NodeId(call_u as u32)) {
                    if fn_nodes_set.contains(&callee.0) {
                        fn_adj.entry(caller_fn).or_default().push(callee.0);
                    }
                }
            }
        }
    }

    // Tarjan's SCC algorithm for MISRA-C-17.2 (direct & mutual recursion)
    let sccs = tarjan_scc(&fn_adj);
    for mut comp in sccs {
        let is_self_loop = comp.len() == 1
            && fn_adj
                .get(&comp[0])
                .is_some_and(|nbrs| nbrs.contains(&comp[0]));
        if comp.len() > 1 || is_self_loop {
            // Canonical deterministic ordering so Clang and Fuzzy modes select
            // the identical representative node for multi-function SCCs.
            comp.sort_by(|&a, &b| {
                let sa = spans[a as usize];
                let sb = spans[b as usize];
                let fa = tu_files.get(sa.file_id as usize).map(|s| s.as_str()).unwrap_or("");
                let fb = tu_files.get(sb.file_id as usize).map(|s| s.as_str()).unwrap_or("");
                let na = graph.symbol_str(syms[a as usize]);
                let nb = graph.symbol_str(syms[b as usize]);
                (fa, sa.start_byte, na).cmp(&(fb, sb.start_byte, nb))
            });
            report.recursive_cycles += 1;
            let names: Vec<&str> = comp
                .iter()
                .take(5)
                .map(|&id| graph.symbol_str(syms[id as usize]))
                .collect();
            let first = comp[0];
            let sp = spans[first as usize];
            let file_uri = tu_files
                .get(sp.file_id as usize)
                .cloned()
                .unwrap_or_else(|| format!("tu_{}.c", sp.file_id));
            report.findings.push(Finding::new(
                "MISRA-C-17.2-RECURSION",
                format!(
                    "Recursive call cycle ({} function(s)): [{}]",
                    comp.len(),
                    names.join(" -> ")
                ),
                file_uri,
                sp.start_byte,
                sp.len,
                NodeId(first),
            ));
        }
    }

    // 2. MISRA-C-21.3 (dynamic heap) & CERT-STR31-C (unbounded string functions)
    for nid in filter_nodes_by_kind(graph, NodeKind::CallExpr) {
        let name = graph.symbol_str(syms[nid.0 as usize]);
        let sp = spans[nid.0 as usize];
        let file_uri = tu_files
            .get(sp.file_id as usize)
            .cloned()
            .unwrap_or_else(|| format!("tu_{}.c", sp.file_id));

        if matches!(name, "malloc" | "calloc" | "realloc" | "free") {
            report.dynamic_alloc_violations += 1;
            report.findings.push(Finding::new(
                "MISRA-C-21.3",
                format!("Dynamic heap memory function `{}` shall not be used in safety-critical code", name),
                file_uri,
                sp.start_byte,
                sp.len,
                nid,
            ));
        } else if matches!(name, "strcpy" | "strcat" | "sprintf" | "vsprintf" | "gets") {
            report.unsafe_string_violations += 1;
            report.findings.push(Finding::new(
                "CERT-STR31-C",
                format!("Unbounded string function `{}` risks buffer overflow", name),
                file_uri,
                sp.start_byte,
                sp.len,
                nid,
            ));
        }
    }

    report
}

fn tarjan_scc(adj: &FxHashMap<u32, Vec<u32>>) -> Vec<Vec<u32>> {
    struct State<'a> {
        adj: &'a FxHashMap<u32, Vec<u32>>,
        index: u32,
        indices: FxHashMap<u32, u32>,
        lowlink: FxHashMap<u32, u32>,
        stack: Vec<u32>,
        on_stack: FxHashSet<u32>,
        sccs: Vec<Vec<u32>>,
    }

    fn strongconnect(v: u32, st: &mut State<'_>) {
        st.indices.insert(v, st.index);
        st.lowlink.insert(v, st.index);
        st.index += 1;
        st.stack.push(v);
        st.on_stack.insert(v);

        if let Some(nbrs) = st.adj.get(&v) {
            for &w in nbrs {
                if !st.indices.contains_key(&w) {
                    strongconnect(w, st);
                    let lw = st.lowlink[&w];
                    let lv = st.lowlink.get_mut(&v).unwrap();
                    if lw < *lv {
                        *lv = lw;
                    }
                } else if st.on_stack.contains(&w) {
                    let iw = st.indices[&w];
                    let lv = st.lowlink.get_mut(&v).unwrap();
                    if iw < *lv {
                        *lv = iw;
                    }
                }
            }
        }

        if st.lowlink[&v] == st.indices[&v] {
            let mut comp = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(&w);
                comp.push(w);
                if w == v {
                    break;
                }
            }
            st.sccs.push(comp);
        }
    }

    let mut st = State {
        adj,
        index: 0,
        indices: FxHashMap::default(),
        lowlink: FxHashMap::default(),
        stack: Vec::new(),
        on_stack: FxHashSet::default(),
        sccs: Vec::new(),
    };

    let keys: Vec<u32> = adj.keys().copied().collect();
    for v in keys {
        if !st.indices.contains_key(&v) {
            strongconnect(v, &mut st);
        }
    }
    st.sccs
}
