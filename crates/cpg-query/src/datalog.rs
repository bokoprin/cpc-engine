//! Semi-naive fixed-point Datalog engine executing directly over `MmapGraph` EDB relations.
//!
//! Built-in EDB binary relations:
//! - `ast(u, v)`, `cfg(u, v)`, `cdg(u, v)`, `call(u, v)`, `icall(u, v)`, `pts(u, v)`,
//!   `df(u, v)`, `stm(u, v)`, `msg(u, v)`
//!
//! Example program:
//! ```text
//! edge(x, y) :- call(x, y).
//! edge(x, y) :- icall(x, y).
//! edge(x, y) :- msg(x, y).
//! reach(x, y) :- edge(x, y).
//! reach(x, z) :- reach(x, y), edge(y, z).
//! ?reach
//! ```

use anyhow::{bail, Result};
use cpg_core::{EdgeLayer, MmapGraph, NodeId, NodeKind};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Debug, Clone)]
struct Atom {
    pred: String,
    a: String,
    b: String,
    negated: bool,
}

#[derive(Debug, Clone)]
struct Rule {
    head: Atom,
    body: Vec<Atom>,
}

#[derive(Debug, Clone)]
pub struct DatalogResult {
    pub query_pred: String,
    pub tuples: Vec<(u32, u32)>,
    pub iterations: usize,
}

fn parse_atom(s: &str) -> Result<Atom> {
    let mut t = s.trim();
    let negated = if let Some(rest) = t.strip_prefix('!') {
        t = rest.trim();
        true
    } else if let Some(rest) = t.strip_prefix("not ") {
        t = rest.trim();
        true
    } else {
        false
    };
    let Some(lp) = t.find('(') else {
        bail!("invalid Datalog atom: {}", s);
    };
    let Some(rp) = t.rfind(')') else {
        bail!("missing ')' in atom: {}", s);
    };
    let pred = t[..lp].trim().to_string();
    let args: Vec<&str> = t[lp + 1..rp].split(',').map(|x| x.trim()).collect();
    if args.len() != 2 {
        bail!("binary relation expected in atom: {}", s);
    }
    Ok(Atom {
        pred,
        a: args[0].to_string(),
        b: args[1].to_string(),
        negated,
    })
}

fn load_edb(graph: &MmapGraph, pred: &str) -> Option<FxHashSet<(u32, u32)>> {
    let layer = match pred {
        "ast" => EdgeLayer::Ast,
        "cfg" => EdgeLayer::Cfg,
        "cdg" => EdgeLayer::Cdg,
        "call" => EdgeLayer::Call,
        "icall" => EdgeLayer::IndirectCall,
        "pts" => EdgeLayer::PointsTo,
        "df" => EdgeLayer::DataFlow,
        "stm" => EdgeLayer::StateTransition,
        "msg" => EdgeLayer::MsgFlow,
        _ => return None,
    };
    let mut set = FxHashSet::default();
    if let Some(csr) = graph.edge_layer(layer) {
        for u in 0..graph.num_nodes() {
            for &v in csr.neighbors(NodeId(u as u32)) {
                set.insert((u as u32, v.0));
            }
        }
    }
    Some(set)
}

/// Evaluates a recursive Datalog program with joins and stratified negation on `MmapGraph`.
pub fn execute_datalog(graph: &MmapGraph, program: &str) -> Result<DatalogResult> {
    let mut rules: Vec<Rule> = Vec::new();
    let mut query_pred = String::new();
    let mut needed_edbs: FxHashSet<String> = FxHashSet::default();

    for stmt in program.split('.') {
        let t = stmt.trim();
        if t.is_empty() {
            continue;
        }
        if let Some(q) = t.strip_prefix('?') {
            query_pred = q.trim().to_string();
            continue;
        }
        if let Some((head_s, body_s)) = t.split_once(":-") {
            let head = parse_atom(head_s)?;
            // Split body atoms by `),`
            let mut body = Vec::new();
            let mut cur = String::new();
            let mut depth = 0i32;
            for ch in body_s.chars() {
                if ch == '(' {
                    depth += 1;
                    cur.push(ch);
                } else if ch == ')' {
                    depth -= 1;
                    cur.push(ch);
                } else if ch == ',' && depth == 0 {
                    if !cur.trim().is_empty() {
                        body.push(parse_atom(&cur)?);
                    }
                    cur.clear();
                } else {
                    cur.push(ch);
                }
            }
            if !cur.trim().is_empty() {
                body.push(parse_atom(&cur)?);
            }
            for b in &body {
                needed_edbs.insert(b.pred.clone());
            }
            rules.push(Rule { head, body });
        }
    }

    if query_pred.is_empty() {
        query_pred = rules
            .last()
            .map(|r| r.head.pred.clone())
            .unwrap_or_else(|| "reach".to_string());
    }
    needed_edbs.insert(query_pred.clone());

    let mut rels: FxHashMap<String, FxHashSet<(u32, u32)>> = FxHashMap::default();
    let mut delta_rels: FxHashMap<String, Vec<(u32, u32)>> = FxHashMap::default();
    for name in &needed_edbs {
        if let Some(edb) = load_edb(graph, name) {
            delta_rels.insert(name.clone(), edb.iter().copied().collect());
            rels.insert(name.clone(), edb);
        }
    }

    let kinds = graph.node_kinds();
    let syms = graph.node_syms();
    let check_attr = |attr_atoms: &[&Atom], env: &FxHashMap<&str, u32>| -> bool {
        for aa in attr_atoms {
            let Some(&uid) = env.get(aa.a.as_str()) else {
                return false;
            };
            let idx = uid as usize;
            if idx >= graph.num_nodes() {
                return false;
            }
            let target = aa.b.trim_matches('"').trim_matches('\'');
            let matched = match aa.pred.as_str() {
                "kind" => NodeKind::name(kinds[idx]).eq_ignore_ascii_case(target),
                "sym" => graph.symbol_str(syms[idx]) == target,
                _ => true,
            };
            if aa.negated == matched {
                return false;
            }
        }
        true
    };

    // True Semi-Naive Fixed-Point Evaluation: join only `delta_rels` against full `rels`
    let mut iterations = 0usize;
    const MAX_ITERS: usize = 64;
    const MAX_TUPLES: usize = 200_000;

    loop {
        iterations += 1;
        let mut next_deltas: FxHashMap<String, Vec<(u32, u32)>> = FxHashMap::default();
        let mut changed = false;

        for rule in &rules {
            let mut new_tuples: Vec<(u32, u32)> = Vec::new();
            let pos_atoms: Vec<&Atom> = rule
                .body
                .iter()
                .filter(|a| !a.negated && !matches!(a.pred.as_str(), "kind" | "sym"))
                .collect();
            let neg_atoms: Vec<&Atom> = rule
                .body
                .iter()
                .filter(|a| a.negated && !matches!(a.pred.as_str(), "kind" | "sym"))
                .collect();
            let attr_atoms: Vec<&Atom> = rule
                .body
                .iter()
                .filter(|a| matches!(a.pred.as_str(), "kind" | "sym"))
                .collect();

            if pos_atoms.len() == 1 {
                let a0 = pos_atoms[0];
                if let Some(d0) = delta_rels.get(&a0.pred) {
                    for &(v0, v1) in d0 {
                        let mut env = FxHashMap::default();
                        env.insert(a0.a.as_str(), v0);
                        env.insert(a0.b.as_str(), v1);
                        if neg_ok(&neg_atoms, &env, &rels) && check_attr(&attr_atoms, &env) {
                            if let (Some(&ha), Some(&hb)) =
                                (env.get(rule.head.a.as_str()), env.get(rule.head.b.as_str()))
                            {
                                new_tuples.push((ha, hb));
                            }
                        }
                    }
                }
            } else if pos_atoms.len() == 2 {
                let (a0, a1) = (pos_atoms[0], pos_atoms[1]);
                if a0.b == a1.a {
                    // Join 1: delta(a0) x full(a1)
                    if let (Some(d0), Some(r1)) = (delta_rels.get(&a0.pred), rels.get(&a1.pred)) {
                        if !d0.is_empty() && !r1.is_empty() {
                            let mut idx: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
                            for &(k, v) in r1 {
                                idx.entry(k).or_default().push(v);
                            }
                            for &(x, y) in d0 {
                                if let Some(zs) = idx.get(&y) {
                                    for &z in zs {
                                        let mut env = FxHashMap::default();
                                        env.insert(a0.a.as_str(), x);
                                        env.insert(a0.b.as_str(), y);
                                        env.insert(a1.b.as_str(), z);
                                        if neg_ok(&neg_atoms, &env, &rels) && check_attr(&attr_atoms, &env) {
                                            if let (Some(&ha), Some(&hb)) = (
                                                env.get(rule.head.a.as_str()),
                                                env.get(rule.head.b.as_str()),
                                            ) {
                                                new_tuples.push((ha, hb));
                                                if new_tuples.len() >= MAX_TUPLES {
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                }
                                if new_tuples.len() >= MAX_TUPLES {
                                    break;
                                }
                            }
                        }
                    }
                    // Join 2: full(a0) x delta(a1)
                    if let (Some(r0), Some(d1)) = (rels.get(&a0.pred), delta_rels.get(&a1.pred)) {
                        if !r0.is_empty() && !d1.is_empty() && new_tuples.len() < MAX_TUPLES {
                            let mut idx: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
                            for &(k, v) in d1 {
                                idx.entry(k).or_default().push(v);
                            }
                            for &(x, y) in r0 {
                                if let Some(zs) = idx.get(&y) {
                                    for &z in zs {
                                        let mut env = FxHashMap::default();
                                        env.insert(a0.a.as_str(), x);
                                        env.insert(a0.b.as_str(), y);
                                        env.insert(a1.b.as_str(), z);
                                        if neg_ok(&neg_atoms, &env, &rels) && check_attr(&attr_atoms, &env) {
                                            if let (Some(&ha), Some(&hb)) = (
                                                env.get(rule.head.a.as_str()),
                                                env.get(rule.head.b.as_str()),
                                            ) {
                                                new_tuples.push((ha, hb));
                                                if new_tuples.len() >= MAX_TUPLES {
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                }
                                if new_tuples.len() >= MAX_TUPLES {
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            let target = rels.entry(rule.head.pred.clone()).or_default();
            let d_entry = next_deltas.entry(rule.head.pred.clone()).or_default();
            for tup in new_tuples {
                if target.len() >= MAX_TUPLES {
                    break;
                }
                if target.insert(tup) {
                    d_entry.push(tup);
                    changed = true;
                }
            }
        }

        delta_rels = next_deltas;
        if !changed || iterations >= MAX_ITERS {
            break;
        }
    }

    let mut tuples: Vec<(u32, u32)> = rels
        .remove(&query_pred)
        .map(|s| s.into_iter().collect())
        .unwrap_or_default();
    tuples.sort_unstable();

    Ok(DatalogResult {
        query_pred,
        tuples,
        iterations,
    })
}

fn neg_ok(
    negs: &[&Atom],
    env: &FxHashMap<&str, u32>,
    rels: &FxHashMap<String, FxHashSet<(u32, u32)>>,
) -> bool {
    for na in negs {
        if let (Some(&va), Some(&vb)) = (env.get(na.a.as_str()), env.get(na.b.as_str())) {
            if rels
                .get(&na.pred)
                .is_some_and(|r| r.contains(&(va, vb)))
            {
                return false;
            }
        }
    }
    true
}
