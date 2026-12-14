//! Preserve every indirect site, including unresolved template expressions.
use cpg_builder::TuShard;
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeId, Span};
use std::collections::BTreeMap;
use std::io::{BufWriter, Write};
use std::path::Path;

pub struct Site {
    id: NodeId,
    tu: usize,
    span: Span,
    kind: &'static str,
    instances: Vec<u32>,
    origins: Vec<&'static str>,
}

pub fn collect(shards: &[TuShard]) -> Vec<Site> {
    let mut sites = Vec::new();
    let mut base = 0;
    for (tu, shard) in shards.iter().enumerate() {
        // A location alone can be shared by unrelated templates and macros.
        // Index within this TU and canonical template, keeping only unique
        // pattern expressions. A concrete call may be direct or virtual.
        let mut groups = BTreeMap::new();
        for call in &shard.call_sites {
            let Some((group, instantiated)) = call.template_origin() else {
                continue;
            };
            let i = call.call_node as usize;
            let span = shard.node_span[i];
            if span.len == 0 || shard.node_flags[i] & NodeFlags::IS_MACRO_EXPANDED != 0 {
                continue;
            }
            let key = (group, span.file_id, span.start_byte, span.len);
            let (patterns, instances) = groups
                .entry(key)
                .or_insert_with(|| (Vec::new(), Vec::new()));
            if instantiated {
                if call.dispatch_kind() != "dependent" {
                    instances.push((base + call.call_node, call.callee_origin()));
                }
            } else if call.dispatch_kind() == "dependent" {
                patterns.push(call.call_node);
            }
        }
        let mut related: BTreeMap<_, _> = groups
            .into_values()
            .filter(|(patterns, instances)| patterns.len() == 1 && !instances.is_empty())
            .map(|(patterns, instances)| (patterns[0], instances))
            .collect();
        for call in &shard.call_sites {
            if call.is_indirect != 0 {
                let (instances, origins) = related
                    .remove(&call.call_node)
                    .unwrap_or_default()
                    .into_iter()
                    .unzip();
                sites.push(Site {
                    id: NodeId(base + call.call_node),
                    tu,
                    span: shard.node_span[call.call_node as usize],
                    kind: call.dispatch_kind(),
                    instances,
                    origins,
                });
            }
        }
        base += shard.num_nodes() as u32;
    }
    sites
}

pub fn export(
    directory: &Path,
    graph: &MmapGraph,
    sites: &[Site],
    files: &[String],
) -> anyhow::Result<(usize, BTreeMap<&'static str, serde_json::Value>)> {
    let layer = graph.edge_layer(EdgeLayer::IndirectCall);
    let mut output = BufWriter::new(std::fs::File::create(
        directory.join("dispatch-sites.ndjson"),
    )?);
    let direct = graph.edge_layer(EdgeLayer::Call);
    let mut trace = BufWriter::new(std::fs::File::create(
        directory.join("template-instances.ndjson"),
    )?);
    let mut counts = BTreeMap::new();
    let mut unresolved = 0;
    for site in sites {
        let resolved = layer
            .as_ref()
            .is_some_and(|l| !l.neighbors(site.id).is_empty());
        let (total, missing) = counts.entry(site.kind).or_insert((0usize, 0usize));
        *total += 1;
        if !resolved {
            unresolved += 1;
            *missing += 1;
        }
        let mut record = serde_json::json!({
            "node": site.id.0, "kind": site.kind, "resolved": resolved,
            "tu": files.get(site.tu), "file": files.get(site.span.file_id as usize),
            "offset": site.span.start_byte, "length": site.span.len
        });
        if !site.instances.is_empty() {
            for (&id, &origin) in site.instances.iter().zip(&site.origins) {
                let node = NodeId(id);
                let linked = [&direct, &layer].iter().any(|edges| {
                    edges
                        .as_ref()
                        .is_some_and(|l| !l.neighbors(node).is_empty())
                });
                serde_json::to_writer(
                    &mut trace,
                    &serde_json::json!({
                        "pattern": site.id.0, "node": id, "origin": origin, "linked": linked
                    }),
                )?;
                trace.write_all(b"\n")?;
            }
            record["template_instances"] = serde_json::json!(site.instances);
        }
        serde_json::to_writer(&mut output, &record)?;
        output.write_all(b"\n")?;
    }
    trace.flush()?;
    output.flush()?;
    Ok((
        unresolved,
        counts
            .into_iter()
            .map(|(kind, (total, missing))| {
                (
                    kind,
                    serde_json::json!({"total":total, "unresolved":missing}),
                )
            })
            .collect(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use cpg_builder::{CallSiteMeta, TuShardBuilder};
    use cpg_core::NodeKind;

    fn fixture(duplicate: bool) -> TuShard {
        let mut b = TuShardBuilder::with_capacity("unit.cpp", 8, 0);
        let sym = b.intern("f");
        let mut add = |group, kind, instance, flags| {
            let span = Span {
                file_id: 0,
                start_byte: 10,
                len: 4,
            };
            let id = b.add_node(NodeKind::CallExpr, flags, sym, sym, span);
            b.add_call_site(CallSiteMeta {
                call_node: id.0,
                is_indirect: u8::from(kind != 0),
                _pad: [kind, 0, 0, 0, group, 0, if instance { 128 } else { 0 }],
                ..Default::default()
            });
        };
        add(1, 1, false, 0);
        add(1, 0, true, 0);
        add(1, 2, true, 0);
        add(2, 0, true, 0);
        add(1, 2, true, NodeFlags::IS_MACRO_EXPANDED);
        add(1, 1, true, 0);
        if duplicate {
            add(1, 1, false, 0);
        }
        b.finish()
    }

    #[test]
    fn only_unambiguous_patterns_link_within_their_own_unit() {
        let sites = collect(&[fixture(false), fixture(false), fixture(true)]);
        let links: Vec<_> = sites
            .iter()
            .filter(|s| !s.instances.is_empty())
            .map(|s| (s.id.0, s.instances.clone()))
            .collect();
        assert_eq!(links, [(0, vec![1, 2]), (6, vec![7, 8])]);
    }
}
