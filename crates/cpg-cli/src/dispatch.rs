//! Preserve every indirect site, including unresolved template expressions.
use cpg_builder::TuShard;
use cpg_core::{EdgeLayer, MmapGraph, NodeId, Span};
use std::collections::BTreeMap;
use std::io::{BufWriter, Write};
use std::path::Path;

pub struct Site {
    id: NodeId,
    tu: usize,
    span: Span,
    kind: &'static str,
}

pub fn collect(shards: &[TuShard]) -> Vec<Site> {
    let mut sites = Vec::new();
    let mut base = 0;
    for (tu, shard) in shards.iter().enumerate() {
        for call in &shard.call_sites {
            if call.is_indirect != 0 {
                sites.push(Site {
                    id: NodeId(base + call.call_node),
                    tu,
                    span: shard.node_span[call.call_node as usize],
                    kind: call.dispatch_kind(),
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
        let record = serde_json::json!({
            "node": site.id.0, "kind": site.kind, "resolved": resolved,
            "tu": files.get(site.tu), "file": files.get(site.span.file_id as usize),
            "offset": site.span.start_byte, "length": site.span.len
        });
        serde_json::to_writer(&mut output, &record)?;
        output.write_all(b"\n")?;
    }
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
