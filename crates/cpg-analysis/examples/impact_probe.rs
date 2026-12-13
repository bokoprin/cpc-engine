use cpg_analysis::audit::impact_nodes;
use cpg_core::MmapGraph;
use serde_json::json;

fn main() -> anyhow::Result<()> {
    let mut args = std::env::args().skip(1);
    let graph = MmapGraph::open(args.next().ok_or_else(|| anyhow::anyhow!("missing slab"))?)?;
    for symbol in args {
        let (seeds, forward, backward) = impact_nodes(&graph, &symbol, 8);
        let row = json!({
            "symbol": symbol, "seeds": seeds,
            "forward": forward.iter().map(|n| n.0).collect::<Vec<_>>(),
            "backward": backward.iter().map(|n| n.0).collect::<Vec<_>>(),
        });
        println!("{row}");
    }
    Ok(())
}
