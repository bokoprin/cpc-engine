//! Replay points-to coverage on a verified strict Clang cache, without reporting source names.
use cpg_analysis::solve_andersen_points_to;
use cpg_builder::{parse_compile_commands, TuCache, TuDiskCache};
use cpg_clang::CompilerDialect;
use std::{env, fs, path::Path};

fn main() -> anyhow::Result<()> {
    let args: Vec<_> = env::args_os().collect();
    anyhow::ensure!(
        args.len() == 3,
        "expected compilation database and cache directory"
    );
    let commands = parse_compile_commands(&fs::read_to_string(&args[1])?)?;
    anyhow::ensure!(
        !commands.is_empty() && Path::new(&args[2]).is_dir(),
        "empty input"
    );
    let cache = TuDiskCache::open(&args[2])?;
    let mut shards = Vec::new();
    for mut cmd in commands {
        cmd.arguments.extend(CompilerDialect::Auto.compat_flags());
        let key = TuCache::hash_tu(&cmd)?;
        shards.push(
            cache
                .load(&key)?
                .ok_or_else(|| anyhow::anyhow!("cache miss at TU {}", shards.len()))?,
        );
    }
    let result = solve_andersen_points_to(&shards);
    let sizes = result.pts.values().map(|set| set.len());
    println!(
        "{}",
        serde_json::json!({
            "tus": shards.len(),
            "constraints": result.total_constraints,
            "iterations": result.iterations,
            "variables": result.pts.len(),
            "targets": sizes.clone().sum::<usize>(),
            "largest": sizes.max(),
            "truncated": result.truncated,
            "coverage": result.coverage,
        })
    );
    Ok(())
}
