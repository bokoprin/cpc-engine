mod lsp;

use anyhow::{bail, ensure, Context, Result};
use cpg_analysis::{
    analyze_llvm_ssa, compute_function_summaries_with_db, compute_impact, diff_against_baseline,
    link_whole_program, run_audit_with_ifds, run_concurrency_analysis, run_ifds_taint,
    run_misra_cert_rules, run_path_sensitive_checks_with_db, solve_andersen_points_to,
    AnalysisConfig, Svfg,
};
use cpg_builder::{
    merge_and_write_slab_with_extras, parse_compile_commands, CompileCommand, IncrementalRunner,
    TuShard,
};
use cpg_clang::{intercept_build, ClangNativeExtractor, CompilerDialect};
use cpg_fuzzy::FuzzyExtractor;
use cpg_core::algo::{count_nodes_by_kind, filter_nodes_by_kind};
use cpg_core::{EdgeLayer, MmapGraph, NodeFlags, NodeKind, SimdLevel};
use cpg_io::{
    dedup_findings, export_dot, export_findings_sarif_with_root, export_flatgraph_v4_with_files, export_interactive_webui,
    export_mermaid, export_neo4j_csv_joern_parallel_with_root, export_nodes_ndjson_parallel, export_nodes_tsv_parallel, generate_libfuzzer_harness, verify_flatgraph_v4,
};
use cpg_query::{execute_datalog, execute_query};
use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum OutputProfile {
    All,
    BugOnly,
    Misra,
}

impl OutputProfile {
    fn parse(s: &str) -> Result<Self> {
        match s.to_ascii_lowercase().as_str() {
            "all" => Ok(Self::All),
            "bug-only" | "bugs" | "bug" => Ok(Self::BugOnly),
            "misra" | "audit" => Ok(Self::Misra),
            _ => bail!("unknown --profile `{}` (expected: all|bug-only|misra)", s),
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::BugOnly => "bug-only",
            Self::Misra => "misra",
        }
    }
}

fn finding_matches_profile(rule_id: &str, profile: OutputProfile) -> bool {
    match profile {
        OutputProfile::All => true,
        OutputProfile::BugOnly => {
            rule_id.starts_with("CWE-")
                || rule_id == "CPP-TAINT-FLOW"
                || rule_id == "CPP-STM-DEAD-STATE"
        }
        OutputProfile::Misra => rule_id.starts_with("MISRA-") || rule_id.starts_with("CERT-"),
    }
}

fn is_test_like_path(path: &str) -> bool {
    let norm = path.replace('\\', "/").to_ascii_lowercase();
    let mut parts = norm.split('/').filter(|p| !p.is_empty()).peekable();
    while let Some(part) = parts.next() {
        let is_file = parts.peek().is_none();
        if !is_file {
            if matches!(
                part,
                "test" | "tests" | "fuzz" | "fuzzing" | "example" | "examples" | "bench" | "benchmark"
            ) || (part.starts_with("test") && !part.starts_with("testing"))
                || part.ends_with("test")
                || part.ends_with("tests")
            {
                return true;
            }
        } else {
            let stem = part.rsplit_once('.').map(|(s, _)| s).unwrap_or(part);
            if part == "test.c"
                || part == "test.cpp"
                || stem == "test"
                || (stem.starts_with("test") && !stem.starts_with("testing"))
                || stem.ends_with("test")
                || stem.ends_with("tests")
                || stem.starts_with("fuzz")
                || stem.ends_with("fuzz")
            {
                return true;
            }
        }
    }
    false
}

fn is_excluded(root: &Path, path: &Path, excludes: &[String]) -> bool {
    if excludes.is_empty() {
        return false;
    }
    let rel = path.strip_prefix(root).unwrap_or(path);
    let rel_str = rel.to_string_lossy().replace('\\', "/");
    excludes.iter().any(|ex| {
        let ex_norm = ex.trim_matches('/');
        if ex_norm.is_empty() {
            return false;
        }
        rel_str == ex_norm
            || rel_str.starts_with(&format!("{}/", ex_norm))
            || rel.components().any(|c| c.as_os_str().to_string_lossy() == ex_norm)
    })
}

fn collect_sources_recursive(
    root: &Path,
    dir: &Path,
    excludes: &[String],
    visited_dirs: &mut HashSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) -> Result<()> {
    let canon_dir = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    if !visited_dirs.insert(canon_dir) {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if is_excluded(root, &p, excludes) {
            continue;
        }
        if p.is_dir() {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(
                name,
                ".git" | "build" | "test" | "tests" | "doc" | "docs" | "examples" | "bench" | "win"
            ) {
                continue;
            }
            collect_sources_recursive(root, &p, excludes, visited_dirs, out)?;
        } else if p.is_file() {
            if let Some(ext) = p.extension().and_then(|e| e.to_str()) {
                if matches!(ext, "c" | "cc" | "cpp" | "cxx" | "C" | "m" | "mm") {
                    out.push(p);
                }
            }
        }
    }
    Ok(())
}

fn collect_def_headers_recursive(
    root: &Path,
    dir: &Path,
    excludes: &[String],
    visited_dirs: &mut HashSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) -> Result<()> {
    let canon_dir = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    if !visited_dirs.insert(canon_dir) {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let p = entry?.path();
        if is_excluded(root, &p, excludes) {
            continue;
        }
        if p.is_dir() {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(
                name,
                ".git" | "build" | "test" | "tests" | "doc" | "docs" | "examples" | "bench" | "win" | "target"
            ) {
                continue;
            }
            collect_def_headers_recursive(root, &p, excludes, visited_dirs, out)?;
        } else if p.is_file() {
            if let Some(ext) = p.extension().and_then(|e| e.to_str()) {
                if matches!(ext, "hpp" | "hh" | "hxx") {
                    out.push(p);
                } else if ext == "h" {
                    if let Ok(meta) = fs::metadata(&p) {
                        if meta.len() <= 512 * 1024 {
                            if let Ok(text) = fs::read_to_string(&p) {
                                if header_has_cpp_or_class_defs(&text) {
                                    out.push(p);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn header_has_cpp_or_class_defs(text: &str) -> bool {
    for line in text.lines().take(500) {
        let t = line.trim();
        if t.starts_with("class ")
            || t.starts_with("namespace ")
            || t.starts_with("template<")
            || t.starts_with("template <")
            || t.contains("virtual ")
            || t == "public:"
            || t == "private:"
            || t == "protected:"
        {
            return true;
        }
    }
    false
}

mod callers;

// Clang preserves relative spellings from -I. and -I../include. Resolve
// those in the TU's compilation directory before assigning global file IDs.
fn header_uri(root: &Path, directory: &Path, raw: &Path) -> String {
    let path = if raw.is_absolute() {
        raw.to_path_buf()
    } else {
        directory.join(raw)
    };
    let resolved = fs::canonicalize(&path).unwrap_or(path);
    match resolved.strip_prefix(root) {
        Ok(relative) if !relative.components().any(|c| c == std::path::Component::ParentDir) => {
            relative.to_string_lossy().replace('\\', "/")
        }
        _ => raw
            .file_name()
            .unwrap_or(raw.as_os_str())
            .to_string_lossy()
            .into_owned(),
    }
}

fn main() -> Result<()> {
    let args: Vec<String> = env::args().collect();
    ensure!(
        args.len() >= 2,
        "Usage:\n  cpg-cli <project_dir> [--out <dir>] [--dialect auto|iar|keil|renesas|ghs|gnu] [--profile all|bug-only|misra] [--accuracy fast|precise|exhaustive] [--emit-points-to] [--exclude-tests] [--baseline <prev.sarif>] [--impact <sym>] [--impact-depth 1..32] ...\n  cpg-cli query <graph.cpgslab> \"<query>\"\n  cpg-cli intercept <work_dir> <out_compile_commands.json> -- <build_cmd...>\n  cpg-cli lsp <findings.sarif>"
    );

    match args[1].as_str() {
        "query" => {
            ensure!(args.len() >= 4, "Usage: cpg-cli query <graph.cpgslab> \"<query>\"");
            let t0 = Instant::now();
            let graph = MmapGraph::open(&args[2])?;
            let res = execute_query(&graph, &args[3])?;
            println!(
                "Query matched {} nodes in {:.3} ms (showing {}):",
                res.total_matched,
                t0.elapsed().as_secs_f64() * 1e3,
                res.rows.len()
            );
            for r in &res.rows {
                println!(
                    "  [N{:>6}] {:<16} sym=`{}` ty=`{}` (file={} off={})",
                    r.node_id, r.kind, r.symbol, r.ty, r.file_id, r.offset
                );
            }
            return Ok(());
        }
        "datalog" => {
            ensure!(args.len() >= 4, "Usage: cpg-cli datalog <graph.cpgslab> \"<rules>\"");
            let t0 = Instant::now();
            let graph = MmapGraph::open(&args[2])?;
            let res = execute_datalog(&graph, &args[3])?;
            println!(
                "Datalog `{}` derived {} tuples in {} iterations ({:.3} ms)",
                res.query_pred,
                res.tuples.len(),
                res.iterations,
                t0.elapsed().as_secs_f64() * 1e3
            );
            let syms = graph.node_syms();
            for &(u, v) in res.tuples.iter().take(15) {
                println!(
                    "  ({}, {})  [`{}` -> `{}`]",
                    u,
                    v,
                    graph.symbol_str(syms[u as usize]),
                    graph.symbol_str(syms[v as usize])
                );
            }
            return Ok(());
        }
        "fuzz-gen" => {
            ensure!(args.len() >= 4, "Usage: cpg-cli fuzz-gen <graph.cpgslab> <out_fuzz.c>");
            let graph = MmapGraph::open(&args[2])?;
            let cnt = generate_libfuzzer_harness("target", &graph, &args[3])?;
            println!("Generated libFuzzer harness ({} entry points) -> {}", cnt, args[3]);
            return Ok(());
        }
        "intercept" => {
            ensure!(
                args.len() >= 6,
                "Usage: cpg-cli intercept <work_dir> <out_compile_commands.json> -- <build_cmd...>"
            );
            let work_dir = fs::canonicalize(&args[2])?;
            let out_cc = PathBuf::from(&args[3]);
            let dash = args.iter().position(|a| a == "--").unwrap_or(4);
            ensure!(
                dash + 1 < args.len(),
                "missing <build_cmd...> after `--` in `cpg-cli intercept`"
            );
            let build_cmd = &args[dash + 1..];
            let count = intercept_build(&work_dir, build_cmd, &out_cc)?;
            println!(
                "Intercepted {} compilation commands -> {}",
                count,
                out_cc.display()
            );
            return Ok(());
        }
        "lsp" => {
            ensure!(args.len() >= 3, "Usage: cpg-cli lsp <findings.sarif>");
            return lsp::run_lsp_server(Path::new(&args[2]));
        }
        _ => {}
    }

    let project_arg = if args[1] == "analyze" {
        ensure!(args.len() >= 3, "missing <project_dir>");
        &args[2]
    } else {
        &args[1]
    };
    let start_idx = if args[1] == "analyze" { 3 } else { 2 };

    let project_dir = fs::canonicalize(project_arg)?;
    let mut out_dir = std::env::temp_dir().join("cpg-oss-out");
    let mut cache_dir: Option<PathBuf> = None;
    let mut config_path: Option<PathBuf> = None;
    let mut baseline_path: Option<PathBuf> = None;
    let mut extractor_bin: Option<PathBuf> = None;
    let mut compile_commands_arg: Option<PathBuf> = None;
    let mut dialect = CompilerDialect::Auto;
    let mut extra_flags: Vec<String> = Vec::new();
    let mut excludes: Vec<String> = Vec::new();
    let mut impacts = Vec::new();
    let mut impact_depth = 2usize;
    let mut recursive = true;
    let mut enable_llvm_ir = false;
    let mut fuzzy_mode = false;
    use cpg_analysis::budget::{self, Accuracy};
    let mut accuracy = Accuracy::Precise;
    let mut emit_points_to = false;
    let mut profile = OutputProfile::All;
    let mut exclude_tests = false;

    let mut i = start_idx;
    while i < args.len() {
        match args[i].as_str() {
            "--out" if i + 1 < args.len() => {
                out_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--cache" if i + 1 < args.len() => {
                cache_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--config" if i + 1 < args.len() => {
                config_path = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--baseline" if i + 1 < args.len() => {
                baseline_path = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--dialect" if i + 1 < args.len() => {
                dialect = CompilerDialect::parse(&args[i + 1]);
                i += 2;
            }
            "--extractor" if i + 1 < args.len() => {
                extractor_bin = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--compile-commands" if i + 1 < args.len() => {
                compile_commands_arg = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "-I" if i + 1 < args.len() => {
                extra_flags.push(format!("-I{}", args[i + 1]));
                i += 2;
            }
            "-D" if i + 1 < args.len() => {
                extra_flags.push(format!("-D{}", args[i + 1]));
                i += 2;
            }
            "--std" if i + 1 < args.len() => {
                extra_flags.push(format!("-std={}", args[i + 1]));
                i += 2;
            }
            "--exclude" if i + 1 < args.len() => {
                excludes.push(args[i + 1].clone());
                i += 2;
            }
            "--impact" if i + 1 < args.len() => {
                ensure!(!args[i + 1].trim().is_empty(), "empty impact symbol");
                impacts.push(args[i + 1].clone());
                i += 2;
            }
            "--impact-depth" if i + 1 < args.len() => {
                impact_depth = args[i + 1].parse()?;
                ensure!((1..=32).contains(&impact_depth), "impact depth must be 1..32");
                i += 2;
            }
            "--emit-points-to" => {
                emit_points_to = true;
                i += 1;
            }
            "--accuracy" => {
                accuracy = args.get(i + 1).and_then(|name| Accuracy::parse(name))
                    .context("--accuracy expects fast, precise or exhaustive")?;
                i += 2;
            }
            "--profile" if i + 1 < args.len() => {
                profile = OutputProfile::parse(&args[i + 1])?;
                i += 2;
            }
            "--exclude-tests" => {
                exclude_tests = true;
                i += 1;
            }
            "--fuzzy" => {
                fuzzy_mode = true;
                i += 1;
            }
            "--llvm-ir" => {
                enable_llvm_ir = true;
                i += 1;
            }
            "--no-recursive" => {
                recursive = false;
                i += 1;
            }
            "--smt" => {
                std::env::remove_var("CPG_DISABLE_SMT");
                i += 1;
            }
            "--no-smt" => {
                std::env::set_var("CPG_DISABLE_SMT", "1");
                i += 1;
            }
            other
                if other.starts_with("-I")
                    || other.starts_with("-D")
                    || other.starts_with("-std=") =>
            {
                extra_flags.push(other.to_string());
                i += 1;
            }
            other => bail!("unknown or incomplete CLI argument: `{}`", other),
        }
    }

    let cache_dir = cache_dir.unwrap_or_else(|| out_dir.join(".cpg-cache"));
    fs::create_dir_all(&out_dir)?;

    let analysis_cfg = AnalysisConfig::load_or_default(config_path.as_deref())?;
    let dialect_flags = dialect.compat_flags();

    let cc_candidates: Vec<PathBuf> = if let Some(ref explicit) = compile_commands_arg {
        vec![explicit.clone()]
    } else {
        let mut cands = vec![
            project_dir.join("compile_commands.json"),
            project_dir.join("build").join("compile_commands.json"),
            project_dir.join("out").join("compile_commands.json"),
        ];
        if let Some(par) = project_dir.parent() {
            cands.push(par.join("compile_commands.json"));
            cands.push(par.join("build").join("compile_commands.json"));
        }
        cands
    };
    let cc_path_opt = cc_candidates.into_iter().find(|p| p.is_file());
    let from_compile_commands = cc_path_opt.is_some();
    let mut commands: Vec<CompileCommand> = if let Some(cc_path) = cc_path_opt {
        let text = fs::read_to_string(&cc_path)?;
        let mut parsed = parse_compile_commands(&text)?;
        // When compile_commands.json lives in a parent/build dir, scope entries to `project_dir`
        if let Ok(canon_proj) = fs::canonicalize(&project_dir) {
            let scoped: Vec<CompileCommand> = parsed
                .iter()
                .filter(|c| {
                    fs::canonicalize(&c.file)
                        .map(|cf| cf.starts_with(&canon_proj))
                        .unwrap_or(true)
                })
                .cloned()
                .collect();
            if !scoped.is_empty() {
                parsed = scoped;
            }
        }
        if !excludes.is_empty() {
            parsed.retain(|c| {
                let ps = c.file.to_string_lossy();
                !excludes.iter().any(|ex| ps.contains(ex.as_str()))
            });
        }
        parsed
    } else {
        let mut sources = Vec::new();
        if recursive {
            let mut visited_dirs = HashSet::new();
            collect_sources_recursive(&project_dir, &project_dir, &excludes, &mut visited_dirs, &mut sources)?;
        } else {
            for entry in fs::read_dir(&project_dir)? {
                let p = entry?.path();
                if p.is_file() {
                    if let Some(ext) = p.extension().and_then(|e| e.to_str()) {
                        if matches!(ext, "c" | "cc" | "cpp" | "cxx") {
                            let ps = p.to_string_lossy();
                            if !excludes.iter().any(|ex| ps.contains(ex.as_str())) {
                                sources.push(p);
                            }
                        }
                    }
                }
            }
        }
        if sources.is_empty() && recursive {
            let mut visited_hdrs = HashSet::new();
            collect_def_headers_recursive(&project_dir, &project_dir, &excludes, &mut visited_hdrs, &mut sources)?;
        }
        sources.sort();
        ensure!(
            !sources.is_empty(),
            "no C/C++ source files found in {}",
            project_dir.display()
        );
        // Auto-discover header include directories (depth <= 4, up to 64 dirs) so Clang
        // resolves project-local and vendored headers without compile_commands.json.
        let mut auto_inc_dirs: Vec<PathBuf> = Vec::new();
        {
            let mut seen_inc: HashSet<PathBuf> = HashSet::new();
            let mut push_inc = |d: PathBuf| {
                if auto_inc_dirs.len() < 64 && d.is_dir() && seen_inc.insert(d.clone()) {
                    auto_inc_dirs.push(d);
                }
            };
            push_inc(project_dir.clone());
            {
                let mut cur_anc = project_dir.parent();
                let mut steps = 0usize;
                while let Some(anc) = cur_anc {
                    if steps >= 4 {
                        break;
                    }
                    push_inc(anc.join("include"));
                    push_inc(anc.join("inc"));
                    if steps == 0 {
                        push_inc(anc.to_path_buf());
                    }
                    let is_repo_root = anc.join(".git").exists()
                        || anc.join("meson.build").exists()
                        || anc.join("configure.ac").exists()
                        || anc.join("Cargo.toml").exists();
                    if is_repo_root {
                        push_inc(anc.to_path_buf());
                        break;
                    }
                    cur_anc = anc.parent();
                    steps += 1;
                }
            }
            for sub in ["include", "src", "lib", "inc", "port", "db", "util", "core", "deps"] {
                push_inc(project_dir.join(sub));
            }
            let mut bfs: std::collections::VecDeque<(PathBuf, usize)> = std::collections::VecDeque::new();
            bfs.push_back((project_dir.clone(), 0));
            while let Some((dir, depth)) = bfs.pop_front() {
                if depth > 4 {
                    break;
                }
                let Ok(rd) = fs::read_dir(&dir) else { continue; };
                let mut has_hdr = false;
                let mut subdirs = Vec::new();
                for entry in rd.flatten() {
                    let p = entry.path();
                    if p.is_dir() {
                        let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
                        if name.starts_with('.')
                            || matches!(name, "test" | "tests" | "doc" | "docs" | "examples" | "bench" | "benchmark" | "build" | "target")
                        {
                            continue;
                        }
                        subdirs.push(p);
                    } else if !has_hdr {
                        if let Some(ext) = p.extension().and_then(|e| e.to_str()) {
                            if matches!(ext, "h" | "hpp" | "hh" | "hxx" | "inl") {
                                has_hdr = true;
                            }
                        }
                    }
                }
                if has_hdr {
                    push_inc(dir);
                }
                subdirs.sort();
                for sd in subdirs {
                    bfs.push_back((sd, depth + 1));
                }
            }
        }
        sources
            .into_iter()
            .map(|file| {
                let is_cpp = matches!(
                    file.extension().and_then(|e| e.to_str()),
                    Some("cc" | "cpp" | "cxx" | "hpp" | "hh" | "hxx")
                );
                let mut cmd_args = vec![if is_cpp { "clang++".to_string() } else { "clang".to_string() }];
                if is_cpp && !extra_flags.iter().any(|f| f.starts_with("-std=")) {
                    cmd_args.push("-std=c++20".to_string());
                }
                if let Some(parent) = file.parent() {
                    cmd_args.push(format!("-I{}", parent.display()));
                }
                for d in &auto_inc_dirs {
                    cmd_args.push(format!("-I{}", d.display()));
                }
                cmd_args.extend(extra_flags.iter().cloned());
                CompileCommand {
                    directory: project_dir.clone(),
                    file,
                    arguments: cmd_args,
                }
            })
            .collect()
    };

    if exclude_tests {
        commands.retain(|c| !is_test_like_path(&c.file.to_string_lossy()));
        ensure!(
            !commands.is_empty(),
            "no non-test C/C++ source files remain in {} after --exclude-tests",
            project_dir.display()
        );
    }

    // Inject embedded compiler dialect compatibility macros cleanly
    for cmd in &mut commands {
        cmd.arguments.extend(dialect_flags.iter().cloned());
    }

    let rel_tu_uri = |p: &Path| -> String {
        p.strip_prefix(&project_dir)
            .map(|r| r.to_string_lossy().replace('\\', "/"))
            .unwrap_or_else(|_| {
                p.file_name()
                    .map(|f| f.to_string_lossy().to_string())
                    .unwrap_or_else(|| p.display().to_string())
            })
    };

    let tu_file_names: Vec<String> = commands.iter().map(|c| rel_tu_uri(&c.file)).collect();

    println!("=== CPG-Engine v1.0 Full Analysis ===");
    println!(
        "Project: {} | TUs: {} | SIMD: {} | Dialect: {:?}",
        project_dir.display(),
        commands.len(),
        SimdLevel::detect().name(),
        dialect
    );

    // 1. Native Clang LibTooling Extraction + BLAKE3 Disk Cache
    let _ = IncrementalRunner::new(&cache_dir)?;
    let extractor = match extractor_bin {
        Some(bin) => ClangNativeExtractor::new(bin),
        None => {
            let mut def = ClangNativeExtractor::default();
            if !def.extractor_bin.exists() {
                if let Ok(exe) = std::env::current_exe() {
                    for ancestor in exe.ancestors().take(4) {
                        let cand = ancestor.join("tools/cpg-clang-extract/cpg-clang-extract");
                        if cand.exists() {
                            def.extractor_bin = cand;
                            break;
                        }
                    }
                }
            }
            def
        }
    };
    let mut tu_file_names = tu_file_names;
    budget::configure(accuracy).map_err(|_| anyhow::anyhow!("accuracy already set"))?;
    let mut clang_units = 0;
    let (mut shards, hits, misses, extract_dt) = if fuzzy_mode || !extractor.extractor_bin.exists() {
        // Include C++ / definition headers (.hpp/.hh/.hxx and class-defining .h) as TUs in fuzzy mode.
        // When compile_commands.json scopes the build, restrict to headers transitively #include'd by
        // the compilation units so unused contrib/test headers (e.g. contrib/iostream3/zfstream.h) never leak in.
        let mut def_headers = Vec::new();
        if from_compile_commands {
            let mut inc_dirs: Vec<PathBuf> = vec![project_dir.clone()];
            for cmd in &commands {
                if let Some(p) = cmd.file.parent() {
                    inc_dirs.push(p.to_path_buf());
                }
                let mut ai = 0usize;
                while ai < cmd.arguments.len() {
                    let a = &cmd.arguments[ai];
                    if let Some(rest) = a.strip_prefix("-I") {
                        if !rest.is_empty() {
                            let p = PathBuf::from(rest);
                            inc_dirs.push(if p.is_absolute() { p } else { cmd.directory.join(p) });
                        } else if ai + 1 < cmd.arguments.len() {
                            ai += 1;
                            let p = PathBuf::from(&cmd.arguments[ai]);
                            inc_dirs.push(if p.is_absolute() { p } else { cmd.directory.join(p) });
                        }
                    } else if a == "-isystem" && ai + 1 < cmd.arguments.len() {
                        ai += 1;
                        let p = PathBuf::from(&cmd.arguments[ai]);
                        inc_dirs.push(if p.is_absolute() { p } else { cmd.directory.join(p) });
                    }
                    ai += 1;
                }
            }
            let canon_proj = fs::canonicalize(&project_dir).unwrap_or_else(|_| project_dir.clone());
            let mut visited_files: HashSet<PathBuf> = HashSet::new();
            let mut queue: std::collections::VecDeque<PathBuf> = commands.iter().map(|c| c.file.clone()).collect();
            while let Some(cur) = queue.pop_front() {
                let canon_cur = fs::canonicalize(&cur).unwrap_or_else(|_| cur.clone());
                if !visited_files.insert(canon_cur.clone()) {
                    continue;
                }
                let Ok(text) = fs::read_to_string(&canon_cur) else { continue; };
                for line in text.lines() {
                    let t = line.trim_start();
                    if !t.starts_with("#include") && !t.starts_with("# include") {
                        continue;
                    }
                    let rest = t.split_once("include").map(|(_, r)| r.trim()).unwrap_or("");
                    let inc_name = if let Some(s) = rest.strip_prefix('"').and_then(|r| r.split('"').next()) {
                        s
                    } else if let Some(s) = rest.strip_prefix('<').and_then(|r| r.split('>').next()) {
                        s
                    } else {
                        continue;
                    };
                    if inc_name.is_empty() { continue; }
                    let mut resolved: Option<PathBuf> = None;
                    if let Some(parent) = canon_cur.parent() {
                        let cand = parent.join(inc_name);
                        if cand.is_file() { resolved = Some(cand); }
                    }
                    if resolved.is_none() {
                        for d in &inc_dirs {
                            let cand = d.join(inc_name);
                            if cand.is_file() { resolved = Some(cand); break; }
                        }
                    }
                    if let Some(hp) = resolved {
                        let canon_hp = fs::canonicalize(&hp).unwrap_or(hp);
                        if canon_hp.starts_with(&canon_proj) && !visited_files.contains(&canon_hp) {
                            let ext = canon_hp.extension().and_then(|e| e.to_str()).unwrap_or("");
                            let is_cpp_hdr = matches!(ext, "hpp" | "hh" | "hxx")
                                || (ext == "h" && fs::read_to_string(&canon_hp).map(|s| header_has_cpp_or_class_defs(&s)).unwrap_or(false));
                            if is_cpp_hdr {
                                def_headers.push(canon_hp.clone());
                            }
                            queue.push_back(canon_hp);
                        }
                    }
                }
            }
            def_headers.sort();
            def_headers.dedup();
        } else {
            let mut h_visited = HashSet::new();
            let _ = collect_def_headers_recursive(&project_dir, &project_dir, &excludes, &mut h_visited, &mut def_headers);
            def_headers.sort();
        }
        let existing: HashSet<PathBuf> = commands.iter().map(|c| c.file.clone()).collect();
        for h in def_headers {
            if exclude_tests && is_test_like_path(&h.to_string_lossy()) {
                continue;
            }
            if !existing.contains(&h) {
                let mut h_args = vec![
                    "clang".to_string(),
                    format!("-I{}", project_dir.display()),
                ];
                let inc_dir = project_dir.join("include");
                if inc_dir.is_dir() {
                    h_args.push(format!("-I{}", inc_dir.display()));
                }
                h_args.extend(extra_flags.iter().cloned());
                h_args.extend(dialect_flags.iter().cloned());
                tu_file_names.push(rel_tu_uri(&h));
                commands.push(CompileCommand {
                    directory: project_dir.clone(),
                    file: h,
                    arguments: h_args,
                });
            }
        }
        let mode_lbl = if fuzzy_mode { "Fuzzy (Embedded Tree-sitter + Preproc)" } else { "Auto-Fallback Fuzzy (Clang not found)" };
        println!("[Frontend] {}", mode_lbl);
        let fuzzy = FuzzyExtractor::new(&project_dir, &commands);
        fuzzy.extract_all_parallel(&commands, &cache_dir)?
    } else {
        match extractor.extract_all_batched_best_effort(&commands, &cache_dir) {
            Ok((opt_shards, hits, misses, dt)) => {
                let mut final_shards: Vec<Option<TuShard>> = opt_shards;
                let missing_idxs: Vec<usize> = final_shards
                    .iter()
                    .enumerate()
                    .filter_map(|(i, s)| s.is_none().then_some(i))
                    .collect();
                let clang_ok = commands.len() - missing_idxs.len();
                clang_units = clang_ok;
                let fuzzy_fb = missing_idxs.len();
                if !missing_idxs.is_empty() {
                    let fb_cmds: Vec<CompileCommand> = missing_idxs.iter().map(|&i| commands[i].clone()).collect();
                    let fuzzy = FuzzyExtractor::new(&project_dir, &commands);
                    let (fb_shards, _, _, _) = fuzzy.extract_all_parallel(&fb_cmds, &cache_dir)?;
                    for (slot, mut sh) in missing_idxs.into_iter().zip(fb_shards.into_iter()) {
                        for sp in &mut sh.node_span {
                            sp.file_id = slot as u32;
                        }
                        final_shards[slot] = Some(sh);
                    }
                }
                println!(
                    "[Frontend] Hybrid Clang+CFG: {}/{} TUs via Clang (clang::CFG::buildCFG), {}/{} fallback to Fuzzy",
                    clang_ok, commands.len(), fuzzy_fb, commands.len()
                );
                let shards: Vec<TuShard> = final_shards.into_iter().map(|s| s.unwrap()).collect();
                (shards, hits, misses, dt)
            }
            Err(err) => {
                eprintln!("[Frontend] Clang failed ({}); auto-falling back to Embedded Fuzzy mode", err);
                let fuzzy = FuzzyExtractor::new(&project_dir, &commands);
                fuzzy.extract_all_parallel(&commands, &cache_dir)?
            }
        }
    };

    // Unify per-shard `file_table` (main TU + included project headers) into global `tu_file_names`
    // and remap every `node_span.file_id` consistently without collapsing headers onto the TU slot.
    let mut global_file_to_id: std::collections::HashMap<String, u32> = std::collections::HashMap::new();
    for (idx, name) in tu_file_names.iter().enumerate() {
        global_file_to_id.entry(name.clone()).or_insert(idx as u32);
    }
    for (slot, sh) in shards.iter_mut().enumerate() {
        let tu_fid = slot as u32;
        if sh.file_table.is_empty() {
            for sp in &mut sh.node_span {
                sp.file_id = tu_fid;
            }
        } else {
            let mut local_to_global: Vec<u32> = Vec::with_capacity(sh.file_table.len());
            for (li, raw_path) in sh.file_table.iter().enumerate() {
                if li == 0 {
                    local_to_global.push(tu_fid);
                } else {
                    let norm = header_uri(&project_dir, &commands[slot].directory, Path::new(raw_path));
                    let gid = if let Some(&existing) = global_file_to_id.get(&norm) {
                        existing
                    } else {
                        let new_id = tu_file_names.len() as u32;
                        tu_file_names.push(norm.clone());
                        global_file_to_id.insert(norm, new_id);
                        new_id
                    };
                    local_to_global.push(gid);
                }
            }
            for sp in &mut sh.node_span {
                let lid = sp.file_id as usize;
                sp.file_id = local_to_global.get(lid).copied().unwrap_or(tu_fid);
            }
        }
    }

    // 2. Whole-Program Cross-TU Linker + LibraryModelDb + Andersen + SVFG + IFDS + Parallel PathCheck
    let t_deep = Instant::now();
    let lib_db = analysis_cfg.build_library_db();
    let summaries = compute_function_summaries_with_db(&shards, &lib_db);
    let andersen = solve_andersen_points_to(&shards);
    let svfg = Svfg::build(&shards, &andersen, &lib_db);
    // IFDS and path checks use distinct summary contexts. Share only immutable
    // inputs and the existing Rayon pool, and keep the output order unchanged.
    let (ifds_taint, (linked, path_rep)) = rayon::join(
        || run_ifds_taint(&shards, &svfg, &analysis_cfg, &lib_db),
        || {
            let linked = link_whole_program(&shards, &analysis_cfg, &andersen);
            let path_rep = run_path_sensitive_checks_with_db(
                &shards, &andersen, &summaries, &lib_db, &tu_file_names,
            );
            (linked, path_rep)
        },
    );
    let deep_dt = t_deep.elapsed();

    // 3. Direct-to-MmapMut Slab Write (drops heavy shard & extra columns immediately to minimize peak RSS)
    let slab_path = out_dir.join("graph.cpgslab");
    let merge_stats = merge_and_write_slab_with_extras(
        &shards,
        &linked.extra_nodes,
        &linked.extra_edges,
        &slab_path,
    )?;
    let link_summary = linked.summary;
    drop(linked.extra_nodes);
    drop(linked.extra_edges);
    // Shard-relative call nodes must be remapped before releasing the columns.
    let mut offset = 0;
    let mut indirect_sites = Vec::new();
    for shard in &shards {
        indirect_sites.extend(shard.call_sites.iter().filter(|c| c.is_indirect != 0)
            .map(|c| cpg_core::NodeId(offset + c.call_node)));
        offset += shard.num_nodes() as u32;
    }
    shards.iter_mut().for_each(TuShard::release_merged_columns);

    println!(
        "[Build] TUs: {} (cache hits: {}, misses: {}) | extract/load: {:.1} ms | deep-analysis: {:.1} ms | merge+mmap: {:.1} ms",
        commands.len(),
        hits,
        misses,
        extract_dt.as_secs_f64() * 1e3,
        deep_dt.as_secs_f64() * 1e3,
        merge_stats.total_time.as_secs_f64() * 1e3,
    );

    // 4. Zero-copy MmapGraph::open + MISRA/CERT Rules + Audit
    let t_open = Instant::now();
    let graph = MmapGraph::open(&slab_path)?;
    let conc_rep = run_concurrency_analysis(&shards, &graph, &summaries, &tu_file_names);
    drop(shards);
    let open_ms = t_open.elapsed().as_secs_f64() * 1e3;

    let count_edges = |l: EdgeLayer| graph.edge_layer(l).map_or(0, |c| c.num_edges());
    println!(
        "[Graph] open: {:.3} ms | slab: {:.2} MiB | nodes: {} | symbols: {}",
        open_ms,
        graph.file_size_bytes() as f64 / (1024.0 * 1024.0),
        graph.num_nodes(),
        graph.num_symbols(),
    );
    println!(
        "[Edges] AST: {} | CFG: {} | CDG: {} | Call: {} | IndirectCall: {} | PointsTo: {} | DataFlow: {} | STM: {} | MsgFlow: {}",
        count_edges(EdgeLayer::Ast),
        count_edges(EdgeLayer::Cfg),
        count_edges(EdgeLayer::Cdg),
        count_edges(EdgeLayer::Call),
        count_edges(EdgeLayer::IndirectCall),
        count_edges(EdgeLayer::PointsTo),
        count_edges(EdgeLayer::DataFlow),
        count_edges(EdgeLayer::StateTransition),
        count_edges(EdgeLayer::MsgFlow),
    );
    println!(
        "[Links] fn_ptr_entries: {} | indirect_calls: {} | stm: {} (states={}, ev={}, trans={}, dead={}) | msg_channels: {} (edges={})",
        link_summary.fn_ptr_table_entries,
        link_summary.indirect_calls_resolved,
        link_summary.stm_tables_detected,
        link_summary.stm_states,
        link_summary.stm_events,
        link_summary.stm_transitions,
        link_summary.stm_dead_states.len(),
        link_summary.msg_channels,
        link_summary.msg_flow_edges,
    );
    println!(
        "[Deep] Andersen: constraints={}, heap_sites={}, alias_vars={}, scc_collapsed={}, iters={} | SVFG: edges={} (mem_ssa={}, lib={}) | IFDS: paths={}, summaries={}, traces={}",
        andersen.total_constraints,
        andersen.heap_alloc_sites,
        andersen.resolved_alias_vars,
        andersen.scc_collapsed,
        andersen.iterations,
        svfg.total_edges(),
        svfg.indirect_mem_edges,
        svfg.lib_model_edges,
        ifds_taint.path_edges_explored,
        ifds_taint.summary_edges_created,
        ifds_taint.traces.len(),
    );
    println!(
        "[Path/Conc] OOB={}, UAF/DF={}, DivZero={}, NullDeref={} (guarded_suppressed={}, abs_interp_suppressed={}, smt_verified={}) | Concurrency: lock_edges={}, deadlocks={}, mhp_races={}",
        path_rep.oob_findings,
        path_rep.uaf_double_free_findings,
        path_rep.div_zero_findings,
        path_rep.null_deref_findings,
        path_rep.guarded_false_positives_suppressed,
        path_rep.abstract_interp_suppressed,
        path_rep.z3_smt_verified,
        conc_rep.lock_edges,
        conc_rep.deadlocks_detected,
        conc_rep.mhp_races_detected,
    );

    if enable_llvm_ir {
        let t_ir = Instant::now();
        let ir_sum = analyze_llvm_ssa(&commands)?;
        println!(
            "[LLVM IR/SSA] {:.1} ms | TUs={}, ssa_fns={}, phi={}, gep_fields={}, indirect_calls={}, param_to_ret={}",
            t_ir.elapsed().as_secs_f64() * 1e3,
            ir_sum.tus_analyzed,
            ir_sum.ssa_functions,
            ir_sum.phi_nodes,
            ir_sum.gep_field_ops,
            ir_sum.indirect_call_insts,
            ir_sum.param_to_ret_flows,
        );
    }
    let misra_rep = run_misra_cert_rules(&graph, &tu_file_names);
    let audit = run_audit_with_ifds(&graph, &analysis_cfg, &link_summary, Some(&ifds_taint), &tu_file_names);
    println!(
        "[MISRA/CERT] recursion_cycles(17.2)={}, heap_alloc(21.3)={}, unsafe_str(STR31-C)={} | Audit sinks={}, taint_paths={}",
        misra_rep.recursive_cycles,
        misra_rep.dynamic_alloc_violations,
        misra_rep.unsafe_string_violations,
        audit.sink_calls_found,
        audit.taint_paths_found,
    );

    // Combine all findings into unified deduplicated SARIF 2.1.0 list
    let mut all_findings = audit.findings;
    all_findings.extend(path_rep.findings);
    all_findings.extend(conc_rep.findings);
    all_findings.extend(misra_rep.findings);
    all_findings = dedup_findings(all_findings);
    all_findings.retain(|f| {
        finding_matches_profile(&f.rule_id, profile)
            && (profile != OutputProfile::BugOnly || f.confidence != cpg_io::Confidence::Low)
            && (!exclude_tests || !is_test_like_path(&f.file_uri))
    });

    if let Some(ref bpath) = baseline_path {
        let diff = diff_against_baseline(bpath, &all_findings)?;
        println!(
            "[Baseline Diff] new={}, persisting={}, resolved={}",
            diff.new_findings.len(),
            diff.persisting_count,
            diff.resolved_count
        );
        let _ = export_findings_sarif_with_root(
            "cpg-engine",
            &diff.new_findings,
            Some(&project_dir),
            out_dir.join("new_findings.sarif"),
        )?;
    }

    // 5. Joern v4 FlatGraph (.fg) Export + Full Round-Trip Verification
    let fg_path = out_dir.join("graph.fg");
    let fg_stats = export_flatgraph_v4_with_files(&graph, &tu_file_names, Some(&project_dir), &fg_path)?;
    let fg_verify = verify_flatgraph_v4(&fg_path)?;
    println!(
        "[FlatGraph v4] wrote {:.2} MiB in {:.1} ms | verified OK (version={}, kinds={}, nodes={}, edge_blocks={}, refs_checked={}, strings={})",
        fg_stats.file_bytes as f64 / (1024.0 * 1024.0),
        fg_stats.elapsed.as_secs_f64() * 1e3,
        fg_verify.version,
        fg_verify.node_kinds,
        fg_verify.total_nodes,
        fg_verify.edge_blocks_verified,
        fg_verify.total_refs_checked,
        fg_verify.string_pool_count,
    );

    for sym in &impacts {
        let imp = compute_impact(&graph, sym, 8);
        println!(
            "[Impact] symbol=`{}` | seeds: {} | forward_impact: {} nodes | backward_deps: {} nodes",
            imp.symbol, imp.seed_nodes, imp.forward_impact_nodes, imp.backward_dependency_nodes
        );
    }

    if !impacts.is_empty() {
        callers::export(&graph, &tu_file_names, &project_dir, &out_dir, &impacts, impact_depth)?;
    }

    // 6. Parallel Exports (SARIF 2.1.0, TSV, NDJSON, Mermaid, DOT, Interactive Web UI)
    let fn_nodes = filter_nodes_by_kind(&graph, NodeKind::FunctionDecl);
    let call_nodes = filter_nodes_by_kind(&graph, NodeKind::CallExpr);
    let fn_defs = fn_nodes
        .iter()
        .filter(|&&n| (graph.node_flags()[n.0 as usize] & NodeFlags::IS_DEFINITION) != 0)
        .count();
    let struct_cnt = count_nodes_by_kind(&graph, NodeKind::RecordDecl);

    let proj_name = project_dir
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("project");
    let t_exp = Instant::now();
    let _ = export_nodes_tsv_parallel(&graph, &fn_nodes, out_dir.join("functions.tsv"))?;
    let _ = export_nodes_ndjson_parallel(&graph, &call_nodes, out_dir.join("calls.ndjson"))?;
    let _ = export_findings_sarif_with_root("cpg-engine", &all_findings, Some(&project_dir), out_dir.join("findings.sarif"))?;
    let mmd_edges = export_mermaid(&graph, out_dir.join("graph.mmd"), 200)?;
    let dot_edges = export_dot(&graph, out_dir.join("graph.dot"), 500)?;
    let neo4j_stats = export_neo4j_csv_joern_parallel_with_root(&graph, &tu_file_names, Some(&project_dir), out_dir.join("neo4j"))?;
    let ui_bytes = export_interactive_webui(
        proj_name,
        &graph,
        &all_findings,
        out_dir.join("graph_explorer.html"),
    )?;
    let exp_ms = t_exp.elapsed().as_secs_f64() * 1e3;

    println!(
        "[Export] {:.2} ms | profile={} | findings={} | FunctionDecl={} (defs={}), RecordDecl={}, CallExpr={} | Mermaid={}, DOT={}, WebUI={:.1} KiB",
        exp_ms,
        profile.as_str(),
        all_findings.len(),
        fn_nodes.len(),
        fn_defs,
        struct_cnt,
        call_nodes.len(),
        mmd_edges,
        dot_edges,
        ui_bytes as f64 / 1024.0,
    );
    println!(
        "[Neo4j CSV] {:.2} ms | {:.2} MiB ({:.1} MiB/s) | nodes={}, edges={} -> {}/neo4j/",
        neo4j_stats.elapsed.as_secs_f64() * 1e3,
        neo4j_stats.total_bytes as f64 / (1024.0 * 1024.0),
        (neo4j_stats.total_bytes as f64 / (1024.0 * 1024.0)) / neo4j_stats.elapsed.as_secs_f64().max(1e-6),
        neo4j_stats.num_nodes,
        neo4j_stats.num_edges,
        out_dir.display(),
    );

    let indirect = graph.edge_layer(EdgeLayer::IndirectCall);
    let unresolved = indirect_sites.iter().filter(|&&node| {
        indirect.as_ref().map_or(true, |layer| layer.neighbors(node).is_empty())
    }).count();
    if emit_points_to {
        let points: std::collections::BTreeMap<_, _> = andersen.pts.iter().map(|(name, targets)| {
            let mut sorted: Vec<_> = targets.iter().collect();
            sorted.sort_unstable();
            (name, sorted)
        }).collect();
        std::fs::write(out_dir.join("points-to.json"), serde_json::to_vec_pretty(&points)?)?;
    }
    let budget = budget::snapshot();
    let mut incomplete = Vec::new();
    if clang_units < commands.len() {
        incomplete.push("non_clang_units");
    }
    if andersen.truncated {
        incomplete.push("andersen_truncated");
    }
    if ifds_taint.truncated {
        incomplete.push("ifds_truncated");
    }
    if budget["cutoffs"].as_u64().unwrap_or(0) > 0 {
        incomplete.push("worklist_cutoff");
    }
    if budget["path_5_work"]["visit_cap_skips"].as_u64().unwrap_or(0) > 0 {
        incomplete.push("visit_coverage_unverified");
    }
    if !incomplete.is_empty() {
        eprintln!("[Quality] incomplete Clang analysis: {}", incomplete.join(", "));
    }
    let quality = serde_json::json!({
        "andersen_coverage": andersen.coverage, "andersen_iterations": andersen.iterations,
        "andersen_truncated": andersen.truncated, "ifds_truncated": ifds_taint.truncated,
        "schema": 1, "budget": budget, "incomplete_reasons": incomplete,
        "tus": commands.len(), "clang_tus": clang_units,
        "fuzzy_tus": commands.len() - clang_units,
        "cache_hits": hits, "cache_misses": misses,
        "indirect_sites": indirect_sites.len(), "unresolved_indirect": unresolved,
        "extract_ms": extract_dt.as_secs_f64()*1000.0,
        "analysis_ms": deep_dt.as_secs_f64()*1000.0,
    });
    std::fs::write(out_dir.join("analysis-quality.json"), serde_json::to_vec_pretty(&quality)?)?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_named_headers_resolve_against_their_compile_directories() {
        let dir = std::env::temp_dir().join(format!("cpc-header-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let root = dir.canonicalize().unwrap();
        for name in ["left", "right"] {
            let base = root.join(name);
            fs::create_dir(&base).unwrap();
            let header = base.join("common.h");
            fs::write(&header, "").unwrap();
            let expected = format!("{name}/common.h");
            assert_eq!(header_uri(&root, &base, Path::new("./common.h")), expected);
            assert_eq!(header_uri(&root, &base, &header), expected);
            let other = base.join(format!("../{name}/common.h"));
            assert_eq!(header_uri(&root, &base, &other), expected);
            fs::remove_file(header).unwrap();
            fs::remove_dir(base).unwrap();
        }
        fs::remove_dir(root).unwrap();
    }

    #[test]
    fn profile_filtering_separates_bugs_from_misra_and_audit() {
        assert!(finding_matches_profile("CWE-120-OOB", OutputProfile::All));
        assert!(finding_matches_profile("MISRA-C-17.2-RECURSION", OutputProfile::All));
        assert!(finding_matches_profile("CPP-MEM-001", OutputProfile::All));

        assert!(finding_matches_profile("CWE-416-UAF", OutputProfile::BugOnly));
        assert!(finding_matches_profile("CPP-TAINT-FLOW", OutputProfile::BugOnly));
        assert!(finding_matches_profile("CPP-STM-DEAD-STATE", OutputProfile::BugOnly));
        assert!(!finding_matches_profile("MISRA-C-21.3", OutputProfile::BugOnly));
        assert!(!finding_matches_profile("CERT-STR31-C", OutputProfile::BugOnly));
        assert!(!finding_matches_profile("CPP-ALLOC-001", OutputProfile::BugOnly));

        assert!(finding_matches_profile("MISRA-C-21.3", OutputProfile::Misra));
        assert!(finding_matches_profile("CERT-STR31-C", OutputProfile::Misra));
        assert!(!finding_matches_profile("CWE-476-NULL-DEREF", OutputProfile::Misra));
        assert!(!finding_matches_profile("CPP-TAINT-FLOW", OutputProfile::Misra));
    }

    #[test]
    fn test_like_path_detection_handles_dirs_and_filenames() {
        assert!(is_test_like_path("tests/unity_test.c"));
        assert!(is_test_like_path("fuzzing/fuzz_main.c"));
        assert!(is_test_like_path("src/test.c"));
        assert!(is_test_like_path("src\\examples\\demo.cpp"));
        assert!(is_test_like_path("parser_test.cc"));
        assert!(is_test_like_path("bench/run.c"));
        assert!(is_test_like_path("xmltest.cpp"));
        assert!(is_test_like_path("contrib/puff/pufftest.c"));
        assert!(is_test_like_path("contrib/testzlib/testzlib.c"));

        assert!(!is_test_like_path("cJSON.c"));
        assert!(!is_test_like_path("src/inflate.c"));
        assert!(!is_test_like_path("src/attestation.c"));
        assert!(!is_test_like_path("include/testing_util.h"));
    }
}
