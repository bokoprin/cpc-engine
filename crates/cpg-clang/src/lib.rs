pub mod dialect;
pub use dialect::{intercept_build, CompilerDialect};

use anyhow::{bail, Context, Result};
use cpg_builder::{
    read_tushard_stream, CompileCommand, TuCache, TuDiskCache, TuExtractor, TuShard,
};
use rayon::prelude::*;
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// RAII guard that removes temporary files when dropped.
struct TempFilesGuard(Vec<PathBuf>);

impl Drop for TempFilesGuard {
    fn drop(&mut self) {
        for p in &self.0 {
            let _ = fs::remove_file(p);
        }
    }
}

fn escape_tsv_field(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            other => out.push(other),
        }
    }
    out
}

fn is_compiler_wrapper(arg: &str) -> bool {
    let base = Path::new(arg)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(arg);
    matches!(base, "ccache" | "sccache" | "distcc" | "icecc")
}

fn is_compiler_driver(arg: &str) -> bool {
    let base = Path::new(arg)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(arg);
    let stem = base.strip_suffix(".exe").unwrap_or(base);
    matches!(stem, "cc" | "c++" | "gcc" | "g++" | "clang" | "clang++" | "cl")
        || stem.starts_with("gcc-")
        || stem.starts_with("g++-")
        || stem.starts_with("clang-")
        || stem.starts_with("clang++-")
        || stem.ends_with("-gcc")
        || stem.ends_with("-g++")
        || stem.ends_with("-clang")
        || stem.ends_with("-clang++")
        || stem.ends_with("-cc")
        || stem.ends_with("-c++")
}

fn is_source_file_arg(arg: &str) -> bool {
    if arg.starts_with('-') {
        return false;
    }
    matches!(
        Path::new(arg).extension().and_then(|s| s.to_str()),
        Some("c" | "cc" | "cpp" | "cxx" | "C" | "m" | "mm")
    )
}

/// High-speed native C++ Clang LibTooling binary extractor (`cpg-clang-extract`).
/// Supports both single-TU extraction (`TuExtractor`) and persistent multi-worker `--batch` mode
/// (loads `libclang-cpp.so` once per CPU core instead of once per TU).
pub struct ClangNativeExtractor {
    pub extractor_bin: PathBuf,
}

impl ClangNativeExtractor {
    pub fn new(extractor_bin: impl Into<PathBuf>) -> Self {
        let p = extractor_bin.into();
        let abs = fs::canonicalize(&p).unwrap_or(p);
        Self { extractor_bin: abs }
    }

    pub fn discover() -> PathBuf {
        let bin_name = if cfg!(windows) {
            "cpg-clang-extract.exe"
        } else {
            "cpg-clang-extract"
        };
        if let Ok(env_p) = std::env::var("CPG_CLANG_EXTRACT") {
            let p = PathBuf::from(env_p);
            if p.is_file() {
                return fs::canonicalize(&p).unwrap_or(p);
            }
        }
        if let Ok(exe) = std::env::current_exe() {
            if let Some(dir) = exe.parent() {
                let sibling = dir.join(bin_name);
                if sibling.is_file() {
                    return sibling;
                }
            }
        }
        let repo_tool = PathBuf::from("tools/cpg-clang-extract").join(bin_name);
        if repo_tool.is_file() {
            return fs::canonicalize(&repo_tool).unwrap_or(repo_tool);
        }
        PathBuf::from(bin_name)
    }

    pub fn filter_clang_args(cmd: &CompileCommand) -> Vec<String> {
        let mut out = Vec::new();
        let mut skip_next = false;
        let file_str = cmd.file.to_string_lossy();
        let mut start_idx = 0usize;
        if let Some(first) = cmd.arguments.first() {
            if is_compiler_wrapper(first) {
                start_idx = 1;
            }
        }
        if let Some(driver) = cmd.arguments.get(start_idx) {
            if is_compiler_driver(driver) {
                start_idx += 1;
            }
        }

        for arg in &cmd.arguments[start_idx..] {
            if skip_next {
                skip_next = false;
                continue;
            }
            if matches!(arg.as_str(), "-o" | "-MF" | "-MT" | "-MQ") {
                skip_next = true;
                continue;
            }
            if (arg.starts_with("-o") && arg.len() > 2)
                || (arg.starts_with("-MF") && arg.len() > 3)
                || (arg.starts_with("-MT") && arg.len() > 3)
                || (arg.starts_with("-MQ") && arg.len() > 3)
            {
                continue;
            }
            if matches!(arg.as_str(), "-c" | "-MD" | "-MMD" | "-MP")
                || arg.as_str() == file_str.as_ref()
                || is_source_file_arg(arg)
            {
                continue;
            }
            out.push(arg.clone());
        }
        out
    }

    /// Persistent worker batch extraction with BLAKE3 disk cache:
    /// Spawns at most `N_threads` persistent `cpg-clang-extract --batch` processes,
    /// eliminating per-TU `ld.so` + `libclang-cpp.so` startup overhead.
    pub fn extract_all_batched(
        &self,
        commands: &[CompileCommand],
        cache_dir: &std::path::Path,
    ) -> Result<(Vec<TuShard>, usize, usize, Duration)> {
        let t0 = Instant::now();
        // Never reuse a partial AST from a best-effort run in an accuracy run.
        let strict = std::env::var("CPG_STRICT_CLANG").as_deref() == Ok("1");
        let disk_cache = if strict {
            TuDiskCache::open(&cache_dir.join("strict-clang"))?
        } else {
            TuDiskCache::open(cache_dir)?
        };

        // 1. Parallel BLAKE3 hashing + cache lookup
        let probes: Vec<(usize, [u8; 32], Option<TuShard>)> = commands
            .par_iter()
            .enumerate()
            .map(|(idx, cmd)| -> Result<_> {
                let digest = TuCache::hash_tu(cmd)?;
                let cached = disk_cache.load(&digest)?;
                Ok((idx, digest, cached))
            })
            .collect::<Result<Vec<_>>>()?;

        let mut results: Vec<Option<TuShard>> = (0..commands.len()).map(|_| None).collect();
        let mut misses: Vec<(usize, [u8; 32])> = Vec::new();
        let mut hits = 0usize;

        for (idx, digest, opt) in probes {
            if let Some(sh) = opt {
                results[idx] = Some(sh);
                hits += 1;
            } else {
                misses.push((idx, digest));
            }
        }

        let miss_count = misses.len();
        if !misses.is_empty() {
            let workers = rayon::current_num_threads().max(1).min(miss_count);
            let chunk_size = (miss_count + workers - 1) / workers;
            let pid = std::process::id();

            let extracted_batches: Vec<Vec<(usize, [u8; 32], TuShard)>> = misses
                .par_chunks(chunk_size)
                .enumerate()
                .map(|(w_idx, chunk)| -> Result<Vec<(usize, [u8; 32], TuShard)>> {
                    let batch_seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                    let batch_file = std::env::temp_dir()
                        .join(format!("cpg_batch_{}_{}_{}.tsv", pid, w_idx, batch_seq));
                    let mut guard = TempFilesGuard(vec![batch_file.clone()]);
                    let mut job_outputs: Vec<(usize, [u8; 32], PathBuf)> =
                        Vec::with_capacity(chunk.len());
                    {
                        let mut bw = BufWriter::new(File::create(&batch_file)?);
                        for &(tu_idx, digest) in chunk {
                            let cmd = &commands[tu_idx];
                            let shard_seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                            let out_tmp = std::env::temp_dir().join(format!(
                                "cpg_bsh_{}_{}_{}_{}.tushard",
                                pid, w_idx, tu_idx, shard_seq
                            ));
                            guard.0.push(out_tmp.clone());
                            write!(
                                bw,
                                "{}\t{}\t{}\t{}",
                                tu_idx,
                                escape_tsv_field(&cmd.file.to_string_lossy()),
                                escape_tsv_field(&out_tmp.to_string_lossy()),
                                escape_tsv_field(&cmd.directory.to_string_lossy()),
                            )?;
                            for a in Self::filter_clang_args(cmd) {
                                write!(bw, "\t{}", escape_tsv_field(&a))?;
                            }
                            writeln!(bw)?;
                            job_outputs.push((tu_idx, digest, out_tmp));
                        }
                        bw.flush()?;
                    }

                    let output = Command::new(&self.extractor_bin)
                        .arg("--batch")
                        .arg(&batch_file)
                        .output()
                        .with_context(|| {
                            format!(
                                "failed to execute batch worker {}",
                                self.extractor_bin.display()
                            )
                        })?;
                    if !output.status.success() {
                        let stderr = String::from_utf8_lossy(&output.stderr);
                        bail!(
                            "cpg-clang-extract --batch exited with {}: {}",
                            output.status,
                            stderr.trim()
                        );
                    }

                    let mut out_shards = Vec::with_capacity(job_outputs.len());
                    for (tu_idx, digest, out_tmp) in job_outputs {
                        let f = File::open(&out_tmp).with_context(|| {
                            format!("missing batch output shard {}", out_tmp.display())
                        })?;
                        let shard = read_tushard_stream(BufReader::with_capacity(256 * 1024, f))?;
                        disk_cache.save(&digest, &shard)?;
                        out_shards.push((tu_idx, digest, shard));
                    }
                    Ok(out_shards)
                })
                .collect::<Result<Vec<_>>>()?;

            for batch in extracted_batches {
                for (tu_idx, _, shard) in batch {
                    results[tu_idx] = Some(shard);
                }
            }
        }

        let shards: Vec<TuShard> = results
            .into_iter()
            .enumerate()
            .map(|(i, o)| o.with_context(|| format!("missing extracted shard for TU {}", i)))
            .collect::<Result<Vec<_>>>()?;
        Ok((shards, hits, miss_count, t0.elapsed()))
    }

    /// Best-effort per-TU batched Clang extraction: never fails the whole project if
    /// individual TUs fail to parse (e.g. OS-specific headers); failed TUs return `None`
    /// so the caller can fall back to `FuzzyExtractor` only for those specific TUs.
    pub fn extract_all_batched_best_effort(
        &self,
        commands: &[CompileCommand],
        cache_dir: &std::path::Path,
    ) -> Result<(Vec<Option<TuShard>>, usize, usize, Duration)> {
        let t0 = Instant::now();
        // Never reuse a partial AST from a best-effort run in an accuracy run.
        let strict = std::env::var("CPG_STRICT_CLANG").as_deref() == Ok("1");
        let disk_cache = if strict {
            TuDiskCache::open(&cache_dir.join("strict-clang"))?
        } else {
            TuDiskCache::open(cache_dir)?
        };

        let probes: Vec<(usize, [u8; 32], Option<TuShard>)> = commands
            .par_iter()
            .enumerate()
            .map(|(idx, cmd)| -> Result<_> {
                let digest = TuCache::hash_tu(cmd)?;
                let cached = disk_cache.load(&digest)?;
                Ok((idx, digest, cached))
            })
            .collect::<Result<Vec<_>>>()?;

        let mut results: Vec<Option<TuShard>> = (0..commands.len()).map(|_| None).collect();
        let mut misses: Vec<(usize, [u8; 32])> = Vec::new();
        let mut hits = 0usize;

        for (idx, digest, opt) in probes {
            if let Some(sh) = opt {
                results[idx] = Some(sh);
                hits += 1;
            } else {
                misses.push((idx, digest));
            }
        }

        let miss_count = misses.len();
        if !misses.is_empty() {
            let workers = rayon::current_num_threads().max(1).min(miss_count);
            let chunk_size = (miss_count + workers - 1) / workers;
            let pid = std::process::id();

            let extracted_batches: Vec<(Vec<(usize, Option<TuShard>)>, Vec<String>)> = misses
                .par_chunks(chunk_size)
                .enumerate()
                .map(|(w_idx, chunk)| -> Result<(Vec<(usize, Option<TuShard>)>, Vec<String>)> {
                    let batch_seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                    let batch_file = std::env::temp_dir()
                        .join(format!("cpg_batch_{}_{}_{}.tsv", pid, w_idx, batch_seq));
                    let mut guard = TempFilesGuard(vec![batch_file.clone()]);
                    let mut job_outputs: Vec<(usize, [u8; 32], PathBuf)> =
                        Vec::with_capacity(chunk.len());
                    {
                        let mut bw = BufWriter::new(File::create(&batch_file)?);
                        for &(tu_idx, digest) in chunk {
                            let cmd = &commands[tu_idx];
                            let shard_seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                            let out_tmp = std::env::temp_dir().join(format!(
                                "cpg_bsh_{}_{}_{}_{}.tushard",
                                pid, w_idx, tu_idx, shard_seq
                            ));
                            guard.0.push(out_tmp.clone());
                            write!(
                                bw,
                                "{}\t{}\t{}\t{}",
                                tu_idx,
                                escape_tsv_field(&cmd.file.to_string_lossy()),
                                escape_tsv_field(&out_tmp.to_string_lossy()),
                                escape_tsv_field(&cmd.directory.to_string_lossy()),
                            )?;
                            for a in Self::filter_clang_args(cmd) {
                                write!(bw, "\t{}", escape_tsv_field(&a))?;
                            }
                            writeln!(bw)?;
                            job_outputs.push((tu_idx, digest, out_tmp));
                        }
                        bw.flush()?;
                    }

                    let output = Command::new(&self.extractor_bin)
                        .arg("--batch")
                        .arg(&batch_file)
                        .output()
                        .with_context(|| {
                            format!(
                                "failed to execute batch worker {}",
                                self.extractor_bin.display()
                            )
                        })?;

                    let mut missing_headers: Vec<String> = Vec::new();
                    let stderr_s = String::from_utf8_lossy(&output.stderr);
                    for line in stderr_s.lines() {
                        if let Some(pos) = line.find("' file not found") {
                            let prefix = &line[..pos];
                            if let Some(q) = prefix.rfind('\'') {
                                let hdr = &prefix[q + 1..];
                                if !hdr.is_empty()
                                    && !hdr.starts_with('/')
                                    && !hdr.contains("..")
                                    && hdr.len() < 160
                                {
                                    missing_headers.push(hdr.to_string());
                                }
                            }
                        }
                    }

                    let batch_failed = !output.status.success();
                    let mut out_shards = Vec::with_capacity(job_outputs.len());
                    for (tu_idx, digest, out_tmp) in job_outputs {
                        if let Ok(f) = File::open(&out_tmp) {
                            if let Ok(shard) = read_tushard_stream(BufReader::with_capacity(256 * 1024, f)) {
                                if !shard.node_kind.is_empty() {
                                    let _ = disk_cache.save(&digest, &shard);
                                    out_shards.push((tu_idx, Some(shard)));
                                    continue;
                                }
                            }
                        }
                        // Crash isolation: if the batch worker exited abnormally before reaching this TU,
                        // retry this single TU in an isolated subprocess so one failing TU never cascades.
                        if batch_failed {
                            let cmd = &commands[tu_idx];
                            let mut iso = Command::new(&self.extractor_bin);
                            iso.arg(&cmd.file)
                                .arg(&out_tmp)
                                .arg(tu_idx.to_string())
                                .args(Self::filter_clang_args(cmd));
                            if cmd.directory.is_dir() {
                                iso.current_dir(&cmd.directory);
                            }
                            if let Ok(iso_out) = iso.output() {
                                if iso_out.status.success() {
                                    if let Ok(f) = File::open(&out_tmp) {
                                        if let Ok(shard) = read_tushard_stream(BufReader::with_capacity(256 * 1024, f)) {
                                            if !shard.node_kind.is_empty() {
                                                let _ = disk_cache.save(&digest, &shard);
                                                out_shards.push((tu_idx, Some(shard)));
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        out_shards.push((tu_idx, None));
                    }
                    Ok((out_shards, missing_headers))
                })
                .collect::<Result<Vec<_>>>()?;

            let mut all_missing: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
            let mut failed_misses: Vec<(usize, [u8; 32])> = Vec::new();
            let digest_map: std::collections::HashMap<usize, [u8; 32]> =
                misses.iter().copied().collect();
            for (batch, mh) in extracted_batches {
                for h in mh {
                    all_missing.insert(h);
                }
                for (tu_idx, shard_opt) in batch {
                    if shard_opt.is_none() {
                        if let Some(&d) = digest_map.get(&tu_idx) {
                            failed_misses.push((tu_idx, d));
                        }
                    }
                    results[tu_idx] = shard_opt;
                }
            }

            // Step 4: Missing Generated-Header Virtual Stub Fallback (up to 2 passes)
            // When compile_commands.json is absent and Clang fails on missing build-generated headers
            // (e.g. config.h, version.h, generated *_config.hpp), synthesize safe empty `#pragma once` stubs
            // in a temporary `-isystem` directory and retry failed TUs before falling back to Fuzzy!
            if strict {
                for (index, _) in &failed_misses {
                    eprintln!("[Clang] incomplete TU: {}", commands[*index].file.display());
                }
            } else if !failed_misses.is_empty() && !all_missing.is_empty() {
                let stub_seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                let stub_dir = std::env::temp_dir().join(format!("cpg_stubs_{}_{}", pid, stub_seq));
                let _ = std::fs::create_dir_all(&stub_dir);
                let mut cur_failed = failed_misses;
                for _pass in 0..2 {
                    if cur_failed.is_empty() || all_missing.is_empty() {
                        break;
                    }
                    for hdr in &all_missing {
                        let hp = stub_dir.join(hdr);
                        if !hp.exists() {
                            if let Some(par) = hp.parent() {
                                let _ = std::fs::create_dir_all(par);
                            }
                            let _ = std::fs::write(&hp, "#pragma once
");
                        }
                    }
                    let retry_workers = rayon::current_num_threads().max(1).min(cur_failed.len());
                    let retry_chunk = (cur_failed.len() + retry_workers - 1) / retry_workers;
                    let stub_flag = format!("-isystem{}", stub_dir.to_string_lossy());
                    let retry_batches: Vec<(Vec<(usize, Option<TuShard>)>, Vec<String>)> = cur_failed
                        .par_chunks(retry_chunk)
                        .enumerate()
                        .map(|(w_idx, chunk)| -> Result<(Vec<(usize, Option<TuShard>)>, Vec<String>)> {
                            let bseq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                            let bfile = std::env::temp_dir()
                                .join(format!("cpg_rbatch_{}_{}_{}.tsv", pid, w_idx, bseq));
                            let mut guard = TempFilesGuard(vec![bfile.clone()]);
                            let mut jobs: Vec<(usize, [u8; 32], PathBuf)> = Vec::with_capacity(chunk.len());
                            {
                                let mut bw = BufWriter::new(File::create(&bfile)?);
                                for &(tu_idx, digest) in chunk {
                                    let cmd = &commands[tu_idx];
                                    let sseq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                                    let out_tmp = std::env::temp_dir().join(format!(
                                        "cpg_rbsh_{}_{}_{}_{}.tushard",
                                        pid, w_idx, tu_idx, sseq
                                    ));
                                    guard.0.push(out_tmp.clone());
                                    write!(
                                        bw,
                                        "{}	{}	{}	{}",
                                        tu_idx,
                                        escape_tsv_field(&cmd.file.to_string_lossy()),
                                        escape_tsv_field(&out_tmp.to_string_lossy()),
                                        escape_tsv_field(&cmd.directory.to_string_lossy()),
                                    )?;
                                    for a in Self::filter_clang_args(cmd) {
                                        write!(bw, "	{}", escape_tsv_field(&a))?;
                                    }
                                    write!(bw, "	{}", escape_tsv_field(&stub_flag))?;
                                    writeln!(bw)?;
                                    jobs.push((tu_idx, digest, out_tmp));
                                }
                                bw.flush()?;
                            }
                            let output = Command::new(&self.extractor_bin)
                                .arg("--batch")
                                .arg(&bfile)
                                .output()?;
                            let mut more_missing = Vec::new();
                            let stderr_s = String::from_utf8_lossy(&output.stderr);
                            for line in stderr_s.lines() {
                                if let Some(pos) = line.find("' file not found") {
                                    let prefix = &line[..pos];
                                    if let Some(q) = prefix.rfind('\'') {
                                        let hdr = &prefix[q + 1..];
                                        if !hdr.is_empty() && !hdr.starts_with('/') && !hdr.contains("..") && hdr.len() < 160 {
                                            more_missing.push(hdr.to_string());
                                        }
                                    }
                                }
                            }
                            let mut out_shards = Vec::with_capacity(jobs.len());
                            for (tu_idx, digest, out_tmp) in jobs {
                                if let Ok(f) = File::open(&out_tmp) {
                                    if let Ok(shard) = read_tushard_stream(BufReader::with_capacity(256 * 1024, f)) {
                                        if shard.node_kind.len() > 2 {
                                            let _ = disk_cache.save(&digest, &shard);
                                            out_shards.push((tu_idx, Some(shard)));
                                            continue;
                                        }
                                    }
                                }
                                out_shards.push((tu_idx, None));
                            }
                            Ok((out_shards, more_missing))
                        })
                        .collect::<Result<Vec<_>>>()?;

                    let mut next_failed = Vec::new();
                    let prev_missing_len = all_missing.len();
                    for (batch, mh) in retry_batches {
                        for h in mh {
                            all_missing.insert(h);
                        }
                        for (tu_idx, shard_opt) in batch {
                            if let Some(sh) = shard_opt {
                                results[tu_idx] = Some(sh);
                            } else if let Some(&d) = digest_map.get(&tu_idx) {
                                next_failed.push((tu_idx, d));
                            }
                        }
                    }
                    cur_failed = next_failed;
                    if all_missing.len() == prev_missing_len {
                        break;
                    }
                }
                let _ = std::fs::remove_dir_all(&stub_dir);
            }
        }

        Ok((results, hits, miss_count, t0.elapsed()))
    }
}

impl Default for ClangNativeExtractor {
    fn default() -> Self {
        Self::new(Self::discover())
    }
}

impl TuExtractor for ClangNativeExtractor {
    fn extract(&self, cmd: &CompileCommand, tu_index: usize) -> Result<TuShard> {
        let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp_path = std::env::temp_dir().join(format!(
            "cpg_native_{}_{}_{}.tushard",
            std::process::id(),
            tu_index,
            seq
        ));
        let _guard = TempFilesGuard(vec![tmp_path.clone()]);

        let mut proc = Command::new(&self.extractor_bin);
        if cmd.directory.exists() {
            proc.current_dir(&cmd.directory);
        }
        proc.arg(&cmd.file)
            .arg(&tmp_path)
            .arg(tu_index.to_string())
            .arg("--");
        for a in Self::filter_clang_args(cmd) {
            proc.arg(a);
        }

        let output = proc.output().with_context(|| {
            format!(
                "failed to execute native Clang extractor `{}` on {}",
                self.extractor_bin.display(),
                cmd.file.display()
            )
        })?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!(
                "cpg-clang-extract exited with {} for {}: {}",
                output.status,
                cmd.file.display(),
                stderr.trim()
            );
        }

        let file = File::open(&tmp_path)?;
        let shard = read_tushard_stream(BufReader::with_capacity(256 * 1024, file))?;
        Ok(shard)
    }
}
