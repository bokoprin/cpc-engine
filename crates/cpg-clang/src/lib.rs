pub mod dialect;
pub use dialect::{intercept_build, CompilerDialect};

use anyhow::{bail, Context, Result};
use cpg_builder::{
    read_tushard_stream, CompileCommand, TuCache, TuDiskCache, TuExtractor, TuShard,
};
use rayon::prelude::*;
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Write};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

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
        if let Ok(env_p) = std::env::var("CPG_CLANG_EXTRACT") {
            let p = PathBuf::from(env_p);
            if p.exists() {
                return fs::canonicalize(&p).unwrap_or(p);
            }
        }
        let candidates = [
            PathBuf::from("tools/cpg-clang-extract/cpg-clang-extract"),
            PathBuf::from("./cpg-clang-extract"),
        ];
        for c in candidates {
            if c.exists() {
                return fs::canonicalize(&c).unwrap_or(c);
            }
        }
        if let Ok(exe) = std::env::current_exe() {
            if let Some(dir) = exe.parent() {
                let sibling = dir.join("cpg-clang-extract");
                if sibling.exists() {
                    return sibling;
                }
            }
        }
        PathBuf::from("cpg-clang-extract")
    }

    fn filter_clang_args(cmd: &CompileCommand) -> Vec<String> {
        let mut out = Vec::new();
        let mut skip_next = false;
        let file_str = cmd.file.to_string_lossy();
        for (idx, arg) in cmd.arguments.iter().enumerate() {
            if idx == 0
                && (arg.ends_with("clang")
                    || arg.ends_with("clang++")
                    || arg.ends_with("gcc")
                    || arg.ends_with("g++")
                    || arg == "cc"
                    || arg == "c++")
            {
                continue;
            }
            if skip_next {
                skip_next = false;
                continue;
            }
            if arg == "-o" || arg == "-MF" || arg == "-MT" || arg == "-MQ" {
                skip_next = true;
                continue;
            }
            if arg == "-c"
                || arg == "-MD"
                || arg == "-MMD"
                || arg == "-MP"
                || arg.as_str() == file_str.as_ref()
                || (!arg.starts_with('-')
                    && (arg.ends_with(".c")
                        || arg.ends_with(".cc")
                        || arg.ends_with(".cpp")
                        || arg.ends_with(".cxx")))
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
        let disk_cache = TuDiskCache::open(cache_dir)?;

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
                    let batch_file = std::env::temp_dir()
                        .join(format!("cpg_batch_{}_{}.tsv", pid, w_idx));
                    let mut job_outputs: Vec<(usize, [u8; 32], PathBuf)> =
                        Vec::with_capacity(chunk.len());
                    {
                        let mut bw = BufWriter::new(File::create(&batch_file)?);
                        for &(tu_idx, digest) in chunk {
                            let cmd = &commands[tu_idx];
                            let out_tmp = std::env::temp_dir().join(format!(
                                "cpg_bsh_{}_{}_{}.tushard",
                                pid, w_idx, tu_idx
                            ));
                            write!(
                                bw,
                                "{}\t{}\t{}",
                                tu_idx,
                                cmd.file.display(),
                                out_tmp.display()
                            )?;
                            for a in Self::filter_clang_args(cmd) {
                                write!(bw, "\t{}", a)?;
                            }
                            writeln!(bw)?;
                            job_outputs.push((tu_idx, digest, out_tmp));
                        }
                        bw.flush()?;
                    }

                    let status = Command::new(&self.extractor_bin)
                        .arg("--batch")
                        .arg(&batch_file)
                        .status()
                        .with_context(|| {
                            format!(
                                "failed to execute batch worker {}",
                                self.extractor_bin.display()
                            )
                        })?;
                    let _ = fs::remove_file(&batch_file);
                    if !status.success() {
                        for (_, _, p) in &job_outputs {
                            let _ = fs::remove_file(p);
                        }
                        bail!("cpg-clang-extract --batch exited with {}", status);
                    }

                    let mut out_shards = Vec::with_capacity(job_outputs.len());
                    for (tu_idx, digest, out_tmp) in job_outputs {
                        let f = File::open(&out_tmp)?;
                        let shard = read_tushard_stream(BufReader::with_capacity(256 * 1024, f))?;
                        let _ = fs::remove_file(&out_tmp);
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

        let shards: Vec<TuShard> = results.into_iter().map(|o| o.unwrap()).collect();
        Ok((shards, hits, miss_count, t0.elapsed()))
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

        let status = proc.status().with_context(|| {
            format!(
                "failed to execute native Clang extractor `{}` on {}",
                self.extractor_bin.display(),
                cmd.file.display()
            )
        })?;

        if !status.success() {
            let _ = fs::remove_file(&tmp_path);
            bail!(
                "cpg-clang-extract exited with {} for {}",
                status,
                cmd.file.display()
            );
        }

        let file = File::open(&tmp_path)?;
        let shard = read_tushard_stream(BufReader::with_capacity(256 * 1024, file))?;
        let _ = fs::remove_file(&tmp_path);
        Ok(shard)
    }
}
