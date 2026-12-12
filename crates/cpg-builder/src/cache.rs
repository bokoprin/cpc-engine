use crate::merge::{merge_and_write_slab, MergeStats};
use crate::shard::{
    CallArgMeta, CallSiteMeta, FieldLayoutMeta, GlobalAccessMeta, GuardMeta, InitBinding,
    LockEventMeta, PathCondMeta, PtrConstraint, RaiiDtorMeta, SwitchCaseMeta, SymbolUsrMeta, TuShard, TypeLayoutMeta,
};
use anyhow::{ensure, Context, Result};
use blake3::Hasher;
use cpg_core::{Span, SymbolId};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::Deserialize;
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

pub const SHARD_MAGIC_V4: [u8; 8] = *b"TUSHARD4";
pub const SHARD_MAGIC_V5: [u8; 8] = *b"TUSHARD5";
pub const SHARD_MAGIC: [u8; 8] = *b"TUSHARD6";

const MAX_TU_NAME_BYTES: usize = 1024 * 1024;
const MAX_SHARD_LAYERS: usize = 1024;
const MAX_SHARD_VEC_BYTES: usize = 512 * 1024 * 1024;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone)]
pub struct CompileCommand {
    pub directory: PathBuf,
    pub file: PathBuf,
    pub arguments: Vec<String>,
}

pub trait TuExtractor: Sync {
    fn extract(&self, cmd: &CompileCommand, tu_index: usize) -> Result<TuShard>;
}

#[derive(Deserialize)]
struct RawCompileCommand {
    #[serde(default)]
    directory: String,
    #[serde(default)]
    file: String,
    #[serde(default)]
    arguments: Vec<String>,
    #[serde(default)]
    command: Option<String>,
}

/// Standards-compliant parser for `compile_commands.json` (supports UTF-8, `\uXXXX`, `arguments`, and `command`).
pub fn parse_compile_commands(json_str: &str) -> Result<Vec<CompileCommand>> {
    let raw: Vec<RawCompileCommand> =
        serde_json::from_str(json_str).context("failed to parse compile_commands.json")?;
    let mut out = Vec::with_capacity(raw.len());
    for entry in raw {
        let arguments = if !entry.arguments.is_empty() {
            entry.arguments
        } else if let Some(cmd) = entry.command {
            split_shell_command(&cmd)
        } else {
            Vec::new()
        };
        out.push(CompileCommand {
            directory: PathBuf::from(entry.directory),
            file: PathBuf::from(entry.file),
            arguments,
        });
    }
    Ok(out)
}

#[derive(Debug, Default)]
pub struct TuCache {
    index: FxHashMap<PathBuf, [u8; 32]>,
}

impl TuCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn hash_tu(cmd: &CompileCommand) -> Result<[u8; 32]> {
        let mut hasher = Hasher::new();
        hasher.update(&SHARD_MAGIC);
        // Invalidate older USRs, call edges and element-write and statement-expression metadata even with the same shard layout.
        hasher.update(b"clang-metadata-v4\0");
        hasher.update(cmd.directory.to_string_lossy().as_bytes());
        hasher.update(&[0]);
        hasher.update(cmd.file.to_string_lossy().as_bytes());
        hasher.update(&[0]);
        let mut inc_dirs: Vec<PathBuf> = Vec::new();
        if let Some(parent) = cmd.file.parent() {
            if !parent.as_os_str().is_empty() {
                inc_dirs.push(parent.to_path_buf());
            }
        }
        inc_dirs.push(cmd.directory.clone());
        let mut expect_inc = false;
        for arg in &cmd.arguments {
            hasher.update(arg.as_bytes());
            hasher.update(&[0]);
            if expect_inc {
                inc_dirs.push(resolve_rel(&cmd.directory, Path::new(arg)));
                expect_inc = false;
            } else if matches!(arg.as_str(), "-I" | "-isystem" | "-iquote" | "-idirafter") {
                expect_inc = true;
            } else if let Some(dir) = arg
                .strip_prefix("-I")
                .or_else(|| arg.strip_prefix("-isystem"))
                .or_else(|| arg.strip_prefix("-iquote"))
                .or_else(|| arg.strip_prefix("-idirafter"))
            {
                if !dir.is_empty() {
                    inc_dirs.push(resolve_rel(&cmd.directory, Path::new(dir)));
                }
            }
        }
        if cmd.file.exists() {
            hasher.update(&[1]);
            hash_file_with_includes(&cmd.file, &inc_dirs, &mut hasher)?;
        } else {
            hasher.update(&[0]);
        }
        Ok(*hasher.finalize().as_bytes())
    }

    pub fn is_up_to_date(&self, path: &Path, digest: &[u8; 32]) -> bool {
        self.index.get(path) == Some(digest)
    }

    pub fn update(&mut self, path: PathBuf, digest: [u8; 32]) {
        self.index.insert(path, digest);
    }
}

/// Reads a v4 `.tushard` binary stream (produced by either `TuDiskCache::save` or C++ `cpg-clang-extract`).
pub fn read_tushard_stream<R: Read>(mut r: R) -> Result<TuShard> {
    let mut magic = [0u8; 8];
    r.read_exact(&mut magic)?;
    let is_v6 = magic == SHARD_MAGIC;
    ensure!(is_v6, "invalid or outdated .tushard magic (expected TUSHARD6)");

    let tu_name_len = read_u32(&mut r)? as usize;
    ensure!(
        tu_name_len <= MAX_TU_NAME_BYTES,
        "tu_name length {} exceeds limit {}",
        tu_name_len,
        MAX_TU_NAME_BYTES
    );
    let mut name_buf = vec![0u8; tu_name_len];
    r.read_exact(&mut name_buf)?;
    let tu_name = String::from_utf8(name_buf)?;

    let str_offsets: Vec<u32> = read_pod_vec(&mut r)?;
    let str_bytes: Vec<u8> = read_pod_vec(&mut r)?;
    let node_kind: Vec<u8> = read_pod_vec(&mut r)?;
    let node_flags: Vec<u8> = read_pod_vec(&mut r)?;
    let node_sym: Vec<SymbolId> = read_pod_vec(&mut r)?;
    let node_type: Vec<SymbolId> = read_pod_vec(&mut r)?;
    let node_span: Vec<Span> = read_pod_vec(&mut r)?;

    let num_layers = read_u32(&mut r)? as usize;
    ensure!(
        num_layers <= MAX_SHARD_LAYERS,
        "num_layers {} exceeds limit {}",
        num_layers,
        MAX_SHARD_LAYERS
    );
    let mut edges = Vec::with_capacity(num_layers);
    for _ in 0..num_layers {
        let layer_id = read_u32(&mut r)?;
        let pairs: Vec<[u32; 2]> = read_pod_vec(&mut r)?;
        let converted: Vec<(u32, u32)> = pairs.into_iter().map(|p| (p[0], p[1])).collect();
        edges.push((layer_id, converted));
    }

    let init_bindings: Vec<InitBinding> = read_pod_vec(&mut r)?;
    let call_sites: Vec<CallSiteMeta> = read_pod_vec(&mut r)?;
    let switch_cases: Vec<SwitchCaseMeta> = read_pod_vec(&mut r)?;
    let global_accesses: Vec<GlobalAccessMeta> = read_pod_vec(&mut r)?;
    let ptr_constraints: Vec<PtrConstraint> = read_pod_vec(&mut r)?;
    let guard_metas: Vec<GuardMeta> = read_pod_vec(&mut r)?;
    let lock_events: Vec<LockEventMeta> = read_pod_vec(&mut r)?;
    let type_layouts: Vec<TypeLayoutMeta> = read_pod_vec(&mut r)?;
    let field_layouts: Vec<FieldLayoutMeta> = read_pod_vec(&mut r)?;
    let raii_dtors: Vec<RaiiDtorMeta> = read_pod_vec(&mut r)?;
    let call_args: Vec<CallArgMeta> = read_pod_vec(&mut r)?;
    let path_conds: Vec<PathCondMeta> = read_pod_vec(&mut r)?;
    let symbol_usrs: Vec<SymbolUsrMeta> = read_pod_vec(&mut r)?;
    let ssa_blocks = read_pod_vec(&mut r)?;
    let ssa_edges = read_pod_vec(&mut r)?;
    let ssa_insts = read_pod_vec(&mut r)?;
    let ft_len = read_u32(&mut r)? as usize;
    ensure!(ft_len <= 1_000_000, "file_table length {} exceeds limit", ft_len);
    let mut file_table = Vec::with_capacity(ft_len);
    for _ in 0..ft_len {
        let slen = read_u32(&mut r)? as usize;
        ensure!(slen <= MAX_TU_NAME_BYTES, "file_table entry length {} exceeds limit", slen);
        let mut sbuf = vec![0u8; slen];
        r.read_exact(&mut sbuf)?;
        file_table.push(String::from_utf8(sbuf)?);
    }

    Ok(TuShard {
        tu_name,
        str_offsets,
        str_bytes,
        node_kind,
        node_flags,
        node_sym,
        node_type,
        node_span,
        edges,
        init_bindings,
        call_sites,
        switch_cases,
        global_accesses,
        ptr_constraints,
        guard_metas,
        lock_events,
        type_layouts,
        field_layouts,
        raii_dtors,
        call_args,
        path_conds,
        symbol_usrs,
        ssa_blocks,
        ssa_edges,
        ssa_insts,
        file_table,
    })
}

pub fn write_tushard_stream<W: Write>(mut w: W, shard: &TuShard) -> Result<()> {
    w.write_all(&SHARD_MAGIC)?;
    write_u32(&mut w, u32::try_from(shard.tu_name.len()).context("tu_name exceeds u32::MAX")?)?;
    w.write_all(shard.tu_name.as_bytes())?;

    write_pod_slice(&mut w, &shard.str_offsets)?;
    write_pod_slice(&mut w, &shard.str_bytes)?;
    write_pod_slice(&mut w, &shard.node_kind)?;
    write_pod_slice(&mut w, &shard.node_flags)?;
    write_pod_slice(&mut w, &shard.node_sym)?;
    write_pod_slice(&mut w, &shard.node_type)?;
    write_pod_slice(&mut w, &shard.node_span)?;

    write_u32(&mut w, u32::try_from(shard.edges.len()).context("edges layers exceed u32::MAX")?)?;
    for (layer_id, pairs) in &shard.edges {
        write_u32(&mut w, *layer_id)?;
        let raw: Vec<[u32; 2]> = pairs.iter().map(|&(a, b)| [a, b]).collect();
        write_pod_slice(&mut w, &raw)?;
    }

    write_pod_slice(&mut w, &shard.init_bindings)?;
    write_pod_slice(&mut w, &shard.call_sites)?;
    write_pod_slice(&mut w, &shard.switch_cases)?;
    write_pod_slice(&mut w, &shard.global_accesses)?;
    write_pod_slice(&mut w, &shard.ptr_constraints)?;
    write_pod_slice(&mut w, &shard.guard_metas)?;
    write_pod_slice(&mut w, &shard.lock_events)?;
    write_pod_slice(&mut w, &shard.type_layouts)?;
    write_pod_slice(&mut w, &shard.field_layouts)?;
    write_pod_slice(&mut w, &shard.raii_dtors)?;
    write_pod_slice(&mut w, &shard.call_args)?;
    write_pod_slice(&mut w, &shard.path_conds)?;
    write_pod_slice(&mut w, &shard.symbol_usrs)?;
    write_pod_slice(&mut w, &shard.ssa_blocks)?;
    write_pod_slice(&mut w, &shard.ssa_edges)?;
    write_pod_slice(&mut w, &shard.ssa_insts)?;
    write_u32(&mut w, u32::try_from(shard.file_table.len()).context("file_table exceeds u32::MAX")?)?;
    for fpath in &shard.file_table {
        write_u32(&mut w, u32::try_from(fpath.len()).context("file_table entry exceeds u32::MAX")?)?;
        w.write_all(fpath.as_bytes())?;
    }
    w.flush()?;
    Ok(())
}

pub struct TuDiskCache {
    cache_dir: PathBuf,
}

impl TuDiskCache {
    pub fn open(cache_dir: impl Into<PathBuf>) -> Result<Self> {
        let cache_dir = cache_dir.into();
        fs::create_dir_all(&cache_dir)?;
        Ok(Self { cache_dir })
    }

    fn shard_path(&self, digest: &[u8; 32]) -> PathBuf {
        let mut hex = String::with_capacity(72);
        for b in digest {
            use std::fmt::Write;
            let _ = write!(&mut hex, "{:02x}", b);
        }
        hex.push_str(".tushard");
        self.cache_dir.join(hex)
    }

    pub fn load(&self, digest: &[u8; 32]) -> Result<Option<TuShard>> {
        let path = self.shard_path(digest);
        if !path.exists() {
            return Ok(None);
        }
        let r = BufReader::with_capacity(256 * 1024, File::open(&path)?);
        match read_tushard_stream(r) {
            Ok(s) => Ok(Some(s)),
            Err(_) => Ok(None), // invalidate corrupt/old-version cache entry cleanly
        }
    }

    pub fn save(&self, digest: &[u8; 32], shard: &TuShard) -> Result<()> {
        let path = self.shard_path(digest);
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("shard");
        let tmp = self
            .cache_dir
            .join(format!("{}.{}.{}.tmp", file_name, std::process::id(), seq));
        let write_res = (|| -> Result<()> {
            let w = BufWriter::with_capacity(256 * 1024, File::create(&tmp)?);
            write_tushard_stream(w, shard)?;
            Ok(())
        })();
        if let Err(e) = write_res {
            let _ = fs::remove_file(&tmp);
            return Err(e);
        }
        if let Err(e) = fs::rename(&tmp, &path) {
            let _ = fs::remove_file(&tmp);
            return Err(e.into());
        }
        Ok(())
    }
}

#[derive(Debug, Clone)]
pub struct IncrementalRunStats {
    pub total_tus: usize,
    pub cache_hits: usize,
    pub cache_misses: usize,
    pub extract_or_load_time: Duration,
    pub merge_stats: MergeStats,
}

pub struct IncrementalRunner {
    cache: TuDiskCache,
}

impl IncrementalRunner {
    pub fn new(cache_dir: impl Into<PathBuf>) -> Result<Self> {
        Ok(Self {
            cache: TuDiskCache::open(cache_dir)?,
        })
    }

    /// Extracts or loads all TU shards in parallel (with BLAKE3 disk caching) and returns them
    /// ready for whole-program cross-TU analysis passes.
    pub fn extract_shards<E: TuExtractor>(
        &self,
        commands: &[CompileCommand],
        extractor: &E,
    ) -> Result<(Vec<TuShard>, usize, usize, Duration)> {
        let t_phase = Instant::now();
        let hits = AtomicUsize::new(0);
        let misses = AtomicUsize::new(0);

        let shards: Vec<TuShard> = commands
            .par_iter()
            .enumerate()
            .map(|(idx, cmd)| -> Result<TuShard> {
                let digest = TuCache::hash_tu(cmd)
                    .with_context(|| format!("failed to hash TU {}", cmd.file.display()))?;
                if let Some(cached) = self.cache.load(&digest)? {
                    hits.fetch_add(1, Ordering::Relaxed);
                    return Ok(cached);
                }
                misses.fetch_add(1, Ordering::Relaxed);
                let shard = extractor.extract(cmd, idx)?;
                self.cache.save(&digest, &shard)?;
                Ok(shard)
            })
            .collect::<Result<Vec<_>>>()?;

        Ok((
            shards,
            hits.into_inner(),
            misses.into_inner(),
            t_phase.elapsed(),
        ))
    }

    pub fn run<E: TuExtractor>(
        &self,
        commands: &[CompileCommand],
        extractor: &E,
        slab_out: impl AsRef<Path>,
    ) -> Result<IncrementalRunStats> {
        let (shards, cache_hits, cache_misses, extract_or_load_time) =
            self.extract_shards(commands, extractor)?;
        let merge_stats = merge_and_write_slab(&shards, slab_out)?;

        Ok(IncrementalRunStats {
            total_tus: commands.len(),
            cache_hits,
            cache_misses,
            extract_or_load_time,
            merge_stats,
        })
    }
}

fn read_u32<R: Read>(r: &mut R) -> Result<u32> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

fn write_u32<W: Write>(w: &mut W, v: u32) -> Result<()> {
    w.write_all(&v.to_le_bytes())?;
    Ok(())
}

fn write_pod_slice<W: Write, T: bytemuck::Pod>(w: &mut W, slice: &[T]) -> Result<()> {
    let len = u32::try_from(slice.len()).context("POD slice length exceeds u32::MAX")?;
    write_u32(w, len)?;
    w.write_all(bytemuck::cast_slice(slice))?;
    Ok(())
}

fn read_pod_vec<R: Read, T: bytemuck::Pod>(r: &mut R) -> Result<Vec<T>> {
    let len = read_u32(r)? as usize;
    let byte_len = len
        .checked_mul(std::mem::size_of::<T>())
        .context("POD vec byte length overflow")?;
    ensure!(
        byte_len <= MAX_SHARD_VEC_BYTES,
        "POD vec byte size {} exceeds limit {}",
        byte_len,
        MAX_SHARD_VEC_BYTES
    );
    let mut vec = vec![T::zeroed(); len];
    r.read_exact(bytemuck::cast_slice_mut(&mut vec))?;
    Ok(vec)
}

fn split_shell_command(cmd: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut chars = cmd.chars().peekable();

    while let Some(c) = chars.next() {
        if in_single {
            if c == '\'' {
                in_single = false;
            } else {
                cur.push(c);
            }
        } else if in_double {
            if c == '"' {
                in_double = false;
            } else if c == '\\' {
                if let Some(&next) = chars.peek() {
                    if matches!(next, '"' | '\\' | '$' | '`') {
                        cur.push(chars.next().unwrap());
                    } else {
                        cur.push(c);
                    }
                } else {
                    cur.push(c);
                }
            } else {
                cur.push(c);
            }
        } else {
            match c {
                '\'' => in_single = true,
                '"' => in_double = true,
                '\\' => {
                    if let Some(&next) = chars.peek() {
                        if next.is_whitespace() || matches!(next, '"' | '\'') {
                            cur.push(chars.next().unwrap());
                        } else {
                            cur.push(c);
                        }
                    }
                }
                c if c.is_whitespace() => {
                    if !cur.is_empty() {
                        out.push(std::mem::take(&mut cur));
                    }
                }
                _ => cur.push(c),
            }
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn resolve_rel(base: &Path, p: &Path) -> PathBuf {
    if p.is_absolute() || base.as_os_str().is_empty() {
        p.to_path_buf()
    } else {
        base.join(p)
    }
}

// Use a work list so that a change below include depth 16 also invalidates
// the TU. Canonical paths break cycles, even through symlinks.
fn hash_file_with_includes(file: &Path, inc_dirs: &[PathBuf], hasher: &mut Hasher) -> Result<()> {
    let mut pending = vec![file.to_path_buf()];
    let mut visited = FxHashSet::default();
    while let Some(path) = pending.pop() {
        let canon = fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
        if !visited.insert(canon.clone()) {
            continue;
        }
        hasher.update(canon.to_string_lossy().as_bytes());
        hasher.update(&[0]);
        let content = match fs::read(&path) {
            Ok(data) => data,
            Err(err) if path == file => return Err(err.into()),
            Err(_) => {
                hasher.update(b"<include-read-error>\\0");
                continue;
            }
        };
        hasher.update(&content);
        hasher.update(&[0]);
        collect_headers(&content, path.parent(), inc_dirs, &mut pending);
    }
    Ok(())
}

fn collect_headers(
    content: &[u8],
    parent: Option<&Path>,
    inc_dirs: &[PathBuf],
    pending: &mut Vec<PathBuf>,
) {
    let text = String::from_utf8_lossy(content);
    for line in text.lines() {
        let trimmed = line.trim_start();
        let Some(after_hash) = trimmed.strip_prefix('#') else {
            continue;
        };
        let rest = after_hash.trim_start();
        let Some(after_inc) = rest.strip_prefix("include") else {
            continue;
        };
        let inc_arg = after_inc.trim_start();
        let (hdr_name, is_quoted) = if let Some(s) = inc_arg.strip_prefix('"') {
            if let Some(end) = s.find('"') {
                (&s[..end], true)
            } else {
                continue;
            }
        } else if let Some(s) = inc_arg.strip_prefix('<') {
            if let Some(end) = s.find('>') {
                (&s[..end], false)
            } else {
                continue;
            }
        } else {
            continue;
        };

        let local = parent.filter(|_| is_quoted);
        if let Some(path) = local.into_iter().chain(inc_dirs.iter().map(PathBuf::as_path))
            .map(|dir| dir.join(hdr_name))
            .find(|path| path.is_file())
        {
            pending.push(path);
        }
    }
}

#[cfg(test)]
mod dependency_tests {
    use super::*;

    #[test]
    fn nested_header_change_beyond_sixteen_levels_and_include_cycle() {
        let dir = std::env::temp_dir().join(format!("cpc-header-depth-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: dir.join("0.h"),
            arguments: vec!["clang".into()],
        };
        for i in 0..24 {
            fs::write(dir.join(format!("{i}.h")), format!("#include \"{}.h\"\n", i+1)).unwrap();
        }
        let leaf = dir.join("24.h");
        fs::write(&leaf, "#include \"0.h\"\n#define LIMIT 1").unwrap();
        let first = TuCache::hash_tu(&cmd).unwrap();
        fs::write(&leaf, "#include \"0.h\"\n#define LIMIT 2").unwrap();
        let second = TuCache::hash_tu(&cmd).unwrap();
        assert_ne!(first, second);
        assert_eq!(TuCache::hash_tu(&cmd).unwrap(), second);
        for i in 0..=24 {
            fs::remove_file(dir.join(format!("{i}.h"))).unwrap();
        }
        fs::remove_dir(&dir).unwrap();
    }
}
