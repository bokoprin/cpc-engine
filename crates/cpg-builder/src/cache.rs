use crate::merge::{merge_and_write_slab, MergeStats};
use crate::shard::{
    CallArgMeta, CallSiteMeta, FieldLayoutMeta, GlobalAccessMeta, GuardMeta, InitBinding,
    LockEventMeta, PathCondMeta, PtrConstraint, RaiiDtorMeta, SwitchCaseMeta, SymbolUsrMeta,
    TuShard, TypeLayoutMeta,
};
use anyhow::{bail, ensure, Context, Result};
use blake3::Hasher;
use cpg_core::{Span, SymbolId};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

pub const SHARD_MAGIC: [u8; 8] = *b"TUSHARD4";

#[derive(Debug, Clone)]
pub struct CompileCommand {
    pub directory: PathBuf,
    pub file: PathBuf,
    pub arguments: Vec<String>,
}

pub trait TuExtractor: Sync {
    fn extract(&self, cmd: &CompileCommand, tu_index: usize) -> Result<TuShard>;
}

/// Fast zero-dependency parser for `compile_commands.json` (supports both `arguments` and `command`).
pub fn parse_compile_commands(json_str: &str) -> Result<Vec<CompileCommand>> {
    let bytes = json_str.as_bytes();
    let mut i = 0usize;
    let mut out = Vec::new();

    fn skip_ws(b: &[u8], i: &mut usize) {
        while *i < b.len() && b[*i].is_ascii_whitespace() {
            *i += 1;
        }
    }

    fn parse_str(b: &[u8], i: &mut usize) -> Result<String> {
        skip_ws(b, i);
        ensure!(*i < b.len() && b[*i] == b'"', "expected '\"' in JSON");
        *i += 1;
        let mut s = String::new();
        while *i < b.len() {
            let c = b[*i];
            *i += 1;
            if c == b'"' {
                return Ok(s);
            }
            if c == b'\\' && *i < b.len() {
                let esc = b[*i];
                *i += 1;
                match esc {
                    b'"' => s.push('"'),
                    b'\\' => s.push('\\'),
                    b'/' => s.push('/'),
                    b'n' => s.push('\n'),
                    b'r' => s.push('\r'),
                    b't' => s.push('\t'),
                    other => s.push(other as char),
                }
            } else {
                s.push(c as char);
            }
        }
        bail!("unterminated JSON string")
    }

    skip_ws(bytes, &mut i);
    ensure!(i < bytes.len() && bytes[i] == b'[', "expected '['");
    i += 1;

    loop {
        skip_ws(bytes, &mut i);
        if i >= bytes.len() || bytes[i] == b']' {
            break;
        }
        ensure!(bytes[i] == b'{', "expected '{{'");
        i += 1;

        let mut dir = PathBuf::new();
        let mut file = PathBuf::new();
        let mut args: Vec<String> = Vec::new();

        loop {
            skip_ws(bytes, &mut i);
            if i < bytes.len() && bytes[i] == b'}' {
                i += 1;
                break;
            }
            let key = parse_str(bytes, &mut i)?;
            skip_ws(bytes, &mut i);
            ensure!(i < bytes.len() && bytes[i] == b':', "expected ':'");
            i += 1;
            skip_ws(bytes, &mut i);

            match key.as_str() {
                "directory" => dir = PathBuf::from(parse_str(bytes, &mut i)?),
                "file" => file = PathBuf::from(parse_str(bytes, &mut i)?),
                "command" => {
                    let cmd = parse_str(bytes, &mut i)?;
                    if args.is_empty() {
                        args = split_shell_command(&cmd);
                    }
                }
                "arguments" => {
                    ensure!(i < bytes.len() && bytes[i] == b'[', "expected '['");
                    i += 1;
                    args.clear();
                    loop {
                        skip_ws(bytes, &mut i);
                        if i < bytes.len() && bytes[i] == b']' {
                            i += 1;
                            break;
                        }
                        args.push(parse_str(bytes, &mut i)?);
                        skip_ws(bytes, &mut i);
                        if i < bytes.len() && bytes[i] == b',' {
                            i += 1;
                        }
                    }
                }
                _ => {
                    if i < bytes.len() && bytes[i] == b'"' {
                        let _ = parse_str(bytes, &mut i)?;
                    } else {
                        while i < bytes.len() && bytes[i] != b',' && bytes[i] != b'}' {
                            i += 1;
                        }
                    }
                }
            }

            skip_ws(bytes, &mut i);
            if i < bytes.len() && bytes[i] == b',' {
                i += 1;
            }
        }

        out.push(CompileCommand {
            directory: dir,
            file,
            arguments: args,
        });

        skip_ws(bytes, &mut i);
        if i < bytes.len() && bytes[i] == b',' {
            i += 1;
        }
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
            } else if arg == "-I" || arg == "-isystem" {
                expect_inc = true;
            } else if let Some(dir) = arg.strip_prefix("-I") {
                if !dir.is_empty() {
                    inc_dirs.push(resolve_rel(&cmd.directory, Path::new(dir)));
                }
            }
        }
        if cmd.file.exists() {
            let mut visited = FxHashSet::default();
            hash_file_with_includes(&cmd.file, &inc_dirs, 0, &mut visited, &mut hasher)?;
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

/// Reads a v2 `.tushard` binary stream (produced by either `TuDiskCache::save` or C++ `cpg-clang-extract`).
pub fn read_tushard_stream<R: Read>(mut r: R) -> Result<TuShard> {
    let mut magic = [0u8; 8];
    r.read_exact(&mut magic)?;
    ensure!(magic == SHARD_MAGIC, "invalid .tushard v2 magic");

    let tu_name_len = read_u32(&mut r)? as usize;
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
    })
}

pub fn write_tushard_stream<W: Write>(mut w: W, shard: &TuShard) -> Result<()> {
    w.write_all(&SHARD_MAGIC)?;
    write_u32(&mut w, shard.tu_name.len() as u32)?;
    w.write_all(shard.tu_name.as_bytes())?;

    write_pod_slice(&mut w, &shard.str_offsets)?;
    write_pod_slice(&mut w, &shard.str_bytes)?;
    write_pod_slice(&mut w, &shard.node_kind)?;
    write_pod_slice(&mut w, &shard.node_flags)?;
    write_pod_slice(&mut w, &shard.node_sym)?;
    write_pod_slice(&mut w, &shard.node_type)?;
    write_pod_slice(&mut w, &shard.node_span)?;

    write_u32(&mut w, shard.edges.len() as u32)?;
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
        let tmp = path.with_extension("tushard.tmp");
        {
            let w = BufWriter::with_capacity(256 * 1024, File::create(&tmp)?);
            write_tushard_stream(w, shard)?;
        }
        fs::rename(&tmp, &path)?;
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
    write_u32(w, slice.len() as u32)?;
    w.write_all(bytemuck::cast_slice(slice))?;
    Ok(())
}

fn read_pod_vec<R: Read, T: bytemuck::Pod>(r: &mut R) -> Result<Vec<T>> {
    let len = read_u32(r)? as usize;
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

fn hash_file_with_includes(
    file: &Path,
    inc_dirs: &[PathBuf],
    depth: usize,
    visited: &mut FxHashSet<PathBuf>,
    hasher: &mut Hasher,
) -> Result<()> {
    const MAX_INCLUDE_DEPTH: usize = 16;
    let canon = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    if !visited.insert(canon.clone()) {
        return Ok(());
    }
    let content = fs::read(file)?;
    hasher.update(canon.to_string_lossy().as_bytes());
    hasher.update(&[0]);
    hasher.update(&content);
    hasher.update(&[0]);

    if depth >= MAX_INCLUDE_DEPTH {
        return Ok(());
    }
    let parent_dir = file.parent().map(|p| p.to_path_buf());
    let text = String::from_utf8_lossy(&content);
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

        if is_quoted {
            if let Some(ref pdir) = parent_dir {
                let candidate = pdir.join(hdr_name);
                if candidate.is_file() {
                    let _ = hash_file_with_includes(&candidate, inc_dirs, depth + 1, visited, hasher);
                    continue;
                }
            }
        }
        for dir in inc_dirs {
            let candidate = dir.join(hdr_name);
            if candidate.is_file() {
                let _ = hash_file_with_includes(&candidate, inc_dirs, depth + 1, visited, hasher);
                break;
            }
        }
    }
    Ok(())
}
