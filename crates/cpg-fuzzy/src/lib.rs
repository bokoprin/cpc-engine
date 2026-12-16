//! Compiler-Free High-Precision C/C++ Extractor (`cpg-fuzzy`).
//! Embeds Tree-sitter C/C++ + Project-Wide Header/Enum/Macro Preprocessor (`ProjectKnowledge`)
//! directly in-process in Rust — zero external compiler, zero subprocess spawns, 100% parallel.

pub mod builtins;
pub mod overload;
pub mod preproc;
pub mod type_resolver;
pub use preproc::{preprocess_source_for_tu, preprocess_source_for_tu_with_includes, PreprocessedTu, ProjectKnowledge};
pub use type_resolver::{CType, TargetAbi};
use type_resolver::{
    canonical_callee_name, classify_raii_kind, clean_type_name, estimate_type_size,
    is_unsigned_type, resolve_expr_type,
};

use anyhow::{Context, Result};
use cpg_builder::{
    CallArgMeta, CallSiteMeta, CompileCommand, FieldLayoutMeta, GlobalAccessMeta, GuardMeta,
    InitBinding, LockEventMeta, PathCondMeta, PtrConstraint, RaiiDtorMeta, SwitchCaseMeta,
    SymbolUsrMeta, TuCache, TuDiskCache, TuExtractor, TuShard, TuShardBuilder, TypeLayoutMeta,
    NO_INT_VAL,
};
use cpg_core::{EdgeLayer, NodeFlags, NodeId, NodeKind, Span, SymbolId};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tree_sitter::{Node, Parser};

pub struct FuzzyExtractor {
    pub knowledge: Arc<ProjectKnowledge>,
}

impl FuzzyExtractor {
    pub fn new(root: &Path, commands: &[CompileCommand]) -> Self {
        let files: Vec<_> = commands.iter().map(|c| c.file.clone()).collect();
        let mut pk = ProjectKnowledge::scan_project(root, &files);
        builtins::seed_builtins(&mut pk);
        // Apply CLI/compile_commands -D defines into ProjectKnowledge
        for cmd in commands {
            let mut it = cmd.arguments.iter();
            while let Some(arg) = it.next() {
                let def_str = if arg == "-D" {
                    it.next().map(|x| x.as_str())
                } else {
                    arg.strip_prefix("-D")
                };
                if let Some(d) = def_str {
                    if !d.is_empty() {
                        let (k, v) = d.split_once('=').unwrap_or((d, "1"));
                        pk.macros.insert(k.to_string(), v.to_string());
                        if let Some(iv) = pk.eval_const(v) {
                            pk.int_consts.insert(k.to_string(), iv);
                        }
                    }
                }
            }
        }
        // Quick pass to collect function definition names across all TUs for accurate fn-ptr detection
        let fn_sets: Vec<FxHashSet<String>> = files
            .par_iter()
            .filter_map(|f| fs::read_to_string(f).ok())
            .map(|src| quick_scan_fn_names(&src))
            .collect();
        for set in fn_sets {
            pk.known_funcs.extend(set);
        }
        Self {
            knowledge: Arc::new(pk),
        }
    }

    /// Parallel in-process extraction with BLAKE3 disk cache (zero subprocess spawns!).
    pub fn extract_all_parallel(
        &self,
        commands: &[CompileCommand],
        cache_dir: &Path,
    ) -> Result<(Vec<TuShard>, usize, usize, Duration)> {
        let t0 = Instant::now();
        let cache = TuDiskCache::open(cache_dir)?;

        let out: Vec<(TuShard, bool)> = commands
            .par_iter()
            .enumerate()
            .map(|(idx, cmd)| -> Result<(TuShard, bool)> {
                let mut fcmd = cmd.clone();
                fcmd.arguments.push("__cpg_fuzzy_v26__".to_string());
                let digest = TuCache::hash_tu(&fcmd)?;
                if let Some(cached) = cache.load(&digest)? {
                    return Ok((cached, true));
                }
                let shard = self.extract(cmd, idx)?;
                cache.save(&digest, &shard)?;
                Ok((shard, false))
            })
            .collect::<Result<Vec<_>>>()?;

        let mut hits = 0usize;
        let mut misses = 0usize;
        let mut shards = Vec::with_capacity(out.len());
        for (sh, hit) in out {
            if hit {
                hits += 1;
            } else {
                misses += 1;
            }
            shards.push(sh);
        }
        Ok((shards, hits, misses, t0.elapsed()))
    }
}

impl TuExtractor for FuzzyExtractor {
    fn extract(&self, cmd: &CompileCommand, tu_index: usize) -> Result<TuShard> {
        let raw_bytes = fs::read(&cmd.file)
            .with_context(|| format!("failed to read {}", cmd.file.display()))?;
        let raw_text = String::from_utf8_lossy(&raw_bytes);
        let ext_is_cpp = cmd
            .file
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| matches!(e, "cc" | "cpp" | "cxx" | "C" | "hpp" | "hh" | "hxx"));
        let ext_is_h = cmd
            .file
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e == "h");
        let is_cpp = ext_is_cpp
            || cmd.arguments.iter().any(|a| a == "c++" || a == "-xc++")
            || (ext_is_h && looks_like_cpp_header(&raw_text));

        let mut extra_defines: Vec<(String, String)> = Vec::new();
        let mut include_dirs: Vec<std::path::PathBuf> = Vec::new();
        include_dirs.push(cmd.directory.clone());
        let mut iter_args = cmd.arguments.iter();
        while let Some(arg) = iter_args.next() {
            if arg == "-I" {
                if let Some(dir) = iter_args.next() {
                    include_dirs.push(std::path::PathBuf::from(dir));
                }
                continue;
            } else if let Some(dir) = arg.strip_prefix("-I") {
                if !dir.is_empty() {
                    include_dirs.push(std::path::PathBuf::from(dir));
                }
                continue;
            }
            let def_str = if arg == "-D" {
                iter_args.next().map(|s| s.as_str())
            } else {
                arg.strip_prefix("-D")
            };
            if let Some(d) = def_str {
                if !d.is_empty() {
                    if let Some((k, v)) = d.split_once('=') {
                        extra_defines.push((k.to_string(), v.to_string()));
                    } else {
                        extra_defines.push((d.to_string(), "1".to_string()));
                    }
                }
            }
        }

        let pp = preprocess_source_for_tu_with_includes(
            &raw_text,
            &self.knowledge,
            &extra_defines,
            is_cpp,
            TargetAbi::default(),
            Some(&cmd.file),
            &include_dirs,
        );
        let src_bytes = pp.source.into_bytes();

        let mut parser = Parser::new();
        if is_cpp {
            parser.set_language(&tree_sitter_cpp::LANGUAGE.into())?;
        } else {
            parser.set_language(&tree_sitter_c::LANGUAGE.into())?;
        }

        let tree = parser
            .parse(&src_bytes, None)
            .with_context(|| format!("tree-sitter failed to parse {}", cmd.file.display()))?;

        let tu_name = cmd.file.to_string_lossy().to_string();
        let est_nodes = (src_bytes.len() / 24).max(256);
        let mut builder = TuShardBuilder::with_capacity(tu_name.clone(), est_nodes, est_nodes * 2);

        let mut raw_line_starts: Vec<u32> = Vec::with_capacity(raw_bytes.len() / 40 + 1);
        let mut raw_line_lens: Vec<u32> = Vec::with_capacity(raw_bytes.len() / 40 + 1);
        let mut line_start = 0u32;
        for (idx, &b) in raw_bytes.iter().enumerate() {
            if b == b'\n' {
                raw_line_starts.push(line_start);
                raw_line_lens.push((idx as u32).saturating_sub(line_start));
                line_start = (idx as u32) + 1;
            }
        }
        raw_line_starts.push(line_start);
        raw_line_lens.push((raw_bytes.len() as u32).saturating_sub(line_start));

        let mut ctx = FuzzyLowerCtx {
            src: &src_bytes,
            raw_line_starts,
            raw_line_lens,
            raw_len: raw_bytes.len() as u32,
            tu_name: tu_name.clone(),
            tu_file_id: tu_index as u32,
            is_cpp_lang: is_cpp,
            knowledge: &self.knowledge,
            b: &mut builder,
            current_fn: u32::MAX,
            current_fn_name: String::new(),
            current_switch_cond: SymbolId::NONE,
            lock_seq: 0,
            local_decls: FxHashMap::default(),
            uninit_locals: FxHashSet::default(),
            var_types: FxHashMap::default(),
            raw_var_types: FxHashMap::default(),
            global_vars: FxHashSet::default(),
            func_nodes: FxHashMap::default(),
            func_overloads: FxHashMap::default(),
            active_null_guards: FxHashSet::default(),
            active_implications: FxHashMap::default(),
            active_bounds_guards: FxHashSet::default(),
            active_mul_factors: FxHashMap::default(),
            pending_calls: Vec::new(),
            pending_temps: Vec::new(),
            method_fields: FxHashSet::default(),
            raii_scopes: Vec::new(),
            namespace: String::new(),
            current_record: None,
            current_record_bases: Vec::new(),
            active_catch_targets: Vec::new(),
            raii_lock_vars: FxHashMap::default(),
            records: FxHashMap::default(),
            user_dtors: FxHashSet::default(),
            fn_sigs: FxHashMap::default(),
            const_params: FxHashSet::default(),
            const_calls: FxHashSet::default(),
            const_methods: FxHashSet::default(),
            fn_keys: FxHashMap::default(),
            decl_types: FxHashMap::default(),
            call_args: FxHashMap::default(),
        };

        // Emit project-wide record/field layout metadata once per TU for downstream type-aware passes
        for info in self.knowledge.record_layouts.values() {
            let tsym = ctx.b.intern(&info.name).0;
            let bsym = info
                .base_class
                .as_deref()
                .map(|b| ctx.b.intern(b).0)
                .unwrap_or(u32::MAX);
            let mut flags = 0u8;
            if info.has_dtor {
                flags |= 1 << 0;
            }
            if classify_raii_kind(&info.name) == 2 {
                flags |= 1 << 1;
            } else if classify_raii_kind(&info.name) == 1 {
                flags |= 1 << 2;
            }
            if info.is_union {
                flags |= 1 << 3;
            }
            ctx.b.add_type_layout(TypeLayoutMeta {
                size_bytes: info.size_bytes,
                type_sym: tsym,
                base_sym: bsym,
                align_bytes: info.align_bytes,
                flags,
                _pad: [0; 3],
            });
            for f in &info.fields {
                let fsym = ctx.b.intern(&f.name).0;
                let ftysym = ctx.b.intern(&f.ty).0;
                ctx.b.add_field_layout(FieldLayoutMeta {
                    offset_bytes: f.offset_bytes,
                    size_bytes: f.size_bytes,
                    owner_type_sym: tsym,
                    field_sym: fsym,
                    field_type_sym: ftysym,
                });
            }
        }

        let tu_sym = ctx.b.intern(&tu_name);
        let tu_nid = ctx.b.add_node(
            NodeKind::TranslationUnit,
            NodeFlags::IS_DEFINITION,
            tu_sym,
            SymbolId::NONE,
            Span {
                file_id: tu_index as u32,
                start_byte: 0,
                len: src_bytes.len() as u32,
            },
        );

        let root = tree.root_node();
        let mut cursor = root.walk();
        for child in root.named_children(&mut cursor) {
            ctx.visit_top_level(child, tu_nid);
        }

        // Wire intra-TU direct calls. Overloads are told apart by their parameter types, from this
        // TU's declarations and the project's headers; the chosen overload's key lets the linker
        // find its definition in another TU.
        let pending = std::mem::take(&mut ctx.pending_calls);
        let mut overloaded_callers: FxHashSet<(u32, String)> = FxHashSet::default();
        for &(_, caller_fn, ref cname) in &pending {
            if ctx.func_overloads.get(cname).is_some_and(|v| v.len() > 1) {
                overloaded_callers.insert((caller_fn, cname.clone()));
            }
        }
        for &(call_nid, caller_fn, ref cname) in &pending {
            if let Some((target, key)) = ctx.choose_overload(call_nid, cname) {
                if let Some((key, is_static)) = key {
                    let usr_sym = ctx.b.intern(&key).0;
                    ctx.b.add_symbol_usr(SymbolUsrMeta {
                        node_id: call_nid.0,
                        usr_sym,
                        scoped_sym: usr_sym,
                        is_static: is_static as u8,
                        // A hint: the linker falls back to the name when no definition has this key.
                        _pad: [0xfa, 0, 0],
                    });
                }
                if let Some(t) = target {
                    ctx.b.add_edge(EdgeLayer::Call, call_nid, t);
                }
                continue;
            }
            if let Some(ov) = ctx.func_overloads.get(cname) {
                if ov.len() > 1 {
                    if let Some(&target) = ov
                        .iter()
                        .filter(|&&t| t.0 != caller_fn && !overloaded_callers.contains(&(t.0, cname.clone())))
                        .min_by_key(|t| !ctx.fn_keys.get(&t.0).is_some_and(|k| k.2))
                    {
                        ctx.b.add_edge(EdgeLayer::Call, call_nid, target);
                    }
                } else if let Some(&fn_nid) = ov.first() {
                    ctx.b.add_edge(EdgeLayer::Call, call_nid, fn_nid);
                }
            } else if let Some(&fn_nid) = ctx.func_nodes.get(cname) {
                ctx.b.add_edge(EdgeLayer::Call, call_nid, fn_nid);
            }
        }

        Ok(builder.finish())
    }
}

struct FuzzyLowerCtx<'a> {
    src: &'a [u8],
    raw_line_starts: Vec<u32>,
    raw_line_lens: Vec<u32>,
    raw_len: u32,
    tu_name: String,
    tu_file_id: u32,
    is_cpp_lang: bool,
    knowledge: &'a ProjectKnowledge,
    b: &'a mut TuShardBuilder,
    current_fn: u32,
    current_fn_name: String,
    current_switch_cond: SymbolId,
    lock_seq: u32,
    local_decls: FxHashMap<String, NodeId>,
    uninit_locals: FxHashSet<String>,
    var_types: FxHashMap<String, String>,
    raw_var_types: FxHashMap<String, String>,
    global_vars: FxHashSet<String>,
    func_nodes: FxHashMap<String, NodeId>,
    func_overloads: FxHashMap<String, Vec<NodeId>>,
    active_null_guards: FxHashSet<String>,
    active_implications: FxHashMap<String, Vec<String>>,
    active_bounds_guards: FxHashSet<String>,
    active_mul_factors: FxHashMap<String, Vec<String>>,
    pending_calls: Vec<(NodeId, u32, String)>,
    /// Temporary objects the current full expression makes: class, span, and the bytes of the
    /// expression that makes them. They are destroyed where the statement ends.
    pending_temps: Vec<(String, Span, (usize, usize))>,
    /// Inside a method, the fields its class (and bases) have: a bare use is `this->field`.
    method_fields: FxHashSet<String>,
    raii_scopes: Vec<Vec<(u32, u32, u8, String, Option<u32>)>>,
    namespace: String,
    current_record: Option<String>,
    current_record_bases: Vec<String>,
    active_catch_targets: Vec<NodeId>,
    raii_lock_vars: FxHashMap<String, String>,
    /// Classes defined in this TU: bases and fields (name, full type).
    records: FxHashMap<String, RecInfo>,
    /// Classes of this TU with a user-declared destructor.
    user_dtors: FxHashSet<String>,
    /// Function node -> its parameter list.
    fn_sigs: FxHashMap<u32, overload::Sig>,
    /// Function node -> (the overload key the linker matches calls with, internal linkage,
    /// whether the node is a definition).
    const_params: FxHashSet<u32>,
    const_calls: FxHashSet<u32>,
    const_methods: FxHashSet<u32>,
    fn_keys: FxHashMap<u32, (String, bool, bool)>,
    /// Variable, parameter and field -> its full declared type (`Widget*`, `const char*`).
    decl_types: FxHashMap<String, String>,
    /// Call node -> its argument types, for the overload choice.
    call_args: FxHashMap<u32, Vec<overload::ArgTy>>,
}

#[derive(Default, Clone)]
struct RecInfo {
    virtual_dtor: bool,
    direct_virtual: Vec<String>,
    bases: Vec<String>,
    fields: Vec<(String, String)>,
}

/// The class hierarchy as the fuzzy front end knows it: this TU's classes, then the project's.
struct World<'b> {
    records: &'b FxHashMap<String, RecInfo>,
    k: &'b ProjectKnowledge,
}

fn short_type(name: &str) -> &str {
    let core = name.split('<').next().unwrap_or(name).trim();
    core.rsplit("::").next().unwrap_or(core)
}

impl World<'_> {
    fn bases(&self, c: &str) -> Vec<String> {
        let c = short_type(c);
        match self.records.get(c) {
            Some(r) if !r.bases.is_empty() => r.bases.iter().map(|b| short_type(b).to_string()).collect(),
            _ => self
                .k
                .record_layouts
                .get(c)
                .map(|r| r.base_classes.iter().map(|b| short_type(b).to_string()).collect())
                .unwrap_or_default(),
        }
    }

    fn virtual_edge(&self, cls: &str, base: &str) -> bool {
        let cls = short_type(cls);
        self.records.get(cls).map(|r| &r.direct_virtual)
            .or_else(|| self.k.virtual_bases.get(cls))
            .is_some_and(|bases| bases.iter().any(|b| short_type(b) == base))
    }

    // Walk both local and header records in construction order. Visit each
    // record once, but check every edge for mixed virtual/non-virtual inheritance.
    fn collect_virtual(&self, c: &str, visited: &mut FxHashSet<String>, out: &mut Vec<String>) {
        if visited.len() >= 256 || !visited.insert(c.to_owned()) {
            return;
        }
        for base in self.bases(c) {
            self.collect_virtual(&base, visited, out);
            if self.virtual_edge(c, &base) && !out.contains(&base) {
                out.push(base);
            }
        }
    }

    fn fields(&self, c: &str) -> Vec<(String, String)> {
        let c = short_type(c);
        match self.records.get(c) {
            Some(r) => r.fields.clone(),
            None => self
                .k
                .record_layouts
                .get(c)
                .map(|r| r.fields.iter().filter(|f| f.ty != "fn_ptr").map(|f| (f.name.clone(), f.ty.clone())).collect())
                .unwrap_or_default(),
        }
    }
}

impl overload::ClassWorld for World<'_> {
    fn is_class(&self, name: &str) -> bool {
        let c = short_type(name);
        self.records.contains_key(c) || self.k.record_layouts.contains_key(c)
    }

    fn derives_from(&self, derived: &str, base: &str) -> bool {
        let target = short_type(base);
        let mut todo = vec![short_type(derived).to_string()];
        let mut seen = FxHashSet::default();
        while let Some(c) = todo.pop() {
            if c == target {
                return true;
            }
            if seen.len() > 64 || !seen.insert(c.clone()) {
                continue;
            }
            todo.extend(self.bases(&c));
        }
        false
    }
}

/// The pointer, reference and array parts a declarator adds to its declaration's type.
fn declarator_suffix(n: Node<'_>) -> String {
    match n.kind() {
        "pointer_declarator" | "abstract_pointer_declarator" => {
            let inner = n.child_by_field_name("declarator").map(declarator_suffix).unwrap_or_default();
            format!("*{}", inner)
        }
        "reference_declarator" | "abstract_reference_declarator" => {
            let mut c = n.walk();
            let inner = n.named_children(&mut c).next().map(declarator_suffix).unwrap_or_default();
            let amp = if n.child(0).is_some_and(|t| t.kind() == "&&") { "&&" } else { "&" };
            format!("{}{}", amp, inner)
        }
        "array_declarator" | "abstract_array_declarator" => {
            let inner = n.child_by_field_name("declarator").map(declarator_suffix).unwrap_or_default();
            format!("{}[]", inner)
        }
        "init_declarator" | "parenthesized_declarator" => {
            let inner = n.child_by_field_name("declarator").or_else(|| n.named_child(0));
            inner.map(declarator_suffix).unwrap_or_default()
        }
        _ => String::new(),
    }
}

/// Whether a declarator declares a plain object (no pointer, reference, array or function).
fn declares_object(n: Node<'_>) -> bool {
    match n.kind() {
        "identifier" | "field_identifier" | "qualified_identifier" => true,
        "init_declarator" => n.child_by_field_name("declarator").is_some_and(declares_object),
        _ => false,
    }
}

impl<'a> FuzzyLowerCtx<'a> {
    #[inline]
    fn text(&self, n: Node<'_>) -> &'a str {
        std::str::from_utf8(&self.src[n.start_byte()..n.end_byte()]).unwrap_or("")
    }

    #[inline]
    fn span(&self, n: Node<'_>) -> Span {
        let sp = n.start_position();
        let start_byte = if sp.row < self.raw_line_starts.len() {
            let ls = self.raw_line_starts[sp.row];
            let ll = self.raw_line_lens[sp.row];
            ls.saturating_add((sp.column as u32).min(ll))
        } else {
            (n.start_byte() as u32).min(self.raw_len)
        };
        let len = (n.end_byte().saturating_sub(n.start_byte())) as u32;
        Span {
            file_id: self.tu_file_id,
            start_byte,
            len,
        }
    }

    fn connect_cfg(&mut self, preds: &[NodeId], dst: NodeId) {
        for &p in preds {
            self.b.add_edge(EdgeLayer::Cfg, p, dst);
        }
    }

    /// The overload a call reaches when its name has several parameter lists in reach: the node of
    /// this TU that declares it (if any) and its key for the linker. `None` when the name has a
    /// single parameter list or the arguments do not single one out.
    #[allow(clippy::type_complexity)]
    fn choose_overload(&self, call: NodeId, name: &str) -> Option<(Option<NodeId>, Option<(String, bool)>)> {
        let args = self.call_args.get(&call.0)?;
        // For a const object the mutable overload is not viable. Limit the
        // shortcut to one defined const method with no explicit arguments.
        if args.is_empty() && self.const_calls.contains(&call.0) {
            let mut methods = self.func_overloads.get(name)?.iter().filter(|id| {
                self.const_methods.contains(&id.0)
                    && self.fn_sigs.get(&id.0).is_some_and(|sig| sig.accepts_arity(0))
            });
            if let Some(&id) = methods.next() {
                if methods.next().is_none() {
                    return Some((Some(id), None));
                }
            }
        }
        // (signature, node of this TU, key, internal linkage)
        let mut cands: Vec<(&overload::Sig, Option<NodeId>, String, bool)> = Vec::new();
        for &nid in self.func_overloads.get(name).map(Vec::as_slice).unwrap_or(&[]) {
            if let (Some(sig), Some((key, st, is_def))) = (self.fn_sigs.get(&nid.0), self.fn_keys.get(&nid.0)) {
                match cands.iter_mut().find(|c| &c.2 == key) {
                    // A definition wins over a declaration of the same overload.
                    Some(c) => {
                        if *is_def {
                            c.1 = Some(nid);
                        }
                    }
                    None => cands.push((sig, Some(nid), key.clone(), *st)),
                }
            }
        }
        for sig in self.knowledge.method_params.get(name).map(Vec::as_slice).unwrap_or(&[]) {
            let key = overload::overload_key(name, sig, self.knowledge);
            if !cands.iter().any(|c| c.2 == key) {
                cands.push((sig, None, key, false));
            }
        }
        if cands.len() < 2 {
            return None;
        }
        let sigs: Vec<&overload::Sig> = cands.iter().map(|c| c.0).collect();
        let i = overload::choose(&sigs, args, self.knowledge, &self.world())?;
        let (_, nid, key, st) = &cands[i];
        Some((*nid, Some((key.clone(), *st))))
    }

    fn world(&self) -> World<'_> {
        World { records: &self.records, k: self.knowledge }
    }

    fn is_class(&self, name: &str) -> bool {
        use overload::ClassWorld;
        !name.is_empty() && self.world().is_class(name)
    }

    /// Whether `name` is a function known to this TU or to the project.
    fn is_known_function(&self, name: &str) -> bool {
        self.func_overloads.contains_key(name)
            || self.func_nodes.contains_key(name)
            || self.knowledge.method_params.contains_key(name)
            || self.knowledge.known_funcs.contains(name)
    }

    /// `Class::method`, found in the class or the nearest base class that declares it.
    fn find_method(&self, class: &str, method: &str) -> Option<String> {
        let class = short_type(class);
        let mut todo = std::collections::VecDeque::from([class.to_string()]);
        let real = self.knowledge.resolve_typedef(class);
        if real != class {
            todo.push_back(short_type(&real).to_string());
        }
        let mut seen = FxHashSet::default();
        while let Some(c) = todo.pop_front() {
            if !seen.insert(c.clone()) || seen.len() > 64 {
                continue;
            }
            let qual = format!("{}::{}", c, method);
            if self.is_known_function(&qual) {
                return Some(qual);
            }
            todo.extend(self.world().bases(&c));
        }
        None
    }

    fn has_user_ctor(&self, c: &str) -> bool {
        let c = short_type(c);
        self.is_known_function(&format!("{}::{}", c, c))
    }

    fn has_virtual_dtor(&self, class: &str) -> bool {
        let mut pending = vec![short_type(class).to_owned()];
        let mut seen = FxHashSet::default();
        while let Some(c) = pending.pop() {
            if !seen.insert(c.clone()) {
                continue;
            }
            if self.records.get(&c).is_some_and(|r| r.virtual_dtor) {
                return true;
            }
            pending.extend(self.world().bases(&c));
        }
        false
    }

    /// A direct temporary initializer extends the complete object's lifetime.
    /// An lvalue or a function returning a reference does not transfer ownership.
    fn bound_temporary(&self, decl: Node<'_>) -> Option<String> {
        let mut value = decl.child_by_field_name("value")?;
        while value.kind() == "parenthesized_expression" {
            value = value.named_child(0)?;
        }
        let ty = match value.kind() {
            "compound_literal_expression" => value.child_by_field_name("type")?,
            "call_expression" => value.child_by_field_name("function")?,
            _ => return None,
        };
        let name = self.text(ty).trim();
        let cls = short_type(name);
        (self.is_class(cls) && !self.func_overloads.contains_key(name)
            && !self.local_decls.contains_key(name) && !self.decl_types.contains_key(name))
            .then(|| cls.to_owned())
    }

    fn has_user_dtor(&self, c: &str) -> bool {
        let c = short_type(c);
        self.user_dtors.contains(c)
            || self.is_known_function(&format!("{}::~{}", c, c))
            || self.knowledge.record_layouts.get(c).is_some_and(|r| r.has_dtor)
    }

    /// The class a declared type names when it declares an object (not a pointer or reference).
    fn object_class(&self, ty: &str) -> Option<String> {
        if ty.contains('*') || ty.contains('&') || ty.contains('[') {
            return None;
        }
        let clean = clean_type_name(ty);
        let c = short_type(&clean);
        (self.is_class(c) && classify_raii_kind(ty) == 0).then(|| c.to_string())
    }

    /// The constructors that constructing a `c` runs: its own, or, when it has none, those its
    /// implicit constructor runs for its bases and members.
    fn ctor_effects(&self, c: &str, depth: u32, out: &mut Vec<String>) {
        let c = short_type(c);
        if depth > 8 {
            return;
        }
        if self.has_user_ctor(c) {
            out.push(format!("{}::{}", c, c));
            return;
        }
        let w = self.world();
        for b in w.bases(c) {
            self.ctor_effects(&b, depth + 1, out);
        }
        for (_, fty) in w.fields(c) {
            if let Some(fc) = self.object_class(&fty) {
                self.ctor_effects(&fc, depth + 1, out);
            }
        }
    }

    /// The destructors that destroying a `c` runs: its own, or, when it has none, its members' and
    /// bases' (in reverse order).
    fn dtor_effects(&self, c: &str, depth: u32, out: &mut Vec<String>) {
        let c = short_type(c);
        if depth > 8 {
            return;
        }
        if self.has_user_dtor(c) {
            out.push(format!("{}::~{}", c, c));
            return;
        }
        self.member_dtor_effects(c, depth, out);
    }

    /// The destructors a destructor of `c` runs after its body: members', then bases', in reverse.
    fn member_dtor_effects(&self, c: &str, depth: u32, out: &mut Vec<String>) {
        self.destroy_subobjects(c, depth, out);
        let mut shared = Vec::new();
        self.world().collect_virtual(c, &mut FxHashSet::default(), &mut shared);
        for v in shared.iter().rev() {
            self.destroy_base(v, depth + 1, out);
        }
    }

    // A base subobject does not own its virtual bases. A field is a complete object.
    fn destroy_subobjects(&self, c: &str, depth: u32, out: &mut Vec<String>) {
        let w = self.world();
        for (_, fty) in w.fields(c).iter().rev() {
            if let Some(fc) = self.object_class(fty) {
                self.dtor_effects(&fc, depth + 1, out);
            }
        }
        for b in w.bases(c).iter().rev() {
            if !w.virtual_edge(c, b) {
                self.destroy_base(b, depth + 1, out);
            }
        }
    }

    fn destroy_base(&self, c: &str, depth: u32, out: &mut Vec<String>) {
        if depth > 8 {
            return;
        }
        if self.has_user_dtor(c) {
            out.push(format!("{}::~{}", c, c));
        } else {
            self.destroy_subobjects(c, depth, out);
        }
    }

    /// A call node for `name` (a constructor, destructor or other function the code does not
    /// spell as a call), linked like any direct call.
    fn emit_named_call(&mut self, name: &str, parent: NodeId, span: Span, flags: u8) -> NodeId {
        let csym = self.b.intern(name);
        let nid = self.b.add_node(NodeKind::CallExpr, flags, csym, SymbolId::NONE, span);
        self.b.add_edge(EdgeLayer::Ast, parent, nid);
        self.b.add_call_site(CallSiteMeta {
            arg0_int: NO_INT_VAL,
            arg1_int: NO_INT_VAL,
            arg2_int: NO_INT_VAL,
            call_node: nid.0,
            enclosing_fn: self.current_fn,
            callee_sym: csym.0,
            arg0_sym: u32::MAX,
            arg1_sym: u32::MAX,
            arg2_sym: u32::MAX,
            is_indirect: u8::from(flags & NodeFlags::IS_INDIRECT != 0),
            _pad: [0; 7],
        });
        if flags & NodeFlags::IS_INDIRECT == 0 {
            self.pending_calls.push((nid, self.current_fn, name.to_string()));
        }
        self.call_args.insert(nid.0, Vec::new());
        nid
    }

    /// Visits `args` as the arguments of `call`, recording their types for the overload choice.
    fn visit_call_args(&mut self, call: NodeId, args: &[Node<'_>]) {
        let mut tys = Vec::with_capacity(args.len());
        for (idx, &a) in args.iter().enumerate() {
            tys.push(self.arg_type(a));
            let atxt = self.text(a).trim().trim_start_matches('&').trim();
            let asym = if atxt.is_empty() { u32::MAX } else { self.b.intern(atxt).0 };
            let aint = self.knowledge.eval_const(atxt).unwrap_or(NO_INT_VAL);
            let anid = if a.kind() == "parameter_declaration" {
                // `T v(x);` parsed as a function declaration: its "parameters" are the arguments.
                let sym = self.b.intern(atxt);
                let n = self.b.add_node(NodeKind::Identifier, NodeFlags::NONE, sym, SymbolId::NONE, self.span(a));
                self.b.add_edge(EdgeLayer::Ast, call, n);
                if let Some(&dn) = self.local_decls.get(atxt) {
                    self.b.add_edge(EdgeLayer::DataFlow, dn, n);
                }
                Some(n)
            } else {
                self.visit_expr(a, call, false)
            };
            self.b.add_call_arg(CallArgMeta {
                arg_int: aint,
                call_node: call.0,
                arg_node: anid.map(|x| x.0).unwrap_or(call.0),
                arg_sym: asym,
                arg_index: idx as u16,
                _pad: [0; 2],
            });
            if let Some(anid) = anid {
                self.b.add_edge(EdgeLayer::DataFlow, anid, call);
            }
        }
        self.call_args.insert(call.0, tys);
    }

    /// Constructs a `c` from `args`: its constructor, or what its implicit constructor runs.
    /// Returns the call nodes, outermost first.
    fn emit_construction(&mut self, c: &str, args: &[Node<'_>], parent: NodeId, span: Span) -> Vec<NodeId> {
        let c = short_type(c).to_string();
        if self.has_user_ctor(&c) {
            let nid = self.emit_named_call(&format!("{}::{}", c, c), parent, span, NodeFlags::NONE);
            self.visit_call_args(nid, args);
            return vec![nid];
        }
        // Aggregate initialization and implicit constructors: no call for the object itself.
        for &a in args {
            self.visit_expr(a, parent, false);
        }
        if !args.is_empty() {
            return Vec::new();
        }
        let mut effects = Vec::new();
        self.ctor_effects(&c, 0, &mut effects);
        effects
            .iter()
            .map(|e| self.emit_named_call(e, parent, span, NodeFlags::IS_IMPLICIT))
            .collect()
    }

    /// Destroys a `c` after `prev` in the CFG; returns the new CFG tail.
    fn emit_destruction(&mut self, c: &str, parent: NodeId, prev: &[NodeId], span: Span) -> Vec<NodeId> {
        let mut effects = Vec::new();
        self.dtor_effects(c, 0, &mut effects);
        let mut cur = prev.to_vec();
        for e in effects {
            let dnid = self.emit_named_call(&e, parent, span, NodeFlags::IS_IMPLICIT);
            self.connect_cfg(&cur, dnid);
            cur = vec![dnid];
        }
        cur
    }

    /// Destroys, after `prev`, the temporaries made since `mark`, last made first. A temporary that
    /// initializes an object or is returned (`elided`) is that object: it is not destroyed here.
    fn destroy_temporaries(&mut self, mark: usize, elided: &[Node<'_>], parent: NodeId, prev: &[NodeId]) -> Vec<NodeId> {
        let made: Vec<_> = self.pending_temps.drain(mark.min(self.pending_temps.len())..).collect();
        let elided: Vec<(usize, usize)> = elided
            .iter()
            .map(|&n| {
                let mut n = n;
                while n.kind() == "parenthesized_expression" {
                    match n.named_child(0) {
                        Some(c) => n = c,
                        None => break,
                    }
                }
                (n.start_byte(), n.end_byte())
            })
            .collect();
        let mut cur = prev.to_vec();
        for (cls, span, bytes) in made.into_iter().rev() {
            if elided.contains(&bytes) {
                continue;
            }
            cur = self.emit_destruction(&cls, parent, &cur, span);
        }
        cur
    }

    fn arg_type(&self, n: Node<'_>) -> overload::ArgTy {
        use overload::ArgTy;
        let t = self.text(n).trim();
        match n.kind() {
            "number_literal" if t == "0" => ArgTy::Null,
            "nullptr" | "null" => ArgTy::Null,
            "identifier" if t == "NULL" => ArgTy::Null,
            "parenthesized_expression" => n.named_child(0).map(|c| self.arg_type(c)).unwrap_or(ArgTy::Unknown),
            _ => match self.expr_type(n) {
                Some(ty) => ArgTy::Type(ty),
                None if n.kind() == "identifier" && self.knowledge.int_consts.contains_key(t) => ArgTy::Type("int".into()),
                None => ArgTy::Unknown,
            },
        }
    }

    /// The type of a literal, as C++ gives it.
    fn literal_type(&self, n: Node<'_>) -> Option<&'static str> {
        let t = self.text(n).trim();
        Some(match n.kind() {
            "number_literal" => {
                let lower = t.to_ascii_lowercase();
                let is_hex = lower.starts_with("0x");
                if !is_hex && (lower.contains('.') || lower.contains('e')) {
                    if lower.ends_with('f') {
                        "float"
                    } else {
                        "double"
                    }
                } else if lower.ends_with("ull") || lower.ends_with("llu") {
                    "unsigned long long"
                } else if lower.ends_with("ul") || lower.ends_with("lu") {
                    "unsigned long"
                } else if lower.ends_with("ll") {
                    "long long"
                } else if lower.ends_with('u') {
                    "unsigned int"
                } else if lower.ends_with('l') {
                    "long"
                } else {
                    "int"
                }
            }
            "string_literal" | "concatenated_string" | "raw_string_literal" => "const char*",
            "char_literal" => "char",
            "true" | "false" => "bool",
            _ => return None,
        })
    }

    /// Search enclosing named namespaces from the innermost scope out.
    fn namespace_function(&self, name: &str) -> Option<String> {
        let mut scope = self.namespace.strip_suffix("::")?;
        loop {
            let key = format!("{}::{}", scope, name);
            if self.func_overloads.contains_key(&key) {
                return Some(key);
            }
            scope = scope.rsplit_once("::")?.0;
        }
    }

    /// Conservative ADL for one argument of a namespace-qualified record type.
    /// Do not override an ordinary definition, or guess across multiple namespaces.
    fn associated_function(&self, call: Node<'_>, name: &str) -> Option<String> {
        if !is_simple_ident(name) || self.local_decls.contains_key(name)
            || self.func_overloads.get(name).is_some_and(|ids|
                ids.iter().any(|id| self.fn_keys.get(&id.0).is_some_and(|k| k.2))) {
            return None;
        }
        let args = call.child_by_field_name("arguments")?;
        if args.named_child_count() != 1 { return None; }
        let arg = args.named_child(0)?;
        if arg.kind() != "identifier" { return None; }
        let ty = self.decl_types.get(self.text(arg))?.trim_end_matches('&');
        let (ns, record) = ty.rsplit_once("::")?;
        if !is_simple_ident(record) || !ns.split("::").all(is_simple_ident) { return None; }
        let qual = format!("{}::{}", ns, name);
        let ids = self.func_overloads.get(&qual)?;
        let mut matches = ids.iter().filter(|id| {
            self.fn_keys.get(&id.0).is_some_and(|k| k.2)
                && self.fn_sigs.get(&id.0).is_some_and(|sig| {
                    if sig.params.len() != 1 { return false; }
                    let param = sig.params[0].trim_end_matches('&');
                    param == ty || param == record
                })
        });
        matches.next()?;
        matches.next().is_none().then_some(qual)
    }

    /// The type of an expression, as far as declarations in reach tell it.
    fn expr_type(&self, n: Node<'_>) -> Option<String> {
        if let Some(lt) = self.literal_type(n) {
            return Some(lt.to_string());
        }
        let t = self.text(n).trim();
        let from_text = || {
            type_resolver::resolve_expr_ctype(t, &self.decl_types, self.knowledge)
                .filter(|ct| !ct.base.is_empty())
                .map(|ct| format!("{}{}", ct.base, "*".repeat(ct.ptr_depth as usize)))
        };
        match n.kind() {
            "identifier" => self.decl_types.get(t).cloned().or_else(|| self.var_types.get(t).cloned()),
            "this" => self.decl_types.get("this").cloned(),
            "parenthesized_expression" => n.named_child(0).and_then(|c| self.expr_type(c)),
            "cast_expression" => n.child_by_field_name("type").map(|ty| overload::pretty_type(self.text(ty))),
            "new_expression" => n.child_by_field_name("type").map(|ty| format!("{}*", overload::pretty_type(self.text(ty)))),
            "pointer_expression" => {
                let op = n.child_by_field_name("operator").map(|o| self.text(o).trim()).unwrap_or("");
                let inner = self.expr_type(n.child_by_field_name("argument")?)?;
                match op {
                    "&" => Some(format!("{}*", inner)),
                    _ => inner.strip_suffix('*').map(str::to_string),
                }
            }
            "field_expression" => {
                let owner = self.expr_type(n.child_by_field_name("argument")?)?;
                let field = self.text(n.child_by_field_name("field")?).trim();
                let mut todo = vec![short_type(&clean_type_name(&owner)).to_string()];
                let mut seen = FxHashSet::default();
                while let Some(c) = todo.pop() {
                    if !seen.insert(c.clone()) || seen.len() > 64 {
                        continue;
                    }
                    let w = self.world();
                    if let Some((_, fty)) = w.fields(&c).into_iter().find(|(f, _)| f == field) {
                        return Some(fty);
                    }
                    todo.extend(w.bases(&c));
                }
                from_text()
            }
            "call_expression" => {
                let f = n.child_by_field_name("function")?;
                let ft = self.text(f).trim();
                if matches!(f.kind(), "identifier" | "qualified_identifier" | "template_type" | "type_identifier")
                    && self.is_class(short_type(ft))
                    && !self.is_known_function(ft)
                {
                    return Some(short_type(ft).to_string());
                }
                let callee = if f.kind() == "field_expression" {
                    let obj = self.expr_type(f.child_by_field_name("argument")?)?;
                    let m = self.text(f.child_by_field_name("field")?).trim();
                    self.find_method(&clean_type_name(&obj), m)?
                } else {
                    ft.to_string()
                };
                self.knowledge
                    .func_return_types
                    .get(&callee)
                    .or_else(|| self.knowledge.func_return_types.get(callee.rsplit("::").next().unwrap_or(&callee)))
                    .cloned()
            }
            _ => from_text(),
        }
    }

    /// The full declared type of a declarator: `Widget` with `*p` is `Widget*`.
    fn declarator_type(&self, ty: &str, declarator: Option<Node<'_>>) -> String {
        let suffix = declarator.map(declarator_suffix).unwrap_or_default();
        overload::pretty_type(&format!("{}{}", ty.trim(), suffix))
    }

    /// Emits the parameters of a function declarator as `ParamDecl` children of `fn_nid` and
    /// returns its signature.
    fn param_list_sig(&mut self, plist: Option<Node<'_>>) -> overload::Sig {
        let mut sig = overload::Sig { params: Vec::new(), required: 0 };
        let Some(pl) = plist else { return sig };
        let mut c = pl.walk();
        for p in pl.named_children(&mut c) {
            if !matches!(p.kind(), "parameter_declaration" | "optional_parameter_declaration") {
                continue;
            }
            let ty = p.child_by_field_name("type").map(|t| self.text(t)).unwrap_or("");
            let full = self.declarator_type(ty, p.child_by_field_name("declarator"));
            if full == "void" {
                continue;
            }
            if p.kind() == "parameter_declaration" {
                sig.required = sig.params.len() + 1;
            }
            sig.params.push(full);
        }
        sig
    }

    /// Emits a declaration's parameters as `ParamDecl` children of `fn_nid`; returns its signature.
    fn emit_decl_params(&mut self, fn_nid: NodeId, plist: Option<Node<'_>>) -> overload::Sig {
        let sig = self.param_list_sig(plist);
        if let Some(pl) = plist {
            let mut c = pl.walk();
            for p in pl.named_children(&mut c) {
                if !matches!(p.kind(), "parameter_declaration" | "optional_parameter_declaration") {
                    continue;
                }
                let ty = p.child_by_field_name("type").map(|t| self.text(t)).unwrap_or("");
                let full = self.declarator_type(ty, p.child_by_field_name("declarator"));
                if full == "void" {
                    continue;
                }
                let pname = p.child_by_field_name("declarator").map(|d| extract_declarator_name(d, self.src)).unwrap_or_default();
                let psym = if pname.is_empty() { SymbolId::NONE } else { self.b.intern(&pname) };
                let tsym = self.b.intern(&full);
                let pnid = self.b.add_node(NodeKind::ParamDecl, NodeFlags::NONE, psym, tsym, self.span(p));
                self.b.add_edge(EdgeLayer::Ast, fn_nid, pnid);
            }
        }
        sig
    }

    /// Records the overload key of a function node; `name` is its name for the linker.
    fn register_overload(&mut self, nid: NodeId, name: &str, sig: overload::Sig, is_static: bool, is_def: bool) {
        let key = overload::overload_key(name, &sig, self.knowledge);
        self.fn_keys.insert(nid.0, (key, is_static, is_def));
        self.fn_sigs.insert(nid.0, sig);
    }

    fn visit_top_level(&mut self, n: Node<'_>, parent: NodeId) {
        match n.kind() {
            "function_definition" => {
                self.visit_function_def(n, parent);
            }
            "declaration" => {
                self.visit_declaration(n, parent, true);
            }
            "struct_specifier" | "class_specifier" | "union_specifier" => {
                self.visit_record(n, parent);
            }
            "type_definition" => {
                let mut c = n.walk();
                for ch in n.named_children(&mut c) {
                    if matches!(ch.kind(), "struct_specifier" | "class_specifier" | "union_specifier") {
                        self.visit_record(ch, parent);
                    }
                }
            }
            "namespace_definition" => {
                let old_len = self.namespace.len();
                if let Some(name) = n.child_by_field_name("name") {
                    let name = self.text(name).trim();
                    if name.split("::").all(is_simple_ident) {
                        self.namespace.push_str(name);
                        self.namespace.push_str("::");
                    }
                }
                if let Some(body) = n.child_by_field_name("body") {
                    self.visit_top_level(body, parent);
                }
                self.namespace.truncate(old_len);
            }
            "linkage_specification" | "declaration_list"
            | "template_declaration" | "preproc_ifdef" | "preproc_if" | "preproc_else"
            | "preproc_elif" => {
                let mut c = n.walk();
                for ch in n.named_children(&mut c) {
                    self.visit_top_level(ch, parent);
                }
            }
            _ => {}
        }
    }

    fn visit_record(&mut self, n: Node<'_>, parent: NodeId) {
        let name = n
            .child_by_field_name("name")
            .map(|x| self.text(x).trim())
            .unwrap_or("");
        let body = match n.child_by_field_name("body") {
            Some(b) => b,
            None => return, // Skip forward declarations like `class XMLDocument;`
        };
        let sym = if name.is_empty() {
            SymbolId::NONE
        } else {
            self.b.intern(name)
        };
        let nid = self.b.add_node(
            NodeKind::RecordDecl,
            NodeFlags::IS_DEFINITION,
            sym,
            SymbolId::NONE,
            self.span(n),
        );
        self.b.add_edge(EdgeLayer::Ast, parent, nid);

        // Extract C++ base classes from `base_class_clause`
        let mut bases: Vec<String> = Vec::new();
        let mut direct_virtual = Vec::new();
        {
            let mut bc = n.walk();
            for ch in n.named_children(&mut bc) {
                if ch.kind() == "base_class_clause" {
                    let btxt = self.text(ch);
                    for part in btxt.trim_start_matches(':').split(',') {
                        let cleaned = part
                            .replace("public", "")
                            .replace("protected", "")
                            .replace("private", "")
                            .replace("virtual", "")
                            .trim()
                            .to_string();
                        if !cleaned.is_empty() {
                            let short = cleaned.rsplit("::").next().unwrap_or(&cleaned).to_string();
                            if part.split_whitespace().any(|word| word == "virtual") {
                                direct_virtual.push(short.clone());
                            }
                            bases.push(short);
                        }
                    }
                }
            }
        }
        if bases.is_empty() && !name.is_empty() {
            if let Some(info) = self.knowledge.record_layouts.get(name) {
                bases.extend(info.base_classes.iter().cloned());
            }
        }

        if !name.is_empty() {
            let mut info = self.record_info(body, &bases);
            info.0.direct_virtual = direct_virtual;
            if info.1 {
                self.user_dtors.insert(short_type(name).to_string());
            }
            self.records.insert(short_type(name).to_string(), info.0);
        }

        let saved_rec = self.current_record.replace(name.to_string());
        let saved_bases = std::mem::replace(&mut self.current_record_bases, bases);

        let mut c = body.walk();
        for ch in body.named_children(&mut c) {
            self.visit_record_member(ch, nid, name);
        }

        if !name.is_empty() && !self.has_user_dtor(name) && self.has_virtual_dtor(name) {
            self.emit_implicit_override(name, nid, self.span(n));
        }
        self.current_record = saved_rec;
        self.current_record_bases = saved_bases;
    }

    /// A derived class inherits virtual destruction even if no destructor is written.
    fn emit_implicit_override(&mut self, cls: &str, parent: NodeId, span: Span) {
        let method = format!("~{}", cls);
        let name = format!("{}::{}", cls, method);
        let sym = self.b.intern(&name);
        let flags = NodeFlags::IS_IMPLICIT | NodeFlags::IS_DEFINITION | NodeFlags::IS_VIRTUAL;
        let id = self.b.add_node(NodeKind::FunctionDecl, flags, sym, SymbolId::NONE, span);
        self.b.add_edge(EdgeLayer::Ast, parent, id);
        self.func_nodes.insert(name.clone(), id);
        self.func_overloads.entry(name.clone()).or_default().push(id);
        let sig = overload::Sig { params: Vec::new(), required: 0 };
        self.register_overload(id, &name, sig, false, true);
        let usr_sym = self.b.intern(&self.fn_keys[&id.0].0).0;
        let scoped_sym = self.b.intern(&format!("{}#0", name)).0;
        self.b.add_symbol_usr(SymbolUsrMeta {
            node_id: id.0, usr_sym, scoped_sym, is_static: 0, _pad: [0; 3],
        });
        self.emit_vtable_bindings(cls, &method, &name, id.0);
        let saved = std::mem::replace(&mut self.current_fn, id.0);
        let mut effects = Vec::new();
        self.member_dtor_effects(cls, 0, &mut effects);
        let end = Span { start_byte: span.start_byte + span.len.saturating_sub(1), len: 1, ..span };
        let mut prev = id;
        for effect in effects {
            let call = self.emit_named_call(&effect, id, end, NodeFlags::IS_IMPLICIT);
            self.connect_cfg(&[prev], call);
            prev = call;
        }
        self.current_fn = saved;
    }

    /// The base and member construction a constructor of `cls` runs before its body, chained in the
    /// CFG after `prev`; returns the new CFG tail.
    fn emit_member_construction(&mut self, def: Node<'_>, cls: &str, fn_nid: NodeId, prev: Vec<NodeId>) -> Vec<NodeId> {
        let mut written: Vec<(String, Node<'_>)> = Vec::new();
        if let Some(list) = find_child_kind(def, "field_initializer_list") {
            let mut c = list.walk();
            for init in list.named_children(&mut c) {
                if init.kind() != "field_initializer" {
                    continue;
                }
                if let Some(target) = init.named_child(0) {
                    written.push((short_type(self.text(target).trim()).to_string(), init));
                }
            }
        }
        let w = self.world();
        let bases = w.bases(cls);
        let fields = w.fields(cls);
        let mut cur = prev;
        // Bases, then members, in declaration order.
        let mut parts: Vec<(String, Option<String>)> = bases.into_iter().map(|b| (b.clone(), Some(b))).collect();
        parts.extend(fields.into_iter().map(|(f, ty)| (f, self.object_class(&ty))));
        for (name, class) in parts {
            let init = written.iter().find(|(n, _)| *n == name).map(|(_, i)| *i);
            let span = init.map(|i| self.span(i)).unwrap_or_else(|| self.span(def));
            let nodes = match (init, class) {
                (Some(i), Some(class)) => {
                    let args: Vec<Node<'_>> = i
                        .named_child(1)
                        .map(|a| {
                            let mut ac = a.walk();
                            a.named_children(&mut ac).collect()
                        })
                        .unwrap_or_default();
                    self.emit_construction(&class, &args, fn_nid, span)
                }
                (None, Some(class)) => self.emit_construction(&class, &[], fn_nid, span),
                (Some(i), None) => {
                    // A scalar member's initializer: its argument expressions still run.
                    if let Some(a) = i.named_child(1) {
                        let mut ac = a.walk();
                        let args: Vec<Node<'_>> = a.named_children(&mut ac).collect();
                        for arg in args {
                            self.visit_expr(arg, fn_nid, false);
                        }
                    }
                    Vec::new()
                }
                (None, None) => Vec::new(),
            };
            for nid in nodes {
                self.connect_cfg(&cur, nid);
                cur = vec![nid];
            }
        }
        cur
    }

    /// The arguments of `T v(a, b);` when tree-sitter read it as a function declaration: every
    /// "parameter" is a bare name of a variable in scope.
    fn ctor_decl_args<'t>(&self, fd: Node<'t>) -> Option<Vec<Node<'t>>> {
        let pl = fd.child_by_field_name("parameters")?;
        let mut c = pl.walk();
        let params: Vec<Node<'t>> = pl.named_children(&mut c).collect();
        let all_vars = !params.is_empty()
            && params.iter().all(|p| {
                p.kind() == "parameter_declaration"
                    && p.child_by_field_name("declarator").is_none()
                    && {
                        let t = self.text(*p).trim();
                        self.local_decls.contains_key(t) || self.decl_types.contains_key(t)
                    }
            });
        all_vars.then_some(params)
    }

    /// A class body's fields (with their full types) and whether it declares a destructor.
    fn record_info(&self, body: Node<'_>, bases: &[String]) -> (RecInfo, bool) {
        let mut info = RecInfo { bases: bases.to_vec(), ..RecInfo::default() };
        let mut has_dtor = false;
        let mut todo = vec![body];
        while let Some(list) = todo.pop() {
            let mut c = list.walk();
            for m in list.named_children(&mut c) {
                match m.kind() {
                    "function_definition" | "field_declaration" | "declaration" => {
                        if let Some(fd) = find_child_kind(m, "function_declarator").or_else(|| find_child_kind_or_self(m, "function_declarator")) {
                            if extract_declarator_name(fd, self.src).starts_with('~') {
                                has_dtor = true;
                                info.virtual_dtor = self.text(m).split_whitespace().any(|t| t == "virtual");
                            }
                            continue;
                        }
                        if m.kind() == "function_definition" || self.text(m).trim_start().starts_with("static ") {
                            continue;
                        }
                        let ty = m.child_by_field_name("type").map(|t| self.text(t)).unwrap_or("");
                        let mut dc = m.walk();
                        for d in m.children_by_field_name("declarator", &mut dc) {
                            let fname = extract_declarator_name(d, self.src);
                            if !fname.is_empty() {
                                info.fields.push((fname, self.declarator_type(ty, Some(d))));
                            }
                        }
                    }
                    "access_specifier" => {}
                    "preproc_ifdef" | "preproc_if" | "preproc_else" | "preproc_elif" | "declaration_list" => todo.push(m),
                    _ => {}
                }
            }
        }
        (info, has_dtor)
    }

    fn visit_record_member(&mut self, ch: Node<'_>, rec_nid: NodeId, rec_name: &str) {
        match ch.kind() {
            "function_definition" => {
                self.visit_function_def(ch, rec_nid);
            }
            "template_declaration" => {
                let mut tc = ch.walk();
                for sub in ch.named_children(&mut tc) {
                    self.visit_record_member(sub, rec_nid, rec_name);
                }
            }
            "field_declaration" | "declaration" => {
                let raw = self.text(ch);
                let is_method_decl = find_child_kind(ch, "function_declarator").is_some();
                if is_method_decl && !rec_name.is_empty() {
                    let mname = extract_declarator_name(ch, self.src);
                    if !mname.is_empty() && !mname.starts_with('~') {
                        let qual = format!("{}::{}", rec_name, mname);
                        let is_virtual = raw.contains("virtual ") || raw.contains("override");
                        let msym = self.b.intern(&qual);
                        let fty = ch
                            .child_by_field_name("type")
                            .map(|t| self.text(t))
                            .unwrap_or("");
                        let mtysym = if fty.is_empty() {
                            SymbolId::NONE
                        } else {
                            self.b.intern(fty)
                        };
                        let mnid = self.b.add_node(
                            NodeKind::MethodDecl,
                            NodeFlags::NONE,
                            msym,
                            mtysym,
                            self.span(ch),
                        );
                        self.b.add_edge(EdgeLayer::Ast, rec_nid, mnid);
                        let plist = find_child_kind(ch, "function_declarator").and_then(|f| f.child_by_field_name("parameters"));
                        let sig = self.emit_decl_params(mnid, plist);
                        self.register_overload(mnid, &qual, sig, false, false);
                        self.func_nodes.entry(qual.clone()).or_insert(mnid); self.func_overloads.entry(qual.clone()).or_default().push(mnid);
                        if is_virtual {
                            self.emit_vtable_bindings(rec_name, &mname, &qual, mnid.0);
                        }
                    }
                    return;
                }
                let fname = extract_declarator_name(ch, self.src);
                let fty = ch
                    .child_by_field_name("type")
                    .map(|t| self.text(t))
                    .unwrap_or("");
                if !fname.is_empty() {
                    let fsym = self.b.intern(&fname);
                    let ftysym = if fty.is_empty() {
                        SymbolId::NONE
                    } else {
                        self.b.intern(fty)
                    };
                    let fnid = self.b.add_node(
                        NodeKind::FieldDecl,
                        NodeFlags::NONE,
                        fsym,
                        ftysym,
                        self.span(ch),
                    );
                    self.b.add_edge(EdgeLayer::Ast, rec_nid, fnid);
                }
            }
            "struct_specifier" | "class_specifier" | "union_specifier" => {
                self.visit_record(ch, rec_nid);
            }
            _ => {}
        }
    }

    fn emit_vtable_bindings(&mut self, rec_name: &str, short_method: &str, qual_method: &str, node_id: u32) {
        let fsym = self.b.intern(short_method).0;
        let vsym = self.b.intern(qual_method).0;
        let tsym = self.b.intern(qual_method).0;
        self.b.add_init_binding(InitBinding {
            row_idx: 0,
            col_idx: -1,
            val_int: NO_INT_VAL,
            table_sym: tsym,
            field_sym: fsym,
            val_sym: vsym,
            node_id,
            is_func_ptr: 1,
            _pad: [0; 7],
        });
        // Walk base classes (direct + transitive via ProjectKnowledge)
        let mut bases_to_visit: Vec<String> = self.current_record_bases.clone();
        if bases_to_visit.is_empty() {
            if let Some(info) = self.knowledge.record_layouts.get(rec_name) {
                bases_to_visit.extend(info.base_classes.iter().cloned());
            }
        }
        let mut seen = FxHashSet::default();
        while let Some(base) = bases_to_visit.pop() {
            if base.is_empty() || base == rec_name || !seen.insert(base.clone()) {
                continue;
            }
            let base_key = if short_method.starts_with('~') {
                if !self.has_virtual_dtor(&base) {
                    continue;
                }
                self.b.intern(&format!("{}::~{}", base, short_type(&base))).0
            } else {
                self.b.intern(&format!("{}::{}", base, short_method)).0
            };
            self.b.add_init_binding(InitBinding {
                row_idx: 0,
                col_idx: -1,
                val_int: NO_INT_VAL,
                table_sym: base_key,
                field_sym: fsym,
                val_sym: vsym,
                node_id,
                is_func_ptr: 1,
                _pad: [0; 7],
            });
            bases_to_visit.extend(self.world().bases(&base));
        }
    }

    fn visit_function_def(&mut self, n: Node<'_>, parent: NodeId) {
        let decl = match n.child_by_field_name("declarator") {
            Some(d) => d,
            None => return,
        };
        let raw_fn_name = extract_declarator_name(decl, self.src);
        let is_in_record = self.current_record.as_deref().is_some_and(|r| !r.is_empty());
        let fn_name = if is_in_record && !raw_fn_name.is_empty() && !raw_fn_name.contains("::") {
            format!("{}::{}", self.current_record.as_deref().unwrap(), raw_fn_name)
        } else if !is_in_record && is_simple_ident(&raw_fn_name) && !self.namespace.is_empty() {
            format!("{}{}", self.namespace, raw_fn_name)
        } else {
            raw_fn_name.clone()
        };
        let ret_ty = n
            .child_by_field_name("type")
            .map(|t| self.text(t))
            .unwrap_or("");
        let raw_text = self.text(n);
        let mut flags = NodeFlags::IS_DEFINITION;
        let is_const_method = find_child_kind_or_self(decl, "function_declarator").is_some_and(|fd| {
            let mut cursor = fd.walk();
            let found = fd.named_children(&mut cursor)
                .any(|ch| ch.kind() == "type_qualifier" && self.text(ch) == "const");
            found
        });
        if is_const_method {
            flags |= NodeFlags::IS_CONST;
        }
        let is_static_fn = raw_text.trim_start().starts_with("static ");
        if is_static_fn {
            flags |= NodeFlags::IS_STATIC;
        }
        let param_arity = find_child_kind(decl, "parameter_list")
            .map(|pl| {
                let mut pc = pl.walk();
                pl.named_children(&mut pc)
                    .filter(|ch| ch.kind() == "parameter_declaration")
                    .count()
            })
            .unwrap_or(0);
        let scoped_fn = if is_static_fn || fn_name == "main" {
            format!("{}::{}", self.tu_name, fn_name)
        } else if fn_name.contains("::") {
            format!("{}#{}", fn_name, param_arity)
        } else {
            fn_name.clone()
        };
        let sym = if fn_name.is_empty() {
            SymbolId::NONE
        } else {
            self.b.intern(&fn_name)
        };
        let ty = if ret_ty.is_empty() {
            SymbolId::NONE
        } else {
            self.b.intern(ret_ty)
        };
        let fn_nid = self
            .b
            .add_node(NodeKind::FunctionDecl, flags, sym, ty, self.span(n));
        self.b.add_edge(EdgeLayer::Ast, parent, fn_nid);
        if !fn_name.is_empty() {
            self.func_nodes.entry(fn_name.clone()).or_insert(fn_nid); self.func_overloads.entry(fn_name.clone()).or_default().push(fn_nid);
            let scoped_sym = self.b.intern(&scoped_fn).0;
            // The USR names the overload: `Class::method(int,Widget*)`.
            let sig = self.param_list_sig(find_child_kind(decl, "parameter_list"));
            let usr_name = if is_static_fn || fn_name == "main" {
                format!("{}::{}", self.tu_name, fn_name)
            } else {
                fn_name.clone()
            };
            self.register_overload(fn_nid, &usr_name, sig, is_static_fn, true);
            if is_const_method {
                self.const_methods.insert(fn_nid.0);
            }
            let usr_key = self.fn_keys[&fn_nid.0].0.clone();
            let usr_sym = self.b.intern(&usr_key).0;
            let _ = param_arity;
            self.b.add_symbol_usr(SymbolUsrMeta {
                node_id: fn_nid.0,
                usr_sym,
                scoped_sym,
                is_static: if is_static_fn { 1 } else { 0 },
                _pad: [0; 3],
            });
            // Emit vtable bindings for virtual/override methods or out-of-line derived methods
            if let Some((cls, mth)) = fn_name.rsplit_once("::") {
                let is_virt_or_override = raw_text.contains("virtual ") || raw_text.contains("override");
                let has_base = !self.current_record_bases.is_empty()
                    || self.knowledge.record_layouts.get(cls).is_some_and(|r| !r.base_classes.is_empty());
                let bind = if mth.starts_with('~') {
                    self.has_virtual_dtor(cls)
                } else {
                    mth != cls && (is_virt_or_override || has_base)
                };
                if bind {
                    self.emit_vtable_bindings(cls, mth, &fn_name, fn_nid.0);
                }
            }
        }

        let saved_fn = self.current_fn;
        let saved_fn_name = std::mem::replace(&mut self.current_fn_name, scoped_fn);
        let saved_locals = std::mem::take(&mut self.local_decls);
        let saved_null = std::mem::take(&mut self.active_null_guards);
        let saved_impl = std::mem::take(&mut self.active_implications);
        let saved_bounds = std::mem::take(&mut self.active_bounds_guards);
        let saved_mul = std::mem::take(&mut self.active_mul_factors);
        self.current_fn = fn_nid.0;
        let owner = fn_name.rsplit_once("::")
            .filter(|(c, _)| self.current_record.is_some() || self.namespace.strip_suffix("::") != Some(*c));
        if let Some((cls, _)) = owner {
            self.var_types.insert("this".to_string(), cls.to_string());
        } else if let Some(ref cls) = self.current_record {
            if !cls.is_empty() {
                self.var_types.insert("this".to_string(), cls.clone());
            }
        }
        // Inside a method, the class's fields (and its bases') are in scope by their bare names.
        let method_class = owner.map(|(c, _)| short_type(c).to_string());
        let saved_decl_types = self.decl_types.clone();
        let saved_method_fields = std::mem::take(&mut self.method_fields);
        if let Some(cls) = method_class.as_deref().filter(|c| self.is_class(c)) {
            self.decl_types.insert("this".to_string(), format!("{}*", cls));
            let mut chain = vec![cls.to_string()];
            let mut seen = FxHashSet::default();
            let mut fields = Vec::new();
            while let Some(c) = chain.pop() {
                if !seen.insert(c.clone()) || seen.len() > 64 {
                    continue;
                }
                let w = self.world();
                fields.extend(w.fields(&c));
                chain.extend(w.bases(&c));
            }
            // The class's own fields win over its bases'.
            for (fname, fty) in fields.into_iter().rev() {
                self.method_fields.insert(fname.clone());
                self.var_types.insert(fname.clone(), clean_type_name(&fty));
                self.decl_types.insert(fname, fty);
            }
        }

        // Extract parameters
        if let Some(params) = find_child_kind(decl, "parameter_list") {
            let mut c = params.walk();
            for p in params.named_children(&mut c) {
                if matches!(p.kind(), "parameter_declaration" | "optional_parameter_declaration") {
                    let pname = p
                        .child_by_field_name("declarator")
                        .map(|d| extract_declarator_name(d, self.src))
                        .unwrap_or_default();
                    let pty = p
                        .child_by_field_name("type")
                        .map(|t| self.text(t))
                        .unwrap_or("");
                    let full_pty = self.declarator_type(pty, p.child_by_field_name("declarator"));
                    if !pname.is_empty() {
                        self.decl_types.insert(pname.clone(), full_pty.clone());
                        let psym = self.b.intern(&pname);
                        let ptysym = if full_pty.is_empty() {
                            SymbolId::NONE
                        } else {
                            self.b.intern(&full_pty)
                        };
                        let pnid = self.b.add_node(
                            NodeKind::ParamDecl,
                            NodeFlags::NONE,
                            psym,
                            ptysym,
                            self.span(p),
                        );
                        self.b.add_edge(EdgeLayer::Ast, fn_nid, pnid);
                        self.local_decls.insert(pname.clone(), pnid);
                        let mut cursor = p.walk();
                        if p.named_children(&mut cursor).any(|ch| ch.kind() == "type_qualifier" && self.text(ch) == "const") {
                            self.const_params.insert(pnid.0);
                        }
                        let scoped_param = format!("{}::{}", self.current_fn_name, pname);
                        let sp_sym = self.b.intern(&scoped_param).0;
                        self.b.add_symbol_usr(SymbolUsrMeta {
                            node_id: pnid.0,
                            usr_sym: sp_sym,
                            scoped_sym: sp_sym,
                            is_static: 0,
                            _pad: [0; 3],
                        });
                        if !pty.is_empty() {
                            self.var_types.insert(pname.clone(), clean_type_name(pty));
                            self.raw_var_types.insert(pname, pty.to_string());
                        }
                    }
                }
            }
        }

        // A constructor first constructs its bases and members, written in its initializer list or
        // not; a destructor destroys them after its body.
        let structor = method_class.as_deref().and_then(|cls| {
            let short = fn_name.rsplit("::").next().unwrap_or("");
            if short == cls {
                Some((cls.to_string(), true))
            } else if short.strip_prefix('~') == Some(cls) {
                Some((cls.to_string(), false))
            } else {
                None
            }
        });
        let mut entry = vec![fn_nid];
        if let Some((cls, true)) = &structor {
            entry = self.emit_member_construction(n, cls, fn_nid, entry);
        }
        if let Some(body) = n.child_by_field_name("body") {
            let exits = self.visit_stmt(body, fn_nid, &entry, None);
            if let Some((cls, false)) = &structor {
                let mut effects = Vec::new();
                self.member_dtor_effects(cls, 0, &mut effects);
                let end = Span { start_byte: self.span(body).start_byte + self.span(body).len.saturating_sub(1), len: 1, ..self.span(body) };
                let mut cur = exits;
                for e in effects {
                    let dnid = self.emit_named_call(&e, fn_nid, end, NodeFlags::IS_IMPLICIT);
                    self.connect_cfg(&cur, dnid);
                    cur = vec![dnid];
                }
            }
        }
        self.decl_types = saved_decl_types;
        self.method_fields = saved_method_fields;

        self.current_fn = saved_fn;
        self.current_fn_name = saved_fn_name;
        self.local_decls = saved_locals;
        self.active_null_guards = saved_null;
        self.active_implications = saved_impl;
        self.active_bounds_guards = saved_bounds;
        self.active_mul_factors = saved_mul;
    }

    fn visit_declaration(&mut self, n: Node<'_>, parent: NodeId, is_global: bool) -> Option<NodeId> {
        let ty_str = n
            .child_by_field_name("type")
            .map(|t| self.text(t))
            .unwrap_or("");
        let clean_ty = clean_type_name(ty_str);
        let raw = self.text(n);
        let mut flags = NodeFlags::NONE;
        if is_global {
            flags |= NodeFlags::IS_GLOBAL;
        }
        if raw.contains("static ") {
            flags |= NodeFlags::IS_STATIC;
        }
        if raw.contains("const ") {
            flags |= NodeFlags::IS_CONST;
        }

        let mut last_nid = None;
        let mut c = n.walk();
        for ch in n.named_children(&mut c) {
            if matches!(
                ch.kind(),
                "init_declarator"
                    | "identifier"
                    | "pointer_declarator"
                    | "array_declarator"
                    | "function_declarator"
            ) {
                let is_cpp_ctor_decl = !is_global
                    && ch.kind() == "function_declarator"
                    && (classify_raii_kind(ty_str) != 0
                        || self
                            .knowledge
                            .record_layouts
                            .get(&clean_ty)
                            .is_some_and(|r| r.has_dtor)
                        || (self.object_class(ty_str).is_some() && self.ctor_decl_args(ch).is_some()));
                if ch.kind() == "function_declarator" && !is_cpp_ctor_decl {
                    let mut fname = extract_declarator_name(ch, self.src);
                    if is_global && !self.namespace.is_empty() && is_simple_ident(&fname) {
                        fname.insert_str(0, &self.namespace);
                    }
                    if !fname.is_empty() {
                        let fsym = self.b.intern(&fname);
                        let ftysym = if ty_str.is_empty() {
                            SymbolId::NONE
                        } else {
                            self.b.intern(ty_str)
                        };
                        let fnid = self.b.add_node(
                            NodeKind::FunctionDecl,
                            flags,
                            fsym,
                            ftysym,
                            self.span(ch),
                        );
                        self.b.add_edge(EdgeLayer::Ast, parent, fnid);
                        let sig = self.emit_decl_params(fnid, ch.child_by_field_name("parameters"));
                        let is_static_decl = (flags & NodeFlags::IS_STATIC) != 0;
                        let usr_name = if is_static_decl { format!("{}::{}", self.tu_name, fname) } else { fname.clone() };
                        self.register_overload(fnid, &usr_name, sig, is_static_decl, false);
                        self.func_overloads.entry(fname.clone()).or_default().push(fnid); self.func_nodes.entry(fname).or_insert(fnid);
                        last_nid = Some(fnid);
                    }
                    continue;
                }

                let vname = extract_declarator_name(ch, self.src);
                if vname.is_empty() {
                    continue;
                }
                let vsym = self.b.intern(&vname);
                let is_ref_decl = find_child_kind_or_self(ch, "reference_declarator").is_some();
                let tysym = if ty_str.is_empty() {
                    SymbolId::NONE
                } else if is_ref_decl && !ty_str.contains('&') {
                    self.b.intern(&format!("{}&", ty_str))
                } else {
                    self.b.intern(ty_str)
                };
                let vnid = self
                    .b
                    .add_node(NodeKind::VarDecl, flags, vsym, tysym, self.span(ch));
                self.b.add_edge(EdgeLayer::Ast, parent, vnid);
                // A local object is constructed where it is declared.
                let full_ty = self.declarator_type(ty_str, Some(ch));
                self.decl_types.insert(vname.clone(), full_ty);
                let obj_class = if !is_global
                    && self.current_fn != u32::MAX
                    && !raw.contains("extern ")
                    && (declares_object(ch) || is_cpp_ctor_decl)
                {
                    self.object_class(ty_str)
                } else {
                    None
                };
                let mut ctor_handled = false;
                if let Some(cls) = obj_class.clone() {
                    let value = ch.child_by_field_name("value");
                    let args: Option<Vec<Node<'_>>> = match (ch.kind(), value) {
                        ("identifier", _) => Some(Vec::new()),
                        ("function_declarator", _) => self.ctor_decl_args(ch),
                        ("init_declarator", Some(v)) if v.kind() == "argument_list" => {
                            let mut vc = v.walk();
                            Some(v.named_children(&mut vc).collect())
                        }
                        ("init_declarator", Some(v)) if v.kind() == "initializer_list" && self.has_user_ctor(&cls) => {
                            let mut vc = v.walk();
                            Some(v.named_children(&mut vc).collect())
                        }
                        _ => None,
                    };
                    if let Some(args) = args {
                        let span = self.span(ch);
                        self.emit_construction(&cls, &args, vnid, span);
                        ctor_handled = true;
                    }
                }
                if is_global && (flags & NodeFlags::IS_CONST) == 0 {
                    self.global_vars.insert(vname.clone());
                } else {
                    self.local_decls.insert(vname.clone(), vnid);
                }
                let is_static_var = (flags & NodeFlags::IS_STATIC) != 0;
                let scoped_var = if !is_global && !self.current_fn_name.is_empty() {
                    format!("{}::{}", self.current_fn_name, vname)
                } else if is_static_var {
                    format!("{}::{}", self.tu_name, vname)
                } else {
                    vname.clone()
                };
                let sv_sym = self.b.intern(&scoped_var).0;
                self.b.add_symbol_usr(SymbolUsrMeta {
                    node_id: vnid.0,
                    usr_sym: sv_sym,
                    scoped_sym: sv_sym,
                    is_static: if is_static_var { 1 } else { 0 },
                    _pad: [0; 3],
                });
                if !is_global && !self.raii_scopes.is_empty() {
                    let rk = classify_raii_kind(ty_str);
                    let owned = if is_ref_decl { self.bound_temporary(ch) } else { obj_class };
                    let obj_dtor = rk == 0
                        && !raw.contains("static ")
                        && owned.as_ref().is_some_and(|c| {
                            let mut e = Vec::new();
                            self.dtor_effects(c, 0, &mut e);
                            !e.is_empty()
                        });
                    let has_dtor = rk != 0 || obj_dtor;
                    if has_dtor {
                        let mut lock_sym_opt: Option<u32> = None;
                        if rk == 2 {
                            let decl_txt = self.text(ch);
                            let is_scoped_lock = ty_str.contains("scoped_lock");
                            let is_deferred = decl_txt.contains("defer_lock");
                            if let Some(lp) = decl_txt.find('(') {
                                if let Some(rp) = decl_txt[lp + 1..].find(')') {
                                    let raw_args = &decl_txt[lp + 1..lp + 1 + rp];
                                    let api_sym_id = if is_scoped_lock {
                                        self.b.intern("std::scoped_lock").0
                                    } else {
                                        tysym.0
                                    };
                                    for arg in raw_args.split(',') {
                                        let inner = arg.trim().trim_start_matches('&').trim();
                                        if inner.is_empty()
                                            || inner.contains("defer_lock")
                                            || inner.contains("adopt_lock")
                                            || inner.contains("try_to_lock")
                                        {
                                            continue;
                                        }
                                        let lsym = self.b.intern(inner).0;
                                        if lock_sym_opt.is_none() {
                                            lock_sym_opt = Some(lsym);
                                            self.raii_lock_vars.insert(vname.clone(), inner.to_string());
                                        }
                                        if !is_deferred {
                                            let seq = self.lock_seq;
                                            self.lock_seq += 1;
                                            self.b.add_lock_event(LockEventMeta {
                                                node_id: vnid.0,
                                                enclosing_fn: self.current_fn,
                                                lock_sym: lsym,
                                                api_sym: api_sym_id,
                                                seq_order: seq,
                                                is_unlock: 0,
                                                _pad: [0; 3],
                                            });
                                        }
                                        if !is_scoped_lock {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        let scope_ty = if rk == 0 { owned.unwrap_or_default() } else { clean_ty.clone() };
                        if let Some(scope) = self.raii_scopes.last_mut() {
                            scope.push((vsym.0, tysym.0, rk, scope_ty, lock_sym_opt));
                        }
                    }
                }
                if !clean_ty.is_empty() {
                    self.var_types.insert(vname.clone(), clean_ty.clone());
                    self.raw_var_types.insert(vname.clone(), ty_str.to_string());
                    if matches!(clean_ty.as_str(), "thread" | "jthread")
                        || ty_str.contains("std::thread")
                        || ty_str.contains("std::jthread")
                    {
                        let decl_txt = self.text(ch);
                        if let Some(lp) = decl_txt.find('(') {
                            if let Some(rp) = decl_txt[lp + 1..].find(')') {
                                let cb = decl_txt[lp + 1..lp + 1 + rp]
                                    .split(',')
                                    .next()
                                    .unwrap_or("")
                                    .trim()
                                    .trim_start_matches('&')
                                    .trim();
                                if !cb.is_empty() && !cb.starts_with('[') {
                                    let th_sym = self.b.intern("std::thread").0;
                                    let cb_sym = self.b.intern(cb).0;
                                    self.b.add_call_site(CallSiteMeta {
                                        arg0_int: NO_INT_VAL,
                                        arg1_int: NO_INT_VAL,
                                        arg2_int: NO_INT_VAL,
                                        call_node: vnid.0,
                                        enclosing_fn: self.current_fn,
                                        callee_sym: th_sym,
                                        arg0_sym: cb_sym,
                                        arg1_sym: u32::MAX,
                                        arg2_sym: u32::MAX,
                                        is_indirect: 0,
                                        _pad: [0; 7],
                                    });
                                }
                            }
                        }
                    }
                }

                // Fixed array size detection (`char buf[8]`)
                if let Some(arr_decl) = find_child_kind_or_self(ch, "array_declarator") {
                    if let Some(sz_node) = arr_decl.child_by_field_name("size") {
                        if let Some(cnt) = self.knowledge.eval_const(self.text(sz_node)) {
                            let elem_sz = estimate_type_size(&clean_ty, self.knowledge);
                            self.b.add_guard_meta(GuardMeta {
                                const_val: cnt * elem_sz,
                                node_id: vnid.0,
                                enclosing_fn: self.current_fn,
                                var_sym: vsym.0,
                                aux_sym: u32::MAX,
                                kind: 5,
                                is_guarded: 0,
                                _pad: [0; 6],
                            });
                        }
                    }
                }

                // Uninitialized local primitive scalar/pointer declaration (CWE-457-UNINIT-VAR)
                if !is_global
                    && self.current_fn != u32::MAX
                    && matches!(ch.kind(), "identifier" | "pointer_declarator")
                    && !raw.contains("static ")
                    && !raw.contains("extern ")
                    && !raw.contains('&')
                    && !raw.contains('[')
                {
                    let is_template_or_container = ty_str.contains('<') || ty_str.contains('>');
                    let is_primitive = ch.kind() == "pointer_declarator"
                        || (!is_template_or_container && (matches!(
                            clean_ty.as_str(),
                            "int"
                                | "long"
                                | "short"
                                | "char"
                                | "float"
                                | "double"
                                | "bool"
                                | "size_t"
                                | "ssize_t"
                                | "ptrdiff_t"
                                | "int8_t"
                                | "int16_t"
                                | "int32_t"
                                | "int64_t"
                                | "uint8_t"
                                | "uint16_t"
                                | "uint32_t"
                                | "uint64_t"
                        )
                        || ty_str.contains("unsigned")
                        || ty_str.contains("signed")));
                    if is_primitive && !vname.is_empty() {
                        self.uninit_locals.insert(vname.clone());
                        self.b.add_guard_meta(GuardMeta {
                            const_val: 0,
                            node_id: vnid.0,
                            enclosing_fn: self.current_fn,
                            var_sym: vsym.0,
                            aux_sym: u32::MAX,
                            kind: 13,
                            is_guarded: 0,
                            _pad: [0; 6],
                        });
                    }
                }
                if ch.kind() == "init_declarator" {
                    if let Some(val) = ch.child_by_field_name("value").filter(|_| !ctor_handled) {
                        if val.kind() == "initializer_list" {
                            self.extract_init_list(vsym.0, vnid.0, &clean_ty, val, -1, -1, 0);
                        } else {
                            let vtxt = self.text(val).trim();
                            if clean_ty == "auto" {
                                if let Some(inferred) = resolve_expr_type(vtxt, &self.var_types, self.knowledge) {
                                    self.var_types.insert(vname.clone(), inferred.clone());
                                    self.raw_var_types.insert(vname.clone(), inferred);
                                }
                            }
                            let is_weak_lock = (vtxt.ends_with(".lock()") || vtxt.ends_with("->lock()")) && {
                                let recv = vtxt
                                    .strip_suffix(".lock()")
                                    .or_else(|| vtxt.strip_suffix("->lock()"))
                                    .unwrap_or("")
                                    .trim();
                                self.raw_var_types
                                    .get(recv)
                                    .is_some_and(|ty| ty.contains("weak_ptr"))
                            };
                            let cpp_alloc_tag: Option<&str> = if Self::has_std_alloc_call(vtxt) {
                                Some("heap@")
                            } else if is_weak_lock {
                                Some("heap@weak_lock:")
                            } else if vtxt.contains("dynamic_cast<")
                                && vtxt
                                    .split_once("dynamic_cast<")
                                    .and_then(|(_, rest)| rest.split_once('>'))
                                    .is_some_and(|(ty_arg, _)| ty_arg.contains('*'))
                            {
                                Some("heap@dyncast:")
                            } else if val.kind() == "new_expression"
                                || vtxt.starts_with("new ")
                                || vtxt.starts_with("::new ")
                            {
                                let decl_full = ch.parent().map(|p| self.text(p)).unwrap_or_else(|| self.text(ch));
                                let after_new = decl_full.split("new ").nth(1).unwrap_or(vtxt);
                                let v_no_nt = vtxt
                                    .replace("(std::nothrow)", "")
                                    .replace("(::std::nothrow)", "")
                                    .replace("(nothrow)", "");
                                let an_no_nt = after_new
                                    .replace("(std::nothrow)", "")
                                    .replace("(::std::nothrow)", "")
                                    .replace("(nothrow)", "");
                                let is_arr = (v_no_nt.contains('[')
                                    && !v_no_nt.split('[').next().unwrap_or("").contains('('))
                                    || (an_no_nt.contains('[')
                                        && !an_no_nt.split('[').next().unwrap_or("").contains('('))
                                    || decl_full.contains("*[");
                                if vtxt.contains("nothrow") {
                                    Some(if is_arr { "heap_arr_null@" } else { "heap_new_null@" })
                                } else if is_arr {
                                    Some("heap_arr@")
                                } else {
                                    Some("heap_new@")
                                }
                            } else {
                                None
                            };
                            // Explicit NULL/nullptr pointer initialization for Disjunctive Path-Splitting Symbolic Engine
                            if !is_global
                                && self.current_fn != u32::MAX
                                && matches!(vtxt, "NULL" | "nullptr")
                                && (raw.contains('*') || ty_str.contains("ptr"))
                            {
                                let nsym = self.b.intern("NULL").0;
                                self.b.add_guard_meta(GuardMeta {
                                    const_val: 0,
                                    node_id: vnid.0,
                                    enclosing_fn: self.current_fn,
                                    var_sym: vsym.0,
                                    aux_sym: nsym,
                                    kind: 7,
                                    is_guarded: 0,
                                    _pad: [0; 6],
                                });
                            }
                            // Modern C++ Lifetime: std::string_view / std::span bound to a temporary object (CWE-416-DANGLING-VIEW)
                            if !is_global
                                && self.current_fn != u32::MAX
                                && !ty_str.contains("vector<")
                                && !ty_str.contains("list<")
                                && !ty_str.contains("deque<")
                                && (matches!(clean_ty.as_str(), "string_view" | "wstring_view" | "u8string_view" | "span")
                                    || ty_str.starts_with("std::string_view")
                                    || ty_str.starts_with("const std::string_view")
                                    || ty_str.starts_with("std::span")
                                    || ty_str.starts_with("const std::span"))
                            {
                                let is_explicit_temp = vtxt.starts_with("std::string(")
                                    || vtxt.starts_with("std::string{")
                                    || vtxt.starts_with("string(")
                                    || vtxt.starts_with("std::vector<");
                                let is_value_ret_call = !is_explicit_temp
                                    && val.kind() == "call_expression"
                                    && !vtxt.starts_with('"')
                                    && vtxt.split_once('(').is_some_and(|(callee_raw, _)| {
                                        let c = callee_raw.trim().rsplit("::").next().unwrap_or("");
                                        self.knowledge.func_return_types.get(c).is_some_and(|rt| {
                                            !rt.contains('&')
                                                && !rt.contains('*')
                                                && !rt.contains("string_view")
                                                && !rt.contains("span")
                                                && (rt.contains("string") || rt.contains("vector"))
                                        })
                                    });
                                if is_explicit_temp || is_value_ret_call {
                                    let asym = self.b.intern(vtxt).0;
                                    self.b.add_guard_meta(GuardMeta {
                                        const_val: 0,
                                        node_id: vnid.0,
                                        enclosing_fn: self.current_fn,
                                        var_sym: vsym.0,
                                        aux_sym: asym,
                                        kind: 12,
                                        is_guarded: 0,
                                        _pad: [0; 6],
                                    });
                                }
                            }
                            // Modern C++ Lifetime: STL container iterator / reference bind (kind=10)
                            if !is_global && self.current_fn != u32::MAX {
                                let is_ref_decl = raw.contains('&') && !raw.contains("&&");
                                let bound_container: Option<&str> = if let Some((recv, meth)) = vtxt.split_once('.') {
                                    let recv_t = recv.trim();
                                    let meth_t = meth.trim();
                                    let is_iter_call = meth_t.starts_with("begin(")
                                        || meth_t.starts_with("cbegin(")
                                        || meth_t.starts_with("rbegin(")
                                        || meth_t.starts_with("find(")
                                        || (is_ref_decl && (meth_t.starts_with("front(") || meth_t.starts_with("back(") || meth_t.starts_with("at(")));
                                    if is_iter_call && is_simple_ident(recv_t) {
                                        Some(recv_t)
                                    } else {
                                        None
                                    }
                                } else if is_ref_decl {
                                    vtxt.split_once('[').map(|(b, _)| b.trim()).filter(|b| is_simple_ident(b))
                                } else {
                                    None
                                };
                                if let Some(cname) = bound_container {
                                    let is_stl_seq = self.raw_var_types.get(cname).is_some_and(|ty| {
                                        ty.contains("vector")
                                            || ty.contains("deque")
                                            || ty.contains("unordered_map")
                                            || ty.contains("unordered_set")
                                            || ty.contains("string")
                                    });
                                    if is_stl_seq {
                                        let csym = self.b.intern(cname).0;
                                        self.b.add_guard_meta(GuardMeta {
                                            const_val: if is_ref_decl { 1 } else { 0 },
                                            node_id: vnid.0,
                                            enclosing_fn: self.current_fn,
                                            var_sym: vsym.0,
                                            aux_sym: csym,
                                            kind: 10,
                                            is_guarded: 0,
                                            _pad: [0; 6],
                                        });
                                    }
                                }
                            }
                            // Linear scalar copy equality (`int d = n;`) for Zone/Z3 correlated-branch reasoning
                            if cpp_alloc_tag.is_none()
                                && self.current_fn != u32::MAX
                                && !vtxt.is_empty()
                                && vtxt != vname
                                && !matches!(vtxt, "NULL" | "nullptr" | "true" | "false")
                                && vtxt.bytes().next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
                                && vtxt.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            {
                                let rsym = self.b.intern(vtxt).0;
                                let anchor = vnid.0;
                                self.b.add_path_cond(PathCondMeta {
                                    const_val: 0,
                                    branch_node: anchor,
                                    target_node: anchor,
                                    enclosing_fn: self.current_fn,
                                    lhs_sym: vsym.0,
                                    rhs_sym: rsym,
                                    op: 4, // Eq: vname == vtxt
                                    is_true_branch: 1,
                                    _pad: [0; 2],
                                });
                            }
                            if let Some(tag) = cpp_alloc_tag {
                                let new_cls = if tag == "heap_new@" {
                                    vtxt.split("new ")
                                        .nth(1)
                                        .unwrap_or("")
                                        .trim_start_matches("const ")
                                        .trim_start_matches("struct ")
                                        .trim_start_matches("class ")
                                        .split(|c: char| matches!(c, '(' | '{' | '[' | '<' | ' ' | ';' | '*'))
                                        .next()
                                        .unwrap_or("")
                                        .trim()
                                } else {
                                    ""
                                };
                                let hsym = if !new_cls.is_empty() {
                                    self.b.intern(&format!("{}{}:{}:{}", tag, new_cls, self.tu_file_id, vnid.0))
                                } else {
                                    self.b.intern(&format!("{}{}:{}", tag, self.tu_file_id, vnid.0))
                                };
                                self.b.add_ptr_constraint(PtrConstraint {
                                    node_id: vnid.0,
                                    enclosing_fn: self.current_fn,
                                    lhs_sym: vsym.0,
                                    rhs_sym: hsym.0,
                                    field_sym: u32::MAX,
                                    kind: 4,
                                    _pad: [0; 3],
                                });
                            } else {
                                self.emit_ptr_assign_constraints(vnid.0, &vname, vtxt);
                            }
                            if let Some(init_nid) = self.visit_expr(val, vnid, false) {
                                self.b.add_edge(EdgeLayer::DataFlow, init_nid, vnid);
                            }
                            let is_nonzero_init = self.active_null_guards.contains(vtxt)
                                || self.is_known_nonzero_expr(vtxt);
                            if is_nonzero_init {
                                self.active_null_guards.insert(vname.clone());
                            }
                            if val.kind() == "binary_expression"
                                && val.child_by_field_name("operator").map(|o| self.text(o).trim()) == Some("*")
                            {
                                let f1 = val.child_by_field_name("left").map(|n| self.text(n).trim().to_string()).unwrap_or_default();
                                let f2 = val.child_by_field_name("right").map(|n| self.text(n).trim().to_string()).unwrap_or_default();
                                let facs: Vec<String> = [f1, f2].into_iter().filter(|s| !s.is_empty()).collect();
                                if !facs.is_empty() {
                                    self.active_mul_factors.insert(vname.clone(), facs);
                                }
                            } else {
                                self.active_mul_factors.remove(&vname);
                            }
                        }
                    }
                }
                last_nid = Some(vnid);
            }
        }
        last_nid
    }

    fn strip_fn_ptr_deref(mut s: &str) -> &str {
        loop {
            s = s.trim();
            while s.starts_with('(') && s.ends_with(')') && s.len() >= 2 {
                let inner = &s[1..s.len() - 1];
                let mut depth = 0i32;
                let mut ok = true;
                for ch in inner.chars() {
                    if ch == '(' {
                        depth += 1;
                    } else if ch == ')' {
                        depth -= 1;
                        if depth < 0 {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && depth == 0 {
                    s = inner.trim();
                } else {
                    break;
                }
            }
            if let Some(rest) = s.strip_prefix('*') {
                s = rest.trim();
                continue;
            }
            break;
        }
        s.trim()
    }

    fn has_std_alloc_call(expr: &str) -> bool {
        let rb = expr.as_bytes();
        ["malloc(", "calloc(", "realloc("].iter().any(|pat| {
            let mut st_idx = 0;
            while let Some(pos) = expr[st_idx..].find(pat) {
                let abs = st_idx + pos;
                let prev_ok = abs == 0
                    || !(rb[abs - 1].is_ascii_alphanumeric()
                        || rb[abs - 1] == b'_'
                        || rb[abs - 1] == b'.'
                        || rb[abs - 1] == b'>');
                if prev_ok {
                    return true;
                }
                st_idx = abs + 1;
            }
            false
        })
    }

    fn is_simple_c_ident(s: &str) -> bool {
        let mut chars = s.chars();
        let Some(first) = chars.next() else {
            return false;
        };
        (first.is_ascii_alphabetic() || first == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    }

    fn strip_init_fn_expr(mut s: &str) -> &str {
        loop {
            s = s.trim();
            if let Some(rest) = s.strip_prefix('&') {
                s = rest;
                continue;
            }
            if s.starts_with('(') {
                let mut depth = 0i32;
                let mut close_idx = None;
                for (i, ch) in s.char_indices() {
                    match ch {
                        '(' => depth += 1,
                        ')' => {
                            depth -= 1;
                            if depth == 0 {
                                close_idx = Some(i);
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(ci) = close_idx {
                    let after = s[ci + 1..].trim();
                    if !after.is_empty() {
                        s = after;
                        continue;
                    }
                    if s.ends_with(')') {
                        s = &s[1..ci];
                        continue;
                    }
                }
            }
            break;
        }
        s.trim()
    }

    fn extract_init_list(
        &mut self,
        table_sym: u32,
        var_node: u32,
        struct_ty: &str,
        ile: Node<'_>,
        row_idx: i64,
        col_idx: i64,
        depth: usize,
    ) {
        if depth > 8 {
            return;
        }
        let mut c = ile.walk();
        for (i, ch) in ile.named_children(&mut c).enumerate() {
            if ch.kind() == "initializer_list" {
                if row_idx < 0 {
                    self.extract_init_list(table_sym, var_node, struct_ty, ch, i as i64, -1, depth + 1);
                } else {
                    self.extract_init_list(table_sym, var_node, struct_ty, ch, row_idx, i as i64, depth + 1);
                }
                continue;
            }
            let (field_name, val_node) = if ch.kind() == "initializer_pair" {
                let raw_desig = ch.child_by_field_name("designator").map(|d| self.text(d).trim().to_string()).unwrap_or_default();
                let v = ch.child_by_field_name("value").unwrap_or(ch);
                // Handle nested initializer_list inside designated initializer (`[STATE_IDLE] = { ... }` or `.ops = { ... }`)
                if v.kind() == "initializer_list" {
                    let is_subscript = raw_desig.starts_with('[') && raw_desig.ends_with(']');
                    let clean_desig = raw_desig.trim_matches(|c| c == '[' || c == ']' || c == '.' || c == ' ');
                    let desig_idx = self.knowledge.eval_const(clean_desig).unwrap_or(i as i64);
                    if is_subscript {
                        let (nr, nc) = if row_idx < 0 { (desig_idx, -1) } else { (row_idx, desig_idx) };
                        // Emit designator symbol hint so 2D/designated STM tables preserve enum names
                        if !clean_desig.is_empty() && Self::is_simple_c_ident(clean_desig) {
                            let hint_field = if row_idx < 0 { "__row_sym" } else { "__col_sym" };
                            let fsym = self.b.intern(hint_field).0;
                            let vsym = self.b.intern(clean_desig).0;
                            self.b.add_init_binding(InitBinding {
                                row_idx: nr,
                                col_idx: nc,
                                val_int: self.knowledge.eval_const(clean_desig).unwrap_or(NO_INT_VAL),
                                table_sym,
                                field_sym: fsym,
                                val_sym: vsym,
                                node_id: var_node,
                                is_func_ptr: 0,
                                _pad: [0; 7],
                            });
                        }
                        self.extract_init_list(table_sym, var_node, struct_ty, v, nr, nc, depth + 1);
                    } else {
                        self.extract_init_list(table_sym, var_node, struct_ty, v, row_idx, col_idx, depth + 1);
                    }
                    continue;
                }
                let desig = raw_desig.trim_start_matches('.').to_string();
                (desig, v)
            } else {
                let resolved_ty = self.knowledge.resolve_typedef(struct_ty);
                let pos_field = self
                    .knowledge
                    .struct_fields
                    .get(struct_ty)
                    .or_else(|| self.knowledge.struct_fields.get(&resolved_ty))
                    .and_then(|fs| fs.get(i))
                    .cloned()
                    .or_else(|| {
                        self.knowledge
                            .record_layouts
                            .get(struct_ty)
                            .or_else(|| self.knowledge.record_layouts.get(&resolved_ty))
                            .and_then(|r| r.fields.get(i))
                            .map(|f| f.name.clone())
                    })
                    .unwrap_or_default();
                (pos_field, ch)
            };

            let raw_cand = Self::strip_init_fn_expr(self.text(val_node));
            let mut resolved_buf = raw_cand.to_string();
            if Self::is_simple_c_ident(raw_cand) {
                let mut cur = raw_cand.to_string();
                let mut seen: Vec<String> = Vec::with_capacity(8);
                for _step in 0..8 {
                    if let Some(exp) = self.knowledge.macros.get(&cur) {
                        let next = Self::strip_init_fn_expr(exp);
                        if !Self::is_simple_c_ident(next) || next == cur || seen.iter().any(|s| s == next) {
                            break;
                        }
                        seen.push(cur);
                        cur = next.to_string();
                    } else {
                        break;
                    }
                }
                resolved_buf = cur;
            }
            let raw_val = resolved_buf.as_str();
            let int_val = self.knowledge.eval_const(raw_val).unwrap_or(NO_INT_VAL);
            let is_std_fn = matches!(
                raw_val,
                "malloc"
                    | "calloc"
                    | "realloc"
                    | "free"
                    | "memcpy"
                    | "memmove"
                    | "memset"
                    | "strcmp"
                    | "strncmp"
                    | "strlen"
                    | "qsort"
                    | "bsearch"
            );
            let is_fn = self.knowledge.known_funcs.contains(raw_val)
                || self.func_nodes.contains_key(raw_val)
                || is_std_fn;

            if is_fn || !raw_val.is_empty() || int_val != NO_INT_VAL {
                let fsym = if field_name.is_empty() {
                    u32::MAX
                } else {
                    self.b.intern(&field_name).0
                };
                let vsym = if raw_val.is_empty() {
                    u32::MAX
                } else {
                    self.b.intern(raw_val).0
                };
                let r = if row_idx >= 0 { row_idx } else { i as i64 };
                self.b.add_init_binding(InitBinding {
                    row_idx: r,
                    col_idx,
                    val_int: int_val,
                    table_sym,
                    field_sym: fsym,
                    val_sym: vsym,
                    node_id: var_node,
                    is_func_ptr: if is_fn { 1 } else { 0 },
                    _pad: [0; 7],
                });
                if is_fn && !field_name.is_empty() && !struct_ty.is_empty() {
                    let canon = self.b.intern(&format!("{}::{}", struct_ty, field_name)).0;
                    self.b.add_init_binding(InitBinding {
                        row_idx: r,
                        col_idx,
                        val_int: int_val,
                        table_sym: canon,
                        field_sym: fsym,
                        val_sym: vsym,
                        node_id: var_node,
                        is_func_ptr: 1,
                        _pad: [0; 7],
                    });
                }
            }
        }
    }

    fn visit_stmt(
        &mut self,
        st: Node<'_>,
        parent: NodeId,
        prev_cfg: &[NodeId],
        cdg_ctrl: Option<NodeId>,
    ) -> Vec<NodeId> {
        if self.current_fn != u32::MAX && st.kind() != "compound_statement" {
            let st_txt = self.text(st);
            if let Some(first_line) = st_txt.lines().next() {
                let fl = first_line.to_ascii_lowercase();
                let fl_trim = fl.trim_start();
                if fl_trim.starts_with("__asm") || fl_trim.starts_with("asm(") || fl_trim.starts_with("asm (") || fl_trim.starts_with("asm volatile") {
                    self.uninit_locals.clear();
                }
                if (fl.contains("foreach(") || fl.contains("foreach (") || fl.contains("for_each(") || fl.contains("for_each_"))
                    && first_line.contains('(')
                {
                    if let Some(lp) = first_line.find('(') {
                        let rest = &first_line[lp + 1..];
                        let inside = rest.split(')').next().unwrap_or(rest);
                        for arg in inside.split(',') {
                            let a = arg.trim();
                            if !a.is_empty() && a.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                                self.uninit_locals.remove(a);
                                if self.current_fn != u32::MAX {
                                    let asym = self.b.intern(a).0;
                                    let target_nid = prev_cfg.first().copied().unwrap_or(parent).0;
                                    self.b.add_guard_meta(GuardMeta {
                                        const_val: 3,
                                        node_id: target_nid,
                                        enclosing_fn: self.current_fn,
                                        var_sym: asym,
                                        aux_sym: u32::MAX,
                                        kind: 7,
                                        is_guarded: 0,
                                        _pad: [0; 6],
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
        match st.kind() {
            "gnu_asm_expression" | "asm_statement" => {
                self.uninit_locals.clear();
                return prev_cfg.to_vec();
            }
            "ERROR" => {
                let etxt = self.text(st);
                let elower = etxt.to_ascii_lowercase();
                if (elower.contains("foreach") || elower.contains("for_each")) && !self.uninit_locals.is_empty() {
                    let to_rm: Vec<String> = self
                        .uninit_locals
                        .iter()
                        .filter(|v| etxt.contains(v.as_str()))
                        .cloned()
                        .collect();
                    for v in to_rm {
                        self.uninit_locals.remove(&v);
                    }
                }
                let mut cur = prev_cfg.to_vec();
                let mut c = st.walk();
                for ch in st.named_children(&mut c) {
                    cur = self.visit_stmt(ch, parent, &cur, cdg_ctrl);
                }
                return cur;
            }
            "compound_statement" => {
                let nid = self.b.add_node(
                    NodeKind::BlockStmt,
                    NodeFlags::NONE,
                    SymbolId::NONE,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                if let Some(c) = cdg_ctrl {
                    self.b.add_edge(EdgeLayer::Cdg, c, nid);
                }
                self.raii_scopes.push(Vec::new());
                let saved_null = self.active_null_guards.clone();
                let saved_bounds = self.active_bounds_guards.clone();
                let mut cur = vec![nid];
                let mut c = st.walk();
                for ch in st.named_children(&mut c) {
                    cur = self.visit_stmt(ch, nid, &cur, cdg_ctrl);
                }
                if let Some(scope_vars) = self.raii_scopes.pop() {
                    if !cur.is_empty() {
                        let exit_span = self.span(st);
                        for (vsym, tysym, rk, cty, lock_sym_opt) in scope_vars.into_iter().rev() {
                            let exit_nid = *cur.last().unwrap();
                            self.b.add_raii_dtor(RaiiDtorMeta {
                                node_id: exit_nid.0,
                                enclosing_fn: self.current_fn,
                                var_sym: vsym,
                                type_sym: tysym,
                                dtor_kind: rk,
                                _pad: [0; 7],
                            });
                            if rk == 2 {
                                if let Some(lsym) = lock_sym_opt {
                                    let seq = self.lock_seq;
                                    self.lock_seq += 1;
                                    self.b.add_lock_event(LockEventMeta {
                                        node_id: exit_nid.0,
                                        enclosing_fn: self.current_fn,
                                        lock_sym: lsym,
                                        api_sym: tysym,
                                        seq_order: seq,
                                        is_unlock: 1,
                                        _pad: [0; 3],
                                    });
                                }
                            } else if rk == 0 && !cty.is_empty() {
                                let end = Span { start_byte: exit_span.start_byte + exit_span.len.saturating_sub(1), len: 1, ..exit_span };
                                cur = self.emit_destruction(&cty, nid, &cur, end);
                            }
                        }
                    }
                }
                let _ = (saved_null, saved_bounds);
                cur
            }
            "if_statement" => {
                let nid = self.b.add_node(
                    NodeKind::IfStmt,
                    NodeFlags::NONE,
                    SymbolId::NONE,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                if let Some(c) = cdg_ctrl {
                    self.b.add_edge(EdgeLayer::Cdg, c, nid);
                }
                let mut then_null = Vec::new();
                let mut else_null = Vec::new();
                let cond_opt = st.child_by_field_name("condition");
                if let Some(cond) = cond_opt {
                    self.extract_fuzzy_guards(cond, nid.0, &mut then_null, &mut else_null);
                    self.visit_expr(cond, nid, false);
                }
                let base_null = self.active_null_guards.clone();
                for g in &then_null {
                    if let Some(implied) = self.active_implications.get(g).cloned() {
                        for iv in implied {
                            self.active_null_guards.insert(iv);
                        }
                    }
                    self.active_null_guards.insert(g.clone());
                }
                for g in &else_null {
                    let neg_k = format!("!{}", g);
                    if let Some(implied) = self.active_implications.get(&neg_k).cloned() {
                        for iv in implied {
                            self.active_null_guards.insert(iv);
                        }
                    }
                }
                let then_node = st.child_by_field_name("consequence");
                let nodes_before_then = self.b.num_nodes();
                let then_exits = then_node
                    .map(|t| self.visit_stmt(t, nid, &[nid], Some(nid)))
                    .unwrap_or_else(|| vec![nid]);
                let then_target = if then_node.is_some() && self.b.num_nodes() > nodes_before_then {
                    nodes_before_then as u32
                } else {
                    nid.0
                };
                let then_exited = then_exits.is_empty();
                let then_out_guards = self.active_null_guards.clone();

                self.active_null_guards = base_null.clone();
                for g in &else_null {
                    self.active_null_guards.insert(g.clone());
                }
                let else_node = st.child_by_field_name("alternative");
                let nodes_before_else = self.b.num_nodes();
                let else_exits = else_node
                    .map(|e| self.visit_stmt(e, nid, &[nid], Some(nid)))
                    .unwrap_or_else(|| vec![nid]);
                let else_target = if else_node.is_some() && self.b.num_nodes() > nodes_before_else {
                    nodes_before_else as u32
                } else {
                    nid.0
                };
                let else_exited = else_node.is_some() && else_exits.is_empty();
                if let Some(cond) = cond_opt {
                    let then_has_work = then_node.is_some_and(|t| {
                        let txt = self.text(t).trim().trim_matches(|c| c == '{' || c == '}').trim();
                        if let Some(rest) = txt.strip_prefix("return") {
                            let val = rest.trim().trim_end_matches(';').trim();
                            // Bare `return;`, `return 0;`, `return -1;`, `return NULL;` has no body ops needing `then` cond
                            !val.is_empty()
                                && !matches!(val, "0" | "1" | "-1" | "NULL" | "nullptr" | "false" | "true")
                                && val.parse::<i64>().is_err()
                        } else {
                            true
                        }
                    });
                    if then_target != nid.0 && (!then_exited || then_has_work) {
                        self.emit_fuzzy_path_conds(cond, nid.0, then_target, true);
                    }
                    if then_exited && else_node.is_none() {
                        // Early-exit `if (cond) return;`: fallthrough path takes `!cond`
                        self.emit_fuzzy_path_conds(cond, nid.0, nid.0, false);
                    } else if else_node.is_some() && else_target != nid.0 {
                        self.emit_fuzzy_path_conds(cond, nid.0, else_target, false);
                    }
                }
                let else_out_guards = self.active_null_guards.clone();

                if then_exited && !else_exited {
                    self.active_null_guards = else_out_guards;
                    if else_node.is_none() {
                        if let Some(cond) = cond_opt {
                            let ctxt = self.text(cond).trim().trim_matches('(').trim_matches(')').trim();
                            if !ctxt.contains("&&") && !ctxt.contains("||") {
                                if let Some((l, r)) = ctxt.split_once("==") {
                                    let (l, r) = (l.trim(), r.trim());
                                    if !l.is_empty() && !r.is_empty()
                                        && !matches!(l, "0" | "NULL" | "nullptr")
                                        && !matches!(r, "0" | "NULL" | "nullptr")
                                        && is_simple_ident(l) && is_simple_ident(r)
                                    {
                                        self.active_implications.entry(format!("!{}", l)).or_default().push(r.to_string());
                                        self.active_implications.entry(format!("!{}", r)).or_default().push(l.to_string());
                                    }
                                }
                            }
                        }
                    }
                } else if else_exited && !then_exited {
                    self.active_null_guards = then_out_guards;
                } else if !then_exited && !else_exited {
                    self.active_null_guards = then_out_guards
                        .intersection(&else_out_guards)
                        .cloned()
                        .collect();
                } else {
                    self.active_null_guards = base_null;
                }
                let mut merged = Vec::new();
                if !then_exited {
                    merged.extend(then_exits);
                }
                if !else_exited {
                    merged.extend(else_exits);
                }
                merged
            }
            "switch_statement" => {
                let cond_sym = st
                    .child_by_field_name("condition")
                    .map(|c| self.b.intern(self.text(c).trim_matches('(').trim_matches(')')))
                    .unwrap_or(SymbolId::NONE);
                let nid = self.b.add_node(
                    NodeKind::SwitchStmt,
                    NodeFlags::NONE,
                    cond_sym,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                if let Some(c) = cdg_ctrl {
                    self.b.add_edge(EdgeLayer::Cdg, c, nid);
                }
                let saved = self.current_switch_cond;
                self.current_switch_cond = cond_sym;
                let mut exits = st
                    .child_by_field_name("body")
                    .map(|b| self.visit_stmt(b, nid, &[nid], Some(nid)))
                    .unwrap_or_default();
                self.current_switch_cond = saved;
                exits.push(nid);
                exits
            }
            "case_statement" => {
                let val_txt = st
                    .child_by_field_name("value")
                    .map(|v| self.text(v).trim())
                    .unwrap_or("");
                let csym = if val_txt.is_empty() {
                    SymbolId::NONE
                } else {
                    self.b.intern(val_txt)
                };
                let cint = self.knowledge.eval_const(val_txt).unwrap_or(NO_INT_VAL);
                let nid = self.b.add_node(
                    NodeKind::CaseStmt,
                    NodeFlags::NONE,
                    csym,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                self.b.add_switch_case(SwitchCaseMeta {
                    case_int: cint,
                    case_node: nid.0,
                    enclosing_fn: self.current_fn,
                    cond_sym: self.current_switch_cond.0,
                    case_sym: csym.0,
                });
                let mut cur = vec![nid];
                let mut c = st.walk();
                for ch in st.named_children(&mut c) {
                    if Some(ch) != st.child_by_field_name("value") {
                        cur = self.visit_stmt(ch, nid, &cur, Some(nid));
                    }
                }
                cur
            }
            "for_statement" | "while_statement" | "do_statement" | "for_range_loop" => {
                if st.kind() == "do_statement" {
                    let is_do_while_zero = st
                        .child_by_field_name("condition")
                        .map(|c| {
                            let mut t = self.text(c).trim();
                            while t.starts_with('(') && t.ends_with(')') && t.len() >= 2 {
                                t = t[1..t.len() - 1].trim();
                            }
                            matches!(t, "0" | "false" | "0u" | "0U" | "0L")
                        })
                        .unwrap_or(false);
                    if is_do_while_zero {
                        if let Some(body) = st.child_by_field_name("body") {
                            return self.visit_stmt(body, parent, prev_cfg, cdg_ctrl);
                        }
                        return prev_cfg.to_vec();
                    }
                }
                let nid = self.b.add_node(
                    NodeKind::LoopStmt,
                    NodeFlags::NONE,
                    SymbolId::NONE,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                if let Some(c) = cdg_ctrl {
                    self.b.add_edge(EdgeLayer::Cdg, c, nid);
                }
                let saved_null = self.active_null_guards.clone();
                if st.kind() == "for_range_loop" {
                    if let Some(decl) = st.child_by_field_name("declarator") {
                        let raw_dtxt = self.text(decl).trim();
                        let raw_ty = st.child_by_field_name("type").map(|t| self.text(t).trim()).unwrap_or("");
                        if raw_dtxt.contains('&') || raw_ty.contains('&') {
                            let rname = extract_base_ident(raw_dtxt.trim_start_matches('&').trim());
                            if !rname.is_empty() {
                                let rsym = self.b.intern(rname);
                                let rty = self.b.intern(&format!("{}&", raw_ty));
                                let vnid = self.b.add_node(
                                    NodeKind::VarDecl,
                                    NodeFlags::NONE,
                                    rsym,
                                    rty,
                                    self.span(decl),
                                );
                                self.b.add_edge(EdgeLayer::Ast, nid, vnid);
                            }
                        }
                        let dtxt = self
                            .text(decl)
                            .trim()
                            .trim_start_matches('&')
                            .trim_start_matches('*')
                            .trim();
                        let dname = extract_base_ident(dtxt);
                        if !dname.is_empty() {
                            let dsym = self.b.intern(dname).0;
                            self.b.add_guard_meta(GuardMeta {
                                const_val: 3,
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                var_sym: dsym,
                                aux_sym: u32::MAX,
                                kind: 7,
                                is_guarded: 0,
                                _pad: [0; 6],
                            });
                        }
                    }
                }
                if let Some(init) = st.child_by_field_name("initializer") {
                    self.visit_stmt(init, nid, &[nid], Some(nid));
                    let itxt = self.text(init);
                    for part in itxt.split(',') {
                        if let Some((lhs_p, _)) = part.split_once('=') {
                            if !lhs_p.ends_with('!') && !lhs_p.ends_with('<') && !lhs_p.ends_with('>') {
                                let lvar = lhs_p
                                    .trim()
                                    .trim_end_matches(|c| matches!(c, '+' | '-' | '*' | '/' | '%' | '&' | '|' | '^'))
                                    .split_whitespace()
                                    .last()
                                    .unwrap_or("")
                                    .trim_matches(|c| matches!(c, '(' | ')' | '*'))
                                    .trim();
                                if !lvar.is_empty() && lvar.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                                    let lsym = self.b.intern(lvar).0;
                                    self.b.add_guard_meta(GuardMeta {
                                        const_val: 3,
                                        node_id: nid.0,
                                        enclosing_fn: self.current_fn,
                                        var_sym: lsym,
                                        aux_sym: u32::MAX,
                                        kind: 7,
                                        is_guarded: 0,
                                        _pad: [0; 6],
                                    });
                                }
                            }
                        }
                    }
                    if let Some((lhs, rhs)) = itxt.split_once('=') {
                        let l = lhs.split_whitespace().last().unwrap_or("").trim();
                        let r = rhs.trim().trim_end_matches(';').trim();
                        if let Some(cval) = self.knowledge.eval_const(r) {
                            if !l.is_empty() {
                                let lsym = self.b.intern(l).0;
                                self.b.add_path_cond(PathCondMeta {
                                    const_val: cval,
                                    branch_node: nid.0,
                                    target_node: nid.0,
                                    enclosing_fn: self.current_fn,
                                    lhs_sym: lsym,
                                    rhs_sym: u32::MAX,
                                    op: 3, // Ge
                                    is_true_branch: 1,
                                    _pad: [0; 2],
                                });
                            }
                        }
                    }
                }
                if st.kind() == "do_statement" {
                    let exits = if let Some(body) = st.child_by_field_name("body") {
                        self.visit_stmt(body, nid, &[nid], Some(nid))
                    } else {
                        vec![nid]
                    };
                    if let Some(cond) = st.child_by_field_name("condition") {
                        let cnode = self.b.add_node(
                            NodeKind::LoopStmt,
                            NodeFlags::NONE,
                            SymbolId::NONE,
                            SymbolId::NONE,
                            self.span(cond),
                        );
                        self.b.add_edge(EdgeLayer::Ast, nid, cnode);
                        self.connect_cfg(&exits, cnode);
                        self.b.add_edge(EdgeLayer::Cfg, cnode, nid);
                        self.visit_expr(cond, cnode, false);
                        self.active_null_guards = saved_null;
                        return vec![cnode];
                    }
                    self.active_null_guards = saved_null;
                    return exits;
                }
                if let Some(cond) = st.child_by_field_name("condition") {
                    let ctxt = self.text(cond);
                    for seg in ctxt.split("&&") {
                        for sub in seg.split(',') {
                            if let Some(eq_pos) = sub.find('=') {
                                let prev_ch = sub[..eq_pos].chars().last().unwrap_or(' ');
                                let next_ch = sub[eq_pos + 1..].chars().next().unwrap_or(' ');
                                if !matches!(prev_ch, '!' | '<' | '>' | '=') && next_ch != '=' {
                                    let lvar = sub[..eq_pos]
                                        .trim()
                                        .split_whitespace()
                                        .last()
                                        .unwrap_or("")
                                        .trim_matches(|c| matches!(c, '(' | ')' | '*'))
                                        .trim();
                                    if !lvar.is_empty() && lvar.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                                        let lsym = self.b.intern(lvar).0;
                                        self.b.add_guard_meta(GuardMeta {
                                            const_val: 3,
                                            node_id: nid.0,
                                            enclosing_fn: self.current_fn,
                                            var_sym: lsym,
                                            aux_sym: u32::MAX,
                                            kind: 7,
                                            is_guarded: 0,
                                            _pad: [0; 6],
                                        });
                                    }
                                }
                            }
                        }
                    }
                    let mut then_g = Vec::new();
                    let mut else_g = Vec::new();
                    self.extract_fuzzy_guards(cond, nid.0, &mut then_g, &mut else_g);
                    for g in then_g {
                        if let Some(implied) = self.active_implications.get(&g).cloned() {
                            for iv in implied {
                                self.active_null_guards.insert(iv);
                            }
                        }
                        self.active_null_guards.insert(g);
                    }
                    self.emit_fuzzy_path_conds(cond, nid.0, nid.0, true);
                    self.visit_expr(cond, nid, false);
                }
                let is_uncond_loop = match st.kind() {
                    "for_statement" => st.child_by_field_name("condition").is_none(),
                    "while_statement" => st.child_by_field_name("condition").is_some_and(|c| {
                        let mut t = self.text(c).trim();
                        while t.starts_with('(') && t.ends_with(')') && t.len() >= 2 {
                            t = t[1..t.len() - 1].trim();
                        }
                        matches!(t, "1" | "true" | "1u" | "1U")
                    }),
                    _ => false,
                };
                let mut body_exits_saved = Vec::new();
                if let Some(body) = st.child_by_field_name("body") {
                    let exits = self.visit_stmt(body, nid, &[nid], Some(nid));
                    if let Some(upd) = st.child_by_field_name("update") {
                        let upd_node = self.b.add_node(
                            NodeKind::LoopStmt,
                            NodeFlags::NONE,
                            SymbolId::NONE,
                            SymbolId::NONE,
                            self.span(upd),
                        );
                        self.b.add_edge(EdgeLayer::Ast, nid, upd_node);
                        self.connect_cfg(&exits, upd_node);
                        self.b.add_edge(EdgeLayer::Cfg, upd_node, nid);
                        self.visit_expr(upd, upd_node, false);
                    } else {
                        for &e in &exits {
                            self.b.add_edge(EdgeLayer::Cfg, e, nid);
                        }
                    }
                    body_exits_saved = exits;
                }
                self.active_null_guards = saved_null;
                if is_uncond_loop && !body_exits_saved.is_empty() {
                    body_exits_saved
                } else {
                    vec![nid]
                }
            }
            "try_statement" => {
                let try_sym = self.b.intern("try");
                let nid = self.b.add_node(
                    NodeKind::BlockStmt,
                    NodeFlags::NONE,
                    try_sym,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                // Pre-create catch_clause blocks so `throw` inside `try` wires exact CFG exception edges
                let mut catch_pairs: Vec<(NodeId, Node<'_>)> = Vec::new();
                let mut c = st.walk();
                for ch in st.named_children(&mut c) {
                    if ch.kind() == "catch_clause" {
                        let catch_sym = self.b.intern("catch");
                        let cnid = self.b.add_node(
                            NodeKind::BlockStmt,
                            NodeFlags::NONE,
                            catch_sym,
                            SymbolId::NONE,
                            self.span(ch),
                        );
                        self.b.add_edge(EdgeLayer::Ast, nid, cnid);
                        self.b.add_edge(EdgeLayer::Cfg, nid, cnid);
                        catch_pairs.push((cnid, ch));
                    }
                }
                let prev_catch_len = self.active_catch_targets.len();
                for &(cnid, _) in &catch_pairs {
                    self.active_catch_targets.push(cnid);
                }
                let mut exits = Vec::new();
                if let Some(body) = st.child_by_field_name("body") {
                    exits.extend(self.visit_stmt(body, nid, &[nid], cdg_ctrl));
                }
                self.active_catch_targets.truncate(prev_catch_len);
                for (cnid, ch) in catch_pairs {
                    if let Some(cbody) = ch.child_by_field_name("body") {
                        exits.extend(self.visit_stmt(cbody, cnid, &[cnid], cdg_ctrl));
                    }
                }
                exits
            }
            "throw_statement" => {
                let throw_sym = self.b.intern("throw");
                let nid = self.b.add_node(
                    NodeKind::ReturnStmt,
                    NodeFlags::NONE,
                    throw_sym,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                if let Some(c) = cdg_ctrl {
                    self.b.add_edge(EdgeLayer::Cdg, c, nid);
                }
                let mut c = st.walk();
                for ch in st.named_children(&mut c) {
                    self.visit_expr(ch, nid, false);
                }
                // Stack unwinding: emit RAII destructors along exception path
                let unwind_raii: Vec<_> = self
                    .raii_scopes
                    .iter()
                    .rev()
                    .flat_map(|sv| sv.iter().rev().cloned())
                    .collect();
                let mut cur_prev = nid;
                for (vsym, tysym, rk, cty, lock_sym_opt) in unwind_raii {
                    self.b.add_raii_dtor(RaiiDtorMeta {
                        node_id: nid.0,
                        enclosing_fn: self.current_fn,
                        var_sym: lock_sym_opt.unwrap_or(vsym),
                        type_sym: tysym,
                        dtor_kind: rk,
                        _pad: [0; 7],
                    });
                    if rk == 2 {
                        if let Some(lsym) = lock_sym_opt {
                            let seq = self.lock_seq;
                            self.lock_seq += 1;
                            self.b.add_lock_event(LockEventMeta {
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                lock_sym: lsym,
                                api_sym: tysym,
                                seq_order: seq,
                                is_unlock: 1,
                                _pad: [0; 3],
                            });
                        }
                    }
                    if rk == 0 {
                        let span = self.span(st);
                        if let Some(&last) = self.emit_destruction(&cty, nid, &[cur_prev], span).last() {
                            cur_prev = last;
                        }
                        continue;
                    }
                    let dtor_sym = self.b.intern(&format!("~{}", cty));
                    let dnid = self.b.add_node(
                        NodeKind::CallExpr,
                        NodeFlags::NONE,
                        dtor_sym,
                        SymbolId::NONE,
                        self.span(st),
                    );
                    self.b.add_edge(EdgeLayer::Ast, nid, dnid);
                    self.b.add_edge(EdgeLayer::Cfg, cur_prev, dnid);
                    cur_prev = dnid;
                }
                // Wire exception CFG edges to enclosing `catch` handlers
                for &catch_nid in &self.active_catch_targets {
                    self.b.add_edge(EdgeLayer::Cfg, cur_prev, catch_nid);
                }
                Vec::new()
            }
            "return_statement" => {
                let nid = self.b.add_node(
                    NodeKind::ReturnStmt,
                    NodeFlags::NONE,
                    SymbolId::NONE,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                if let Some(c) = cdg_ctrl {
                    self.b.add_edge(EdgeLayer::Cdg, c, nid);
                }
                let temps = self.pending_temps.len();
                let mut c = st.walk();
                for ch in st.named_children(&mut c) {
                    if ch.kind() == "lambda_expression" && self.current_fn != u32::MAX {
                        let cap_txt = ch
                            .child_by_field_name("captures")
                            .map(|cn| self.text(cn).trim())
                            .unwrap_or("");
                        let body_txt = ch
                            .child_by_field_name("body")
                            .map(|bn| self.text(bn))
                            .unwrap_or("");
                        let inner_cap = cap_txt
                            .strip_prefix('[')
                            .and_then(|s| s.strip_suffix(']'))
                            .unwrap_or("")
                            .trim();
                        if !inner_cap.is_empty() {
                            let mut default_ref = false;
                            let mut explicit_ref_vars: Vec<&str> = Vec::new();
                            for tok in inner_cap.split(',') {
                                let t = tok.trim();
                                if t == "&" {
                                    default_ref = true;
                                } else if let Some(rest) = t.strip_prefix('&') {
                                    let vn = rest.trim();
                                    if is_simple_ident(vn) && vn != "this" {
                                        explicit_ref_vars.push(vn);
                                    }
                                }
                            }
                            let mut escaped: Option<String> = None;
                            for vn in explicit_ref_vars {
                                if self.local_decls.contains_key(vn) {
                                    escaped = Some(vn.to_string());
                                    break;
                                }
                            }
                            if escaped.is_none() && default_ref {
                                // Check if any local variable/parameter is referenced in lambda body
                                for loc in self.local_decls.keys() {
                                    if loc.len() >= 1
                                        && body_txt
                                            .split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
                                            .any(|w| w == loc.as_str())
                                    {
                                        escaped = Some(loc.clone());
                                        break;
                                    }
                                }
                            }
                            if let Some(ev) = escaped {
                                let esym = self.b.intern(&ev).0;
                                self.b.add_guard_meta(GuardMeta {
                                    const_val: 0,
                                    node_id: nid.0,
                                    enclosing_fn: self.current_fn,
                                    var_sym: esym,
                                    aux_sym: u32::MAX,
                                    kind: 9,
                                    is_guarded: 0,
                                    _pad: [0; 6],
                                });
                            }
                        }
                    }
                    if let Some(rv) = self.visit_expr(ch, nid, false) {
                        self.b.add_edge(EdgeLayer::DataFlow, rv, nid);
                    }
                }
                let ret_raii: Vec<_> = self
                    .raii_scopes
                    .iter()
                    .rev()
                    .flat_map(|sv| sv.iter().rev().cloned())
                    .collect();
                // A returned temporary is the caller's object; the others die before the locals.
                let returned: Vec<Node<'_>> = {
                    let mut rc = st.walk();
                    st.named_children(&mut rc).collect()
                };
                let mut ret_prev = nid;
                if let Some(&last) = self.destroy_temporaries(temps, &returned, nid, &[nid]).last() {
                    ret_prev = last;
                }
                for (vsym, tysym, rk, cty, lock_sym_opt) in ret_raii {
                    self.b.add_raii_dtor(RaiiDtorMeta {
                        node_id: nid.0,
                        enclosing_fn: self.current_fn,
                        var_sym: vsym,
                        type_sym: tysym,
                        dtor_kind: rk,
                        _pad: [0; 7],
                    });
                    if rk == 2 {
                        if let Some(lsym) = lock_sym_opt {
                            let seq = self.lock_seq;
                            self.lock_seq += 1;
                            self.b.add_lock_event(LockEventMeta {
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                lock_sym: lsym,
                                api_sym: tysym,
                                seq_order: seq,
                                is_unlock: 1,
                                _pad: [0; 3],
                            });
                        }
                    } else if rk == 0 && !cty.is_empty() {
                        let span = self.span(st);
                        if let Some(&last) = self.emit_destruction(&cty, nid, &[ret_prev], span).last() {
                            ret_prev = last;
                        }
                    }
                }
                Vec::new() // Terminates CFG!
            }
            "break_statement" | "continue_statement" | "goto_statement" => {
                let kw = match st.kind() {
                    "break_statement" => "break",
                    "continue_statement" => "continue",
                    _ => "goto",
                };
                let sym = self.b.intern(kw);
                let nid = self.b.add_node(
                    NodeKind::ReturnStmt,
                    NodeFlags::NONE,
                    sym,
                    SymbolId::NONE,
                    self.span(st),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                self.connect_cfg(prev_cfg, nid);
                if let Some(c) = cdg_ctrl {
                    self.b.add_edge(EdgeLayer::Cdg, c, nid);
                }
                Vec::new()
            }
            "declaration" => {
                let temps = self.pending_temps.len();
                let out = if let Some(nid) = self.visit_declaration(st, parent, false) {
                    self.connect_cfg(prev_cfg, nid);
                    if let Some(c) = cdg_ctrl {
                        self.b.add_edge(EdgeLayer::Cdg, c, nid);
                    }
                    vec![nid]
                } else {
                    prev_cfg.to_vec()
                };
                // `Widget w = Widget(3);` makes no temporary: the object is the one constructed.
                let mut values = Vec::new();
                let mut dc = st.walk();
                for d in st.children_by_field_name("declarator", &mut dc) {
                    if let Some(v) = d.child_by_field_name("value") {
                        values.push(v);
                    }
                }
                self.destroy_temporaries(temps, &values, parent, &out)
            }
            "expression_statement" => {
                let mut c = st.walk();
                let mut cur = prev_cfg.to_vec();
                let mut is_noreturn = false;
                let temps = self.pending_temps.len();
                for ch in st.named_children(&mut c) {
                    if is_noreturn_call_stmt(ch, self.src) {
                        is_noreturn = true;
                    }
                    if let Some(nid) = self.visit_expr(ch, parent, false) {
                        self.connect_cfg(&cur, nid);
                        if let Some(ctrl) = cdg_ctrl {
                            self.b.add_edge(EdgeLayer::Cdg, ctrl, nid);
                        }
                        cur = vec![nid];
                    }
                }
                cur = self.destroy_temporaries(temps, &[], parent, &cur);
                if is_noreturn {
                    Vec::new()
                } else {
                    cur
                }
            }
            "else_clause" | "labeled_statement" => {
                let mut c = st.walk();
                let mut cur = prev_cfg.to_vec();
                for ch in st.named_children(&mut c) {
                    if ch.kind() != "statement_identifier" {
                        cur = self.visit_stmt(ch, parent, &cur, cdg_ctrl);
                    }
                }
                cur
            }
            _ => prev_cfg.to_vec(),
        }
    }

    fn push_guard_with_factors(&self, var: &str, out: &mut Vec<String>) {
        if var.is_empty() {
            return;
        }
        if var.contains("->") {
            out.push(var.replace("->", "."));
        }
        if let Some(m) = var.strip_prefix("this->") {
            if !m.is_empty() {
                out.push(m.to_string());
            }
        } else if is_simple_ident(var) {
            out.push(format!("this->{}", var));
        }
        out.push(var.to_string());
        if let Some(facs) = self.active_mul_factors.get(var) {
            for f in facs {
                if !f.is_empty() {
                    out.push(f.clone());
                }
            }
        }
    }

    fn extract_wraparound_var(expr: &str) -> Option<String> {
        let s = Self::strip_init_fn_expr(expr);
        // Also unwrap cast-like macro calls such as `l_castS2U(n)` or `cast_uint(n)`
        let inner = if let Some(lp) = s.find('(') {
            if s.ends_with(')') && Self::is_simple_c_ident(s[..lp].trim()) {
                Self::strip_init_fn_expr(&s[lp + 1..s.len() - 1])
            } else {
                s
            }
        } else {
            s
        };
        if Self::is_simple_c_ident(inner) {
            Some(inner.to_string())
        } else {
            None
        }
    }

    fn is_known_nonzero_expr(&self, raw: &str) -> bool {
        let t_arr = raw.trim().trim_matches(|c| c == '(' || c == ')').trim();
        if let Some(lb) = t_arr.find('[') {
            if t_arr.ends_with(']') {
                let base = t_arr[..lb].trim();
                if self.knowledge.nonzero_const_arrays.contains(base) {
                    return true;
                }
            }
        }
        let mut t = raw.trim();
        while t.starts_with('(') && t.ends_with(')') && t.len() >= 2 {
            let mut depth = 0i32;
            let mut wraps_all = true;
            for (i, b) in t.bytes().enumerate() {
                if b == b'(' { depth += 1; } else if b == b')' { depth -= 1; }
                if depth == 0 && i + 1 < t.len() { wraps_all = false; break; }
            }
            if wraps_all && depth == 0 {
                t = t[1..t.len() - 1].trim();
            } else {
                break;
            }
        }
        // Strip C++ casts like `static_cast<uint64_t>(kNumBlocksBuffered)`
        for ccast in ["static_cast<", "reinterpret_cast<", "const_cast<"] {
            if let Some(rest) = t.strip_prefix(ccast) {
                if let Some(gt) = rest.find(">(") {
                    let after = &rest[gt + 2..];
                    if let Some(inner) = after.strip_suffix(')') {
                        t = inner.trim();
                    }
                }
            }
        }
        // Strip leading C cast like `(unsigned int)sysconf(_SC_CLK_TCK)`
        if t.starts_with('(') {
            if let Some(close) = t.find(')') {
                let inner = &t[1..close];
                if !inner.contains(['=', '<', '>', '&', '|', '?', ':']) {
                    t = t[close + 1..].trim();
                }
            }
        }
        if t.is_empty() {
            return false;
        }
        // Compile-time constant expression evaluating to non-zero (e.g. `60`, `3600*24`, `1024*1024*1024`)
        let t_clean = t.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
        if self.knowledge.eval_const(t_clean).is_some_and(|v| v != 0) {
            return true;
        }
        // C++11 uniform brace-initialization `uint64_t{128}`, `int{42}`, `size_t{64}`
        if let Some(lb) = t.find('{') {
            if t.ends_with('}') && lb > 0 {
                let inner = t[lb + 1..t.len() - 1].trim().trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                if !inner.contains(',') && self.knowledge.eval_const(inner).is_some_and(|v| v != 0) {
                    return true;
                }
            }
        }
        // Uppercase C integer-literal wrapper macros like `UINT64_C(1000000)`, `KQU(1000000)`
        if let Some(lp) = t.find('(') {
            if t.ends_with(')') && lp > 0 {
                let mname = &t[..lp];
                let inner = t[lp + 1..t.len() - 1].trim().trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                if mname.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                    && !inner.contains(',')
                    && self.knowledge.eval_const(inner).is_some_and(|v| v != 0)
                {
                    return true;
                }
            }
        }
        // Ternary expression `cond ? a : b` where both branches are guaranteed non-zero
        if let Some(qpos) = t.find('?') {
            let after_q = &t[qpos + 1..];
            if let Some(cpos) = after_q.rfind(':') {
                let b_true = after_q[..cpos].trim();
                let b_false = after_q[cpos + 1..].trim();
                if !b_true.is_empty()
                    && !b_false.is_empty()
                    && !b_true.contains('?')
                    && !b_false.contains('?')
                    && self.is_known_nonzero_expr(b_true)
                    && self.is_known_nonzero_expr(b_false)
                {
                    return true;
                }
            }
        }
        // MAX(a, b) / std::max(a, b) / fmax(a, b) where either argument is a positive constant (> 0)
        for prefix in ["MAX(", "std::max(", "max(", "fmax("] {
            if let Some(rest) = t.strip_prefix(prefix).and_then(|s| s.strip_suffix(')')) {
                let mut depth = 0i32;
                let mut split_at = None;
                for (i, b) in rest.bytes().enumerate() {
                    match b {
                        b'(' | b'[' | b'<' => depth += 1,
                        b')' | b']' | b'>' => depth -= 1,
                        b',' if depth == 0 => {
                            split_at = Some(i);
                            break;
                        }
                        _ => {}
                    }
                }
                if let Some(idx) = split_at {
                    let a = rest[..idx].trim().trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                    let b = rest[idx + 1..].trim().trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                    if self.knowledge.eval_const(a).is_some_and(|v| v > 0)
                        || self.knowledge.eval_const(b).is_some_and(|v| v > 0)
                    {
                        return true;
                    }
                }
            }
        }
        // Simple product of non-zero numeric constants like `3600 * 24` or `1024 * 1024 * 1024`
        if t.contains('*') && !t.contains(['?', ':', ',', '(', ')']) {
            let parts: Vec<&str> = t.split('*').map(|p| p.trim().trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'))).collect();
            if parts.len() >= 2 && parts.iter().all(|p| self.knowledge.eval_const(p).is_some_and(|v| v != 0)) {
                return true;
            }
        }
        // `sizeof(A) / sizeof(B)` or `sizeof(T)`
        if t.starts_with("sizeof(") {
            return true;
        }
        // POSIX system invariants always > 0
        if t.contains("sysconf(_SC_CLK_TCK)") || t.contains("getpagesize()") {
            return true;
        }
        // ALL_CAPS constant macro or RTOS config macro (e.g. `configTICK_RATE_HZ`, `BILLION`, `PAGE`)
        if t.starts_with("portTICK_") || (t.starts_with("config") && t.contains('_')) {
            return true;
        }
        if t.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_') {
            let uppers = t.chars().filter(|c| c.is_ascii_uppercase()).count();
            if uppers >= 3 || (uppers >= 2 && t.contains('_')) {
                return true;
            }
        }
        // Ternary `cond ? cond : NONZERO_CONST` (e.g. `x ? x : 1`)
        if let Some((cond, rest)) = t.split_once('?') {
            if let Some((tb, fb)) = rest.split_once(':') {
                let (cond, tb, fb) = (cond.trim(), tb.trim(), fb.trim());
                if cond == tb && self.knowledge.eval_const(fb).is_some_and(|v| v != 0) {
                    return true;
                }
            }
        }
        // `x + 1` where `x` is unsigned
        if let Some((l, r)) = t.rsplit_once('+') {
            let (l, r) = (l.trim(), r.trim());
            if self.knowledge.eval_const(r).is_some_and(|v| v >= 1) {
                if self.raw_var_types.get(l).is_some_and(|ty| {
                    ty.contains("unsigned") || ty.contains("size_t") || ty.contains("uint")
                }) {
                    return true;
                }
            }
        }
        false
    }

    fn extract_fuzzy_guards(
        &mut self,
        cond: Node<'_>,
        if_nid: u32,
        then_null: &mut Vec<String>,
        else_null: &mut Vec<String>,
    ) {
        let raw = self.text(cond).trim();
        self.extract_guards_from_text(raw, if_nid, then_null, else_null);
    }

    fn extract_guards_from_text(
        &mut self,
        raw_in: &str,
        if_nid: u32,
        then_null: &mut Vec<String>,
        else_null: &mut Vec<String>,
    ) {
        let mut raw = raw_in.trim();
        let mut owned_assign_cond: Option<String> = None;
        for op_tok in ["==", "!="] {
            if let Some((lhs_s, rhs_s)) = raw.split_once(op_tok) {
                let lu = lhs_s.trim().trim_matches(|c| c == '(' || c == ')').trim();
                let ru = rhs_s.trim().trim_matches(|c| c == '(' || c == ')').trim();
                if matches!(ru, "NULL" | "nullptr" | "0") && lu.contains('=') && !lu.contains("==") && !lu.contains("!=") {
                    if let Some((alhs, _)) = lu.split_once('=') {
                        let v = alhs.trim();
                        if !v.is_empty() && !v.contains(' ') {
                            owned_assign_cond = Some(format!("{} {} {}", v, op_tok, ru));
                            break;
                        }
                    }
                }
            }
        }
        if let Some(ref norm) = owned_assign_cond {
            raw = norm.as_str();
        }
        // Strip outer matching parens and branch-prediction wrappers like `unlikely(!p)`,
        // `likely(p)`, `__builtin_expect(!!(p), 0)`.
        for _ in 0..4 {
            raw = raw.trim();
            while raw.starts_with('(') && raw.ends_with(')') && raw.len() >= 2 {
                let inner = &raw[1..raw.len() - 1];
                let mut depth = 0i32;
                let mut balanced = true;
                for ch in inner.chars() {
                    if ch == '(' { depth += 1; }
                    else if ch == ')' { depth -= 1; if depth < 0 { balanced = false; break; } }
                }
                if balanced && depth == 0 {
                    raw = inner.trim();
                } else {
                    break;
                }
            }
            if let Some(rest) = raw
                .strip_prefix("unlikely(")
                .or_else(|| raw.strip_prefix("likely("))
                .or_else(|| raw.strip_prefix("l_unlikely("))
                .or_else(|| raw.strip_prefix("l_likely("))
                .or_else(|| raw.strip_prefix("luai_unlikely("))
                .or_else(|| raw.strip_prefix("luai_likely("))
                .or_else(|| raw.strip_prefix("UNLIKELY("))
                .or_else(|| raw.strip_prefix("LIKELY("))
                .or_else(|| raw.strip_prefix("YYJSON_UNLIKELY("))
                .or_else(|| raw.strip_prefix("YYJSON_LIKELY("))
                .or_else(|| raw.strip_prefix("yyjson_unlikely("))
                .or_else(|| raw.strip_prefix("yyjson_likely("))
                .or_else(|| raw.strip_prefix("LZ4_unlikely("))
                .or_else(|| raw.strip_prefix("LZ4_likely("))
            {
                if let Some(inner) = rest.strip_suffix(')') {
                    raw = inner.trim();
                    continue;
                }
            }
            if let Some(rest) = raw.strip_prefix("__builtin_expect(") {
                if let Some(inner) = rest.strip_suffix(')') {
                    if let Some((first_arg, _)) = inner.rsplit_once(',') {
                        raw = first_arg.trim();
                        continue;
                    }
                }
            }
            if let Some(lhs_nz) = raw.strip_suffix("!= 0").or_else(|| raw.strip_suffix("!=0")) {
                let lt = lhs_nz.trim();
                if lt.contains("==") || lt.contains("!=") || lt.contains('<') || lt.contains('>') || lt.starts_with('!') {
                    raw = lt;
                    continue;
                }
            }
            if let Some(rest) = raw.strip_prefix("!!") {
                raw = rest.trim();
                continue;
            }
            break;
        }
        if raw.is_empty() {
            return;
        }
        if let Some((lhs, rhs)) = raw.split_once("&&") {
            self.extract_guards_from_text(lhs, if_nid, then_null, &mut Vec::new());
            self.extract_guards_from_text(rhs, if_nid, then_null, &mut Vec::new());
            return;
        }
        if let Some((lhs, rhs)) = raw.split_once("||") {
            self.extract_guards_from_text(lhs, if_nid, &mut Vec::new(), else_null);
            self.extract_guards_from_text(rhs, if_nid, &mut Vec::new(), else_null);
            return;
        }
        // C++ STL/span container emptiness guard: `if (v.empty()) return;` => `v.size() > 0` in else/fallthrough;
        // `if (!v.empty())` => `v.size() > 0` in then branch!
        if let Some(neg_inner) = raw.strip_prefix('!') {
            let nt = neg_inner.trim().trim_matches(|c| c == '(' || c == ')').trim();
            if let Some(base) = nt.strip_suffix(".empty()") {
                let b = base.trim();
                if !b.is_empty() {
                    self.push_guard_with_factors(&format!("{}.size()", b), then_null);
                    self.push_guard_with_factors(&format!("{}.length()", b), then_null);
                    return;
                }
            } else if let Some(base) = nt.strip_suffix("->empty()") {
                let b = base.trim();
                if !b.is_empty() {
                    self.push_guard_with_factors(&format!("{}->size()", b), then_null);
                    self.push_guard_with_factors(&format!("{}->length()", b), then_null);
                    return;
                }
            }
        }
        if let Some(base) = raw.strip_suffix(".empty()") {
            let b = base.trim();
            if !b.is_empty() {
                self.push_guard_with_factors(&format!("{}.size()", b), else_null);
                self.push_guard_with_factors(&format!("{}.length()", b), else_null);
                return;
            }
        } else if let Some(base) = raw.strip_suffix("->empty()") {
            let b = base.trim();
            if !b.is_empty() {
                self.push_guard_with_factors(&format!("{}->size()", b), else_null);
                self.push_guard_with_factors(&format!("{}->length()", b), else_null);
                return;
            }
        }
        if let Some(var) = raw.strip_prefix('!') {
            let v = var.trim();
            if !v.is_empty() && v.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '-' || c == '>') {
                self.push_guard_with_factors(v, else_null);
                let vsym = self.b.intern(v).0;
                self.b.add_guard_meta(GuardMeta {
                    const_val: 0,
                    node_id: if_nid,
                    enclosing_fn: self.current_fn,
                    var_sym: vsym,
                    aux_sym: u32::MAX,
                    kind: 0,
                    is_guarded: 1,
                    _pad: [0; 6],
                });
            }
        } else if let Some((l, r)) = raw.rsplit_once("!=") {
            let (l, r) = (l.trim(), r.trim());
            fn unwrap_assign_lhs_ne(expr: &str) -> Option<&str> {
                let mut t = expr.trim();
                while t.starts_with('(') && t.ends_with(')') && t.len() >= 2 {
                    t = t[1..t.len() - 1].trim();
                }
                if let Some((al, ar)) = t.split_once('=') {
                    let al_t = al.trim();
                    if !al_t.ends_with(['!', '<', '>', '=']) && !ar.starts_with('=') && !al_t.is_empty() {
                        return Some(al_t);
                    }
                }
                None
            }
            if matches!(r, "NULL" | "0" | "nullptr") {
                if let Some(lv) = unwrap_assign_lhs_ne(l) {
                    self.push_guard_with_factors(lv, then_null);
                    let vsym = self.b.intern(lv).0;
                    self.b.add_guard_meta(GuardMeta {
                        const_val: 0,
                        node_id: if_nid,
                        enclosing_fn: self.current_fn,
                        var_sym: vsym,
                        aux_sym: u32::MAX,
                        kind: 0,
                        is_guarded: 1,
                        _pad: [0; 6],
                    });
                } else if l.contains(['<', '>', '=', '!', '&', '|']) {
                    self.extract_guards_from_text(l, if_nid, then_null, else_null);
                } else {
                    self.push_guard_with_factors(l, then_null);
                    let vsym = self.b.intern(l).0;
                    self.b.add_guard_meta(GuardMeta {
                        const_val: 0,
                        node_id: if_nid,
                        enclosing_fn: self.current_fn,
                        var_sym: vsym,
                        aux_sym: u32::MAX,
                        kind: 0,
                        is_guarded: 1,
                        _pad: [0; 6],
                    });
                }
            } else if matches!(l, "NULL" | "0" | "nullptr") {
                if r.contains(['<', '>', '=', '!', '&', '|']) {
                    self.extract_guards_from_text(r, if_nid, then_null, else_null);
                } else {
                    self.push_guard_with_factors(r, then_null);
                    let vsym = self.b.intern(r).0;
                    self.b.add_guard_meta(GuardMeta {
                        const_val: 0,
                        node_id: if_nid,
                        enclosing_fn: self.current_fn,
                        var_sym: vsym,
                        aux_sym: u32::MAX,
                        kind: 0,
                        is_guarded: 1,
                        _pad: [0; 6],
                    });
                }
            }
        } else if let Some((l, r)) = raw.split_once("==") {
            fn unwrap_assign_lhs(expr: &str) -> &str {
                let mut t = expr.trim();
                while t.starts_with('(') && t.ends_with(')') && t.len() >= 2 {
                    t = t[1..t.len() - 1].trim();
                }
                if let Some((al, _)) = t.split_once('=') {
                    let al_t = al.trim();
                    if !al_t.ends_with(['!', '<', '>', '=']) && !al_t.is_empty() {
                        return al_t;
                    }
                }
                t
            }
            let (l, r) = (l.trim(), r.trim());
            if matches!(r, "NULL" | "0" | "nullptr") {
                let lv = unwrap_assign_lhs(l);
                self.push_guard_with_factors(lv, else_null);
                let vsym = self.b.intern(lv).0;
                self.b.add_guard_meta(GuardMeta {
                    const_val: 0,
                    node_id: if_nid,
                    enclosing_fn: self.current_fn,
                    var_sym: vsym,
                    aux_sym: u32::MAX,
                    kind: 0,
                    is_guarded: 1,
                    _pad: [0; 6],
                });
            } else if matches!(l, "NULL" | "0" | "nullptr") {
                let rv = unwrap_assign_lhs(r);
                self.push_guard_with_factors(rv, else_null);
                let vsym = self.b.intern(rv).0;
                self.b.add_guard_meta(GuardMeta {
                    const_val: 0,
                    node_id: if_nid,
                    enclosing_fn: self.current_fn,
                    var_sym: vsym,
                    aux_sym: u32::MAX,
                    kind: 0,
                    is_guarded: 1,
                    _pad: [0; 6],
                });
            }
        } else if let Some((l, r)) = raw.split_once(">=") {
            let (l, r) = (l.trim(), r.trim());
            let is_const_bound = self.knowledge.eval_const(r).is_some_and(|v| v >= 1)
                || (r.len() >= 3
                    && r.bytes().any(|b| b.is_ascii_uppercase())
                    && r.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_'));
            if is_const_bound {
                then_null.push(l.to_string());
                else_null.push(l.to_string());
            }
        } else if let Some((l, r)) = raw.split_once("<=") {
            let (l, r) = (l.trim(), r.trim());
            let r_clean = r.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
            let r_float_nonneg = r.contains('.')
                && r.trim_end_matches(|c: char| matches!(c, 'f' | 'F' | 'l' | 'L'))
                    .parse::<f64>()
                    .is_ok_and(|f| f >= 0.0);
            if r_float_nonneg {
                self.push_guard_with_factors(l, else_null);
            } else if let Some(v) = self.knowledge.eval_const(r_clean) {
                if v >= 0 {
                    // `!(l <= v)` with `v >= 0` implies `l > v >= 0` -> `l != 0`
                    self.push_guard_with_factors(l, else_null);
                }
                if v == 1 {
                    if let Some((al, ar)) = l.split_once('+') {
                        let (al, ar) = (al.trim(), ar.trim());
                        let ar_c = ar.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                        let al_c = al.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                        let wv = if self.knowledge.eval_const(ar_c) == Some(1) {
                            Self::extract_wraparound_var(al)
                        } else if self.knowledge.eval_const(al_c) == Some(1) {
                            Self::extract_wraparound_var(ar)
                        } else {
                            None
                        };
                        if let Some(var) = wv {
                            else_null.push(var);
                        }
                    }
                }
            }
        } else if let Some(gt_pos) = raw
            .bytes()
            .enumerate()
            .find(|&(i, b)| b == b'>' && (i == 0 || raw.as_bytes()[i - 1] != b'-'))
            .map(|(i, _)| i)
        {
            let l = raw[..gt_pos].trim();
            let r = raw[gt_pos + 1..].trim();
            let r_is_unsigned = self.raw_var_types.get(r).is_some_and(|ty| {
                ty.contains("unsigned") || ty.contains("size_t") || ty.contains("uint")
            });
            let r_float_nonneg = r.contains('.')
                && r.trim_end_matches(|c: char| matches!(c, 'f' | 'F' | 'l' | 'L'))
                    .parse::<f64>()
                    .is_ok_and(|f| f >= 0.0);
            if self.knowledge.eval_const(r).is_some_and(|v| v >= 0) || r_is_unsigned || r_float_nonneg {
                self.push_guard_with_factors(l, then_null);
            }
        } else if let Some((l, r)) = raw.split_once('<') {
            let (l, r) = (l.trim(), r.trim());
            let r_clean = r.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
            let l_is_unsigned = self.raw_var_types.get(l).is_some_and(|ty| {
                ty.contains("unsigned") || ty.contains("size_t") || ty.contains("uint")
            });
            if self.knowledge.eval_const(l).is_some_and(|v| v >= 0) || l_is_unsigned {
                self.push_guard_with_factors(r, then_null);
            } else if let Some(v) = self.knowledge.eval_const(r_clean) {
                if v >= 1 || v <= 0 {
                    // `!(l < v)` with `v >= 1` implies `l >= v >= 1`; with `v <= 0` implies `l >= 0`
                    if v >= 1 {
                        self.push_guard_with_factors(l, else_null);
                    } else {
                        else_null.push(l.to_string());
                    }
                }
                if v == 2 {
                    if let Some((al, ar)) = l.split_once('+') {
                        let (al, ar) = (al.trim(), ar.trim());
                        let ar_c = ar.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                        let al_c = al.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                        let wv = if self.knowledge.eval_const(ar_c) == Some(1) {
                            Self::extract_wraparound_var(al)
                        } else if self.knowledge.eval_const(al_c) == Some(1) {
                            Self::extract_wraparound_var(ar)
                        } else {
                            None
                        };
                        if let Some(var) = wv {
                            else_null.push(var);
                        }
                    }
                }
            }
        } else if let Some((lhs_eq, rhs_eq)) = raw.split_once('=') {
            let l_trim = lhs_eq.trim();
            if !l_trim.ends_with(['!', '<', '>', '=']) && !rhs_eq.starts_with('=') {
                if let Some(vname) = l_trim
                    .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .rfind(|s| !s.is_empty())
                {
                    self.push_guard_with_factors(vname, then_null);
                }
            }
        } else if raw.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '-' || c == '>') {
            self.push_guard_with_factors(raw, then_null);
        }
    }

    fn emit_fuzzy_path_conds(&mut self, cond: Node<'_>, branch_nid: u32, target_nid: u32, is_true: bool) {
        let raw = self.text(cond).trim().trim_matches('(').trim_matches(')').trim();
        if raw.contains("&&") && !raw.contains("||") {
            if is_true {
                for part in raw.split("&&") {
                    self.parse_single_cond_text(part.trim(), branch_nid, target_nid, true);
                }
            }
            return;
        }
        if raw.contains("||") && !raw.contains("&&") {
            if !is_true {
                for part in raw.split("||") {
                    self.parse_single_cond_text(part.trim(), branch_nid, target_nid, false);
                }
            }
            return;
        }
        self.parse_single_cond_text(raw, branch_nid, target_nid, is_true);
    }

    fn parse_single_cond_text(&mut self, raw: &str, branch_nid: u32, target_nid: u32, is_true: bool) {
        let raw = raw.trim().trim_matches('(').trim_matches(')').trim();
        if let Some(inner) = raw.strip_prefix('!') {
            let v = inner.trim();
            if !v.is_empty() && v.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                let lsym = self.b.intern(v).0;
                self.b.add_path_cond(PathCondMeta {
                    const_val: 0,
                    branch_node: branch_nid,
                    target_node: target_nid,
                    enclosing_fn: self.current_fn,
                    lhs_sym: lsym,
                    rhs_sym: u32::MAX,
                    op: if is_true { 7 } else { 6 },
                    is_true_branch: if is_true { 1 } else { 0 },
                    _pad: [0; 2],
                });
            }
            return;
        }

        let ops: [(&str, u8, u8); 6] = [
            ("<=", 1, 2),
            (">=", 3, 0),
            ("==", 4, 5),
            ("!=", 5, 4),
            ("<", 0, 3),
            (">", 2, 1),
        ];
        for &(tok, true_op, false_op) in &ops {
            if let Some((l, r)) = raw.split_once(tok) {
                let l = l.trim();
                let r = r.trim();
                if l.is_empty() || r.is_empty() {
                    return;
                }
                let lsym = self.b.intern(l).0;
                let cval = if r == "NULL" || r == "nullptr" {
                    0
                } else {
                    self.knowledge.eval_const(r).unwrap_or(NO_INT_VAL)
                };
                let rsym = if cval == NO_INT_VAL {
                    self.b.intern(r).0
                } else {
                    u32::MAX
                };
                let op = if is_true { true_op } else { false_op };
                self.b.add_path_cond(PathCondMeta {
                    const_val: cval,
                    branch_node: branch_nid,
                    target_node: target_nid,
                    enclosing_fn: self.current_fn,
                    lhs_sym: lsym,
                    rhs_sym: rsym,
                    op,
                    is_true_branch: if is_true { 1 } else { 0 },
                    _pad: [0; 2],
                });
                return;
            }
        }
        // Bare truthy identifier `if (flag)` -> `flag != 0` on true branch, `flag == 0` on false branch
        if !raw.is_empty()
            && !matches!(raw, "true" | "false" | "0" | "1")
            && raw.bytes().next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && raw.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            let lsym = self.b.intern(raw).0;
            self.b.add_path_cond(PathCondMeta {
                const_val: 0,
                branch_node: branch_nid,
                target_node: target_nid,
                enclosing_fn: self.current_fn,
                lhs_sym: lsym,
                rhs_sym: u32::MAX,
                op: if is_true { 6 } else { 7 },
                is_true_branch: if is_true { 1 } else { 0 },
                _pad: [0; 2],
            });
        }
    }

    fn visit_expr(&mut self, e: Node<'_>, parent: NodeId, is_write: bool) -> Option<NodeId> {
        match e.kind() {
            "sizeof_expression" | "alignof_expression" | "offsetof_expression" => {
                // Unevaluated operand: never emit NullDeref/UAF dereference or DivZero guards inside `sizeof(*p)`
                None
            }
            "parenthesized_expression" => {
                let mut c = e.walk();
                for ch in e.named_children(&mut c) {
                    return self.visit_expr(ch, parent, is_write);
                }
                None
            }
            "call_expression" => {
                let func_node = e.child_by_field_name("function")?;
                let raw_callee = self.text(func_node).trim();
                // `Widget(7)` makes a temporary object: a constructor call.
                if matches!(func_node.kind(), "identifier" | "qualified_identifier" | "template_type" | "type_identifier") {
                    let cls = short_type(raw_callee).to_string();
                    if self.is_class(&cls)
                        && !self.func_overloads.contains_key(raw_callee)
                        && !self.local_decls.contains_key(raw_callee)
                        && !self.decl_types.contains_key(raw_callee)
                    {
                        let args: Vec<Node<'_>> = e
                            .child_by_field_name("arguments")
                            .map(|a| {
                                let mut ac = a.walk();
                                a.named_children(&mut ac).collect()
                            })
                            .unwrap_or_default();
                        let span = self.span(e);
                        let made = self.emit_construction(&cls, &args, parent, span).first().copied();
                        let mut effects = Vec::new();
                        self.dtor_effects(&cls, 0, &mut effects);
                        if !effects.is_empty() {
                            self.pending_temps.push((cls, span, (e.start_byte(), e.end_byte())));
                        }
                        return made;
                    }
                }
                // A member call's object: its class names the method, and it is the call's receiver.
                let member_obj = (func_node.kind() == "field_expression")
                    .then(|| func_node.child_by_field_name("argument"))
                    .flatten();
                let explicit = member_obj.and_then(|_| func_node.child_by_field_name("field"))
                    .filter(|field| field.kind() == "qualified_identifier")
                    .map(|field| self.text(field).trim().to_string());
                let member_method = explicit.clone().or_else(|| member_obj.and_then(|obj| {
                    let m = self.text(func_node.child_by_field_name("field")?).trim();
                    let cls = clean_type_name(&self.expr_type(obj)?);
                    let cls = short_type(&cls);
                    self.is_class(cls).then(|| self.find_method(cls, m).unwrap_or_else(|| format!("{}::{}", cls, m)))
                }));
                let is_indirect = raw_callee.contains("->")
                    || raw_callee.contains('.')
                    || raw_callee.contains('[')
                    || raw_callee.starts_with("(*");
                let norm_callee = Self::strip_fn_ptr_deref(raw_callee);
                let mut callee_clean = match &member_method {
                    Some(m) => m.clone(),
                    None => canonical_callee_name(norm_callee, &self.var_types, self.knowledge),
                };
                let is_indirect = if is_indirect
                    && callee_clean.contains("::")
                    && (raw_callee.contains("const_cast")
                        || raw_callee.contains("static_cast")
                        || raw_callee.starts_with("this->")
                        || self.func_nodes.contains_key(&callee_clean)
                        || self.is_known_function(&callee_clean))
                {
                    false
                } else {
                    is_indirect
                };
                let is_local_var_callee = !is_indirect
                    && (self.local_decls.contains_key(callee_clean.as_str())
                        || (self.var_types.contains_key(callee_clean.as_str())
                            && !self.knowledge.known_funcs.contains(&callee_clean)))
                    && !self.func_nodes.contains_key(&callee_clean);
                let is_indirect = is_indirect || is_local_var_callee;
                if !is_indirect && !callee_clean.contains("::") {
                    // An unqualified call inside a method may name a method of its class or a base.
                    let cls = match self.current_record.as_deref().filter(|r| !r.is_empty()) {
                        Some(rec) => Some(rec.to_string()),
                        None => self
                            .current_fn_name
                            .split('#')
                            .next()
                            .and_then(|f| f.rsplit_once("::"))
                            .map(|(c, _)| c.to_string()),
                    };
                    let member = cls.filter(|c| self.current_record.is_some()
                        || self.namespace.strip_suffix("::") != Some(c.as_str()))
                        .and_then(|c| self.find_method(&c, &callee_clean));
                    if let Some(qual) = member.or_else(|| self.namespace_function(&callee_clean)) {
                        callee_clean = qual;
                    } else if let Some(qual) = self.associated_function(e, &callee_clean) {
                        callee_clean = qual;
                    }
                }
                let csym = self.b.intern(&callee_clean);
                let flags = if is_indirect {
                    NodeFlags::IS_INDIRECT
                } else {
                    NodeFlags::NONE
                };
                let nid = self
                    .b
                    .add_node(NodeKind::CallExpr, flags, csym, SymbolId::NONE, self.span(e));
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                if let Some(obj) = member_obj {
                    if obj.kind() == "identifier"
                        && self.local_decls.get(self.text(obj)).is_some_and(|id| self.const_params.contains(&id.0))
                    {
                        self.const_calls.insert(nid.0);
                    }
                    if let Some(onid) = self.visit_expr(obj, nid, false) {
                        self.b.add_edge(EdgeLayer::Receiver, nid, onid);
                    }
                }
                let mut arg_tys: Vec<overload::ArgTy> = Vec::new();

                let mut meta = CallSiteMeta {
                    arg0_int: NO_INT_VAL,
                    arg1_int: NO_INT_VAL,
                    arg2_int: NO_INT_VAL,
                    call_node: nid.0,
                    enclosing_fn: self.current_fn,
                    callee_sym: csym.0,
                    arg0_sym: u32::MAX,
                    arg1_sym: u32::MAX,
                    arg2_sym: u32::MAX,
                    is_indirect: if is_indirect { 1 } else { 0 },
                    _pad: [0; 7],
                };

                if explicit.is_some() && !is_indirect {
                    meta._pad[0] = CallSiteMeta::QUALIFIED_DIRECT;
                }
                let is_input_src = matches!(
                    callee_clean.as_str(),
                    "read" | "recv" | "recvfrom" | "fread" | "fgets" | "recv_msg" | "xQueueReceive"
                );

                if !self.uninit_locals.is_empty() {
                    if let Some(fnode) = e.child_by_field_name("function") {
                        let ftxt = self.text(fnode);
                        if ftxt.contains('&') {
                            let to_rm: Vec<String> = self
                                .uninit_locals
                                .iter()
                                .filter(|v| ftxt.contains(&format!("&{}", v)))
                                .cloned()
                                .collect();
                            for v in to_rm {
                                self.uninit_locals.remove(&v);
                            }
                        }
                    }
                }
                if let Some(args) = e.child_by_field_name("arguments") {
                    let is_cpp_tu = self.is_cpp_lang;
                    let known_val_sink = matches!(
                        callee_clean.as_str(),
                        "printf" | "fprintf" | "sprintf" | "snprintf" | "memcpy" | "memmove" | "malloc" | "free" | "memset" | "assert"
                    );
                    let callee_lower = callee_clean.to_ascii_lowercase();
                    let is_foreach_macro = callee_lower.contains("foreach")
                        || callee_lower.contains("for_each")
                        || callee_lower.ends_with("_iter")
                        || callee_lower.starts_with("va_start");
                    let mut c = args.walk();
                    for (idx, a) in args.named_children(&mut c).enumerate() {
                        let raw_atxt = self.text(a).trim();
                        let is_addr_of_arg = raw_atxt.starts_with('&');
                        let atxt = raw_atxt.trim_start_matches('&').trim();
                        if is_addr_of_arg {
                            self.uninit_locals.remove(atxt);
                        } else if (is_foreach_macro || (is_cpp_tu && !known_val_sink)) && a.kind() == "identifier" {
                            self.uninit_locals.remove(raw_atxt);
                        }
                        let asym = if atxt.is_empty() {
                            u32::MAX
                        } else {
                            self.b.intern(atxt).0
                        };
                        let aint = self.knowledge.eval_const(atxt).unwrap_or(NO_INT_VAL);
                        if idx < 3 {
                            if idx == 0 {
                                meta.arg0_sym = asym;
                                meta.arg0_int = aint;
                            } else if idx == 1 {
                                meta.arg1_sym = asym;
                                meta.arg1_int = aint;
                            } else if idx == 2 {
                                meta.arg2_sym = asym;
                                meta.arg2_int = aint;
                            }
                        }
                        arg_tys.push(self.arg_type(a));
                        let anid_opt = self.visit_expr(a, nid, false);
                        self.b.add_call_arg(CallArgMeta {
                            arg_int: aint,
                            call_node: nid.0,
                            arg_node: anid_opt.map(|x| x.0).unwrap_or(nid.0),
                            arg_sym: asym,
                            arg_index: idx as u16,
                            _pad: [0; 2],
                        });
                        if is_addr_of_arg && asym != u32::MAX && self.current_fn != u32::MAX && !atxt.contains(' ') {
                            self.b.add_guard_meta(GuardMeta {
                                const_val: NO_INT_VAL,
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                var_sym: asym,
                                aux_sym: u32::MAX,
                                kind: 7,
                                is_guarded: 0,
                                _pad: [0; 6],
                            });
                        }
                        if let Some(anid) = anid_opt {
                            self.b.add_edge(EdgeLayer::DataFlow, anid, nid);
                        }
                        if is_input_src {
                            let base_a = extract_base_ident(atxt);
                            if let Some(&decl_nid) = self.local_decls.get(atxt).or_else(|| self.local_decls.get(base_a)) {
                                self.b.add_edge(EdgeLayer::DataFlow, nid, decl_nid);
                            }
                        }
                        // Positional param binding PtrConstraint for callback function pointers
                        // (scoped to `callee::param` with enclosing_fn=MAX so callee param names
                        // never collide with caller local variables of the same name).
                        if !atxt.is_empty() && !is_indirect {
                            let is_fn_ref = self.knowledge.known_funcs.contains(atxt)
                                || self.func_nodes.contains_key(atxt);
                            if is_fn_ref {
                                if let Some(pnames) = self.knowledge.func_param_names.get(&callee_clean) {
                                    if let Some(pname) = pnames.get(idx) {
                                        let scoped_p = format!("{}::{}", callee_clean, pname);
                                        let psym = self.b.intern(&scoped_p).0;
                                        self.b.add_ptr_constraint(PtrConstraint {
                                            node_id: nid.0,
                                            enclosing_fn: u32::MAX,
                                            lhs_sym: psym,
                                            rhs_sym: asym,
                                            field_sym: u32::MAX,
                                            kind: 0,
                                            _pad: [0; 3],
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
                self.b.add_call_site(meta);
                self.call_args.insert(nid.0, arg_tys);

                if !is_indirect {
                    self.pending_calls.push((nid, self.current_fn, callee_clean.clone()));
                    let upper_callee = callee_clean.to_ascii_uppercase();
                    if matches!(
                        upper_callee.as_str(),
                        "ASSERT" | "TIXMLASSERT" | "XMLASSERT" | "CHECK" | "DCHECK"
                    ) || upper_callee.ends_with("_ASSERT")
                        || upper_callee.ends_with("_DCHECK")
                        || upper_callee.ends_with("_CHECK")
                    {
                        if let Some(args) = e.child_by_field_name("arguments") {
                            if let Some(first_arg) = args.named_child(0) {
                                let mut then_g = Vec::new();
                                let mut else_g = Vec::new();
                                self.extract_fuzzy_guards(first_arg, nid.0, &mut then_g, &mut else_g);
                                for g in then_g {
                                    self.active_null_guards.insert(g);
                                }
                            }
                        }
                    }
                    if matches!(
                        callee_clean.as_str(),
                        "assert" | "serverAssert" | "debugServerAssert" | "uv__assert" | "LWIP_ASSERT"
                    ) {
                        if let Some(args_node) = e.child_by_field_name("arguments") {
                            if let Some(a0) = args_node.named_child(0) {
                                let atxt = self.text(a0).trim();
                                if let Some((lhs_or, rhs_or)) = atxt.split_once("||") {
                                    let mut neg_lhs = Vec::new();
                                    let mut pos_lhs = Vec::new();
                                    self.extract_guards_from_text(lhs_or.trim(), nid.0, &mut pos_lhs, &mut neg_lhs);
                                    let mut pos_rhs = Vec::new();
                                    let mut neg_rhs = Vec::new();
                                    self.extract_guards_from_text(rhs_or.trim(), nid.0, &mut pos_rhs, &mut neg_rhs);
                                    // `(!A || B)` => when A holds (non-null/true), B must hold!
                                    for a_var in &neg_lhs {
                                        for b_var in &pos_rhs {
                                            self.active_implications
                                                .entry(a_var.clone())
                                                .or_default()
                                                .push(b_var.clone());
                                        }
                                    }
                                    // `(B || !A)` => when A holds, B must hold!
                                    for a_var in &neg_rhs {
                                        for b_var in &pos_lhs {
                                            self.active_implications
                                                .entry(a_var.clone())
                                                .or_default()
                                                .push(b_var.clone());
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(args_node) = e.child_by_field_name("arguments") {
                            let mut ac = args_node.walk();
                            let named_args: Vec<_> = args_node.named_children(&mut ac).collect();
                            let cond_arg = if callee_clean == "LWIP_ASSERT" {
                                named_args.get(1).copied()
                            } else {
                                named_args.first().copied()
                            };
                            if let Some(carg) = cond_arg {
                                let mut then_g = Vec::new();
                                let mut else_g = Vec::new();
                                self.extract_fuzzy_guards(carg, nid.0, &mut then_g, &mut else_g);
                                for g in then_g {
                                    self.active_null_guards.insert(g);
                                }
                                // `assert(a < b)` with unsigned/non-negative `a` implies `b > 0`
                                let ctxt = self.text(carg).trim();
                                if let Some((al, ar)) = ctxt.split_once('<') {
                                    if !ctxt.contains("<=") && !ar.starts_with('=') {
                                        let (al, ar) = (al.trim(), ar.trim());
                                        if self.raw_var_types.get(al).is_some_and(|ty| {
                                            ty.contains("unsigned") || ty.contains("size_t") || ty.contains("uint")
                                        }) {
                                            self.active_null_guards.insert(ar.to_string());
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if matches!(callee_clean.as_str(), "std::move" | "move") {
                        let moved_v = e
                            .child_by_field_name("arguments")
                            .and_then(|an| {
                                an.named_child(0).map(|a0| self.text(a0).trim().to_string())
                            })
                            .unwrap_or_default();
                        if !moved_v.is_empty() && Self::is_simple_c_ident(&moved_v) {
                            let is_movable_resource = self
                                .raw_var_types
                                .get(&moved_v)
                                .is_some_and(|ty| {
                                    ty.contains("unique_ptr")
                                        || ty.contains("shared_ptr")
                                        || ty.contains("vector")
                                        || ty.contains("string")
                                        || ty.contains("unique_lock")
                                        || ty.contains("fstream")
                                        || ty.contains("thread")
                                });
                            if is_movable_resource {
                                let mv_aux = self.b.intern("std::move").0;
                                self.b.add_guard_meta(GuardMeta {
                                    const_val: 2, // 2 = moved-from (CWE-416-UAM)
                                    node_id: nid.0,
                                    enclosing_fn: self.current_fn,
                                    var_sym: meta.arg0_sym,
                                    aux_sym: mv_aux,
                                    kind: 4,
                                    is_guarded: 0,
                                    _pad: [0; 6],
                                });
                            }
                        }
                    } else if callee_clean == "std::lock" {
                        if let Some(args_node) = e.child_by_field_name("arguments") {
                            let api_sym_id = self.b.intern("std::lock").0;
                            let mut ac = args_node.walk();
                            for a in args_node.named_children(&mut ac) {
                                let ln = self.text(a).trim().trim_start_matches('&').trim();
                                if !ln.is_empty() {
                                    let lsym = self.b.intern(ln).0;
                                    let seq = self.lock_seq;
                                    self.lock_seq += 1;
                                    self.b.add_lock_event(LockEventMeta {
                                        node_id: nid.0,
                                        enclosing_fn: self.current_fn,
                                        lock_sym: lsym,
                                        api_sym: api_sym_id,
                                        seq_order: seq,
                                        is_unlock: 0,
                                        _pad: [0; 3],
                                    });
                                }
                            }
                        }

                    }
                    if matches!(callee_clean.as_str(), "free" | "cJSON_free") {
                        self.b.add_guard_meta(GuardMeta {
                            const_val: 0,
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            var_sym: meta.arg0_sym,
                            aux_sym: csym.0,
                            kind: 4,
                            is_guarded: 0,
                            _pad: [0; 6],
                        });
                    } else if matches!(callee_clean.as_str(), "memcpy" | "memmove" | "memset") {
                        self.b.add_guard_meta(GuardMeta {
                            const_val: meta.arg2_int,
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            var_sym: meta.arg0_sym,
                            aux_sym: meta.arg1_sym,
                            kind: 6,
                            is_guarded: 0,
                            _pad: [0; 6],
                        });
                    } else if callee_clean.contains("mutex_lock")
                        || callee_clean.contains("spin_lock")
                        || callee_clean == "xSemaphoreTake"
                    {
                        let seq = self.lock_seq;
                        self.lock_seq += 1;
                        self.b.add_lock_event(LockEventMeta {
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            lock_sym: meta.arg0_sym,
                            api_sym: csym.0,
                            seq_order: seq,
                            is_unlock: 0,
                            _pad: [0; 3],
                        });
                    } else if callee_clean.contains("mutex_unlock")
                        || callee_clean.contains("spin_unlock")
                        || callee_clean == "xSemaphoreGive"
                    {
                        let seq = self.lock_seq;
                        self.lock_seq += 1;
                        self.b.add_lock_event(LockEventMeta {
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            lock_sym: meta.arg0_sym,
                            api_sym: csym.0,
                            seq_order: seq,
                            is_unlock: 1,
                            _pad: [0; 3],
                        });
                    }
                }
                if let Some((recv, mth)) = raw_callee.rsplit_once('.').or_else(|| raw_callee.rsplit_once("->")) {
                        let recv_t = recv.trim();
                        let mth_t = mth.trim();
                        if matches!(mth_t, "lock" | "lock_shared") && !recv_t.is_empty() {
                            let target_lk = self
                                .raii_lock_vars
                                .get(recv_t)
                                .cloned()
                                .unwrap_or_else(|| recv_t.to_string());
                            let lsym = self.b.intern(&target_lk).0;
                            let seq = self.lock_seq;
                            self.lock_seq += 1;
                            self.b.add_lock_event(LockEventMeta {
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                lock_sym: lsym,
                                api_sym: csym.0,
                                seq_order: seq,
                                is_unlock: 0,
                                _pad: [0; 3],
                            });
                        } else if matches!(mth_t, "unlock" | "unlock_shared") && !recv_t.is_empty() {
                            let target_lk = self
                                .raii_lock_vars
                                .get(recv_t)
                                .cloned()
                                .unwrap_or_else(|| recv_t.to_string());
                            let lsym = self.b.intern(&target_lk).0;
                            let seq = self.lock_seq;
                            self.lock_seq += 1;
                            self.b.add_lock_event(LockEventMeta {
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                lock_sym: lsym,
                                api_sym: csym.0,
                                seq_order: seq,
                                is_unlock: 1,
                                _pad: [0; 3],
                            });
                        } else if matches!(
                            mth_t,
                            "push_back"
                                | "emplace_back"
                                | "insert"
                                | "emplace"
                                | "erase"
                                | "clear"
                                | "resize"
                                | "reserve"
                                | "shrink_to_fit"
                                | "pop_back"
                        ) && !recv_t.is_empty()
                        {
                            let is_stl_seq = self.raw_var_types.get(recv_t).is_some_and(|ty| {
                                ty.contains("vector")
                                    || ty.contains("deque")
                                    || ty.contains("unordered_map")
                                    || ty.contains("unordered_set")
                                    || ty.contains("string")
                            });
                            if is_stl_seq {
                                let rsym = self.b.intern(recv_t).0;
                                let msym = self.b.intern(mth_t).0;
                                self.b.add_guard_meta(GuardMeta {
                                    const_val: 0,
                                    node_id: nid.0,
                                    enclosing_fn: self.current_fn,
                                    var_sym: rsym,
                                    aux_sym: msym,
                                    kind: 11,
                                    is_guarded: 0,
                                    _pad: [0; 6],
                                });
                            }
                        } else if mth_t == "reset" && !recv_t.is_empty() {
                            let is_smart = self
                                .raw_var_types
                                .get(recv_t)
                                .is_some_and(|ty| ty.contains("unique_ptr") || ty.contains("shared_ptr"));
                            if is_smart {
                                let rsym = self.b.intern(recv_t).0;
                                let arg0_owned = e
                                    .child_by_field_name("arguments")
                                    .and_then(|an| {
                                        an.named_child(0).map(|a0| self.text(a0).trim().to_string())
                                    })
                                    .unwrap_or_default();
                                let arg0_s = arg0_owned.as_str();
                                if arg0_s.is_empty() || matches!(arg0_s, "nullptr" | "NULL" | "0") {
                                    let aux = self.b.intern("reset").0;
                                    self.b.add_guard_meta(GuardMeta {
                                        const_val: 2, // released / null smart ptr
                                        node_id: nid.0,
                                        enclosing_fn: self.current_fn,
                                        var_sym: rsym,
                                        aux_sym: aux,
                                        kind: 4,
                                        is_guarded: 0,
                                        _pad: [0; 6],
                                    });
                                } else {
                                    self.b.add_guard_meta(GuardMeta {
                                        const_val: 3, // reassigned smart ptr
                                        node_id: nid.0,
                                        enclosing_fn: self.current_fn,
                                        var_sym: rsym,
                                        aux_sym: u32::MAX,
                                        kind: 7,
                                        is_guarded: 0,
                                        _pad: [0; 6],
                                    });
                                }
                            }
                        } else if matches!(mth_t, "pop" | "pop_back" | "pop_front" | "erase" | "clear")
                            && !recv_t.is_empty()
                        {
                            let rsym = self.b.intern(recv_t).0;
                            self.b.add_guard_meta(GuardMeta {
                                const_val: 3,
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                var_sym: rsym,
                                aux_sym: u32::MAX,
                                kind: 7,
                                is_guarded: 0,
                                _pad: [0; 6],
                            });
                        }
                }
                Some(nid)
            }
            "assignment_expression" => {
                let op_txt = e.child_by_field_name("operator").map(|o| self.text(o).trim()).unwrap_or("=");
                let op_sym = self.b.intern(if op_txt.is_empty() { "=" } else { op_txt });
                let nid = self.b.add_node(
                    NodeKind::BinaryOp,
                    NodeFlags::NONE,
                    op_sym,
                    SymbolId::NONE,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                let lhs = e.child_by_field_name("left")?;
                let rhs = e.child_by_field_name("right")?;
                let lhs_txt = self.text(lhs).trim();
                let rhs_txt_uam = self.text(rhs).trim();
                if lhs_txt.starts_with('*') && rhs_txt_uam.contains("std::move(") {
                    let base_p = lhs_txt.trim_start_matches('*').trim();
                    if !base_p.is_empty() && base_p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                        let bsym = self.b.intern(base_p).0;
                        self.b.add_guard_meta(GuardMeta {
                            const_val: 3,
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            var_sym: bsym,
                            aux_sym: u32::MAX,
                            kind: 7,
                            is_guarded: 0,
                            _pad: [0; 6],
                        });
                    }
                }
                let rhs_txt = self.text(rhs).trim().trim_start_matches('&').trim();

                let lhs_nid = self.visit_expr(lhs, nid, true);
                let rhs_nid = self.visit_expr(rhs, nid, false);
                if let Some(rn) = rhs_nid {
                    let base_l = extract_base_ident(lhs_txt);
                    if let Some(&dn) = self.local_decls.get(lhs_txt).or_else(|| self.local_decls.get(base_l)) {
                        self.b.add_edge(EdgeLayer::DataFlow, rn, dn);
                    }
                    if let Some(ln) = lhs_nid {
                        self.b.add_edge(EdgeLayer::DataFlow, rn, ln);
                    }
                }

                if lhs_txt.starts_with('*') {
                    let rhs_raw_str = self.text(rhs).trim();
                    let is_cpp_new = rhs.kind() == "new_expression"
                        || rhs_raw_str.starts_with("new ")
                        || rhs_raw_str.starts_with("::new ");
                    let tag = if is_cpp_new {
                        let rhs_no_nothrow = rhs_raw_str
                            .replace("(std::nothrow)", "")
                            .replace("(::std::nothrow)", "")
                            .replace("(nothrow)", "");
                        let is_arr = rhs_no_nothrow.contains('[')
                            && !rhs_no_nothrow.split('[').next().unwrap_or("").contains('(');
                        if rhs_raw_str.contains("nothrow") {
                            Some(if is_arr { "heap_arr_null@" } else { "heap_new_null@" })
                        } else if is_arr {
                            Some("heap_arr@")
                        } else {
                            Some("heap_new@")
                        }
                    } else if Self::has_std_alloc_call(rhs_raw_str) {
                        Some("heap@")
                    } else {
                        None
                    };
                    if let Some(t) = tag {
                        let lsym_p = self.b.intern(lhs_txt).0;
                        let hsym_p = self.b.intern(&format!("{}{}:{}", t, self.tu_file_id, nid.0)).0;
                        self.b.add_ptr_constraint(PtrConstraint {
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            lhs_sym: lsym_p,
                            rhs_sym: hsym_p,
                            field_sym: u32::MAX,
                            kind: 4,
                            _pad: [0; 3],
                        });
                    }
                } else if !lhs_txt.is_empty() {
                    let rhs_raw_str = self.text(rhs).trim();
                    let is_dyncast_ptr = rhs_raw_str.contains("dynamic_cast<")
                        && rhs_raw_str
                            .split_once("dynamic_cast<")
                            .and_then(|(_, rest)| rest.split_once('>'))
                            .is_some_and(|(ty_arg, _)| ty_arg.contains('*'));
                    let is_cpp_new = rhs.kind() == "new_expression"
                        || rhs_raw_str.starts_with("new ")
                        || rhs_raw_str.starts_with("::new ");
                    if is_cpp_new {
                        let rhs_no_nothrow = rhs_raw_str
                            .replace("(std::nothrow)", "")
                            .replace("(::std::nothrow)", "")
                            .replace("(nothrow)", "");
                        let is_arr = rhs_no_nothrow.contains('[')
                            && !rhs_no_nothrow.split('[').next().unwrap_or("").contains('(');
                        let tag = if rhs_raw_str.contains("nothrow") {
                            if is_arr { "heap_arr_null@" } else { "heap_new_null@" }
                        } else if is_arr {
                            "heap_arr@"
                        } else {
                            "heap_new@"
                        };
                        let lsym_p = self.b.intern(lhs_txt).0;
                        let new_cls = if tag == "heap_new@" {
                            rhs_raw_str
                                .split("new ")
                                .nth(1)
                                .unwrap_or("")
                                .trim_start_matches("const ")
                                .trim_start_matches("struct ")
                                .trim_start_matches("class ")
                                .split(|c: char| matches!(c, '(' | '{' | '[' | '<' | ' ' | ';' | '*'))
                                .next()
                                .unwrap_or("")
                                .trim()
                        } else {
                            ""
                        };
                        let hsym_p = if !new_cls.is_empty() {
                            self.b.intern(&format!("{}{}:{}:{}", tag, new_cls, self.tu_file_id, nid.0)).0
                        } else {
                            self.b.intern(&format!("{}{}:{}", tag, self.tu_file_id, nid.0)).0
                        };
                        self.b.add_ptr_constraint(PtrConstraint {
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            lhs_sym: lsym_p,
                            rhs_sym: hsym_p,
                            field_sym: u32::MAX,
                            kind: 4,
                            _pad: [0; 3],
                        });
                    } else if is_dyncast_ptr {
                        let lsym_p = self.b.intern(lhs_txt).0;
                        let hsym_p = self.b.intern(&format!("heap@dyncast:{}:{}", self.tu_file_id, nid.0)).0;
                        self.b.add_ptr_constraint(PtrConstraint {
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            lhs_sym: lsym_p,
                            rhs_sym: hsym_p,
                            field_sym: u32::MAX,
                            kind: 4,
                            _pad: [0; 3],
                        });
                    } else if Self::has_std_alloc_call(rhs_raw_str) {
                        let lsym_p = self.b.intern(lhs_txt).0;
                        let hsym_p = self.b.intern(&format!("heap@{}:{}", self.tu_file_id, nid.0)).0;
                        self.b.add_ptr_constraint(PtrConstraint {
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            lhs_sym: lsym_p,
                            rhs_sym: hsym_p,
                            field_sym: u32::MAX,
                            kind: 4,
                            _pad: [0; 3],
                        });
                    }
                    let assign_state: i64 = if matches!(rhs_raw_str, "NULL" | "0" | "nullptr") {
                        0 // assigned NULL
                    } else if rhs_raw_str.starts_with('&')
                        || rhs_raw_str.starts_with('"')
                        || (is_cpp_new && !rhs_raw_str.contains("nothrow"))
                    {
                        1 // proven non-null
                    } else if Self::has_std_alloc_call(rhs_raw_str) || is_dyncast_ptr {
                        2 // freshly heap-allocated / nullable
                    } else {
                        3 // general reassignment (revives freed pointer)
                    };
                    let lsym = self.b.intern(lhs_txt).0;
                    self.b.add_guard_meta(GuardMeta {
                        const_val: assign_state,
                        node_id: nid.0,
                        enclosing_fn: self.current_fn,
                        var_sym: lsym,
                        aux_sym: u32::MAX,
                        kind: 7,
                        is_guarded: if assign_state == 1 { 1 } else { 0 },
                        _pad: [0; 6],
                    });
                    if assign_state == 1
                        || self.active_null_guards.contains(rhs_txt)
                        || self.is_known_nonzero_expr(rhs_txt)
                    {
                        self.active_null_guards.insert(lhs_txt.to_string());
                    } else {
                        self.active_null_guards.remove(lhs_txt);
                    }
                    if rhs.kind() == "binary_expression"
                        && rhs.child_by_field_name("operator").map(|o| self.text(o).trim()) == Some("*")
                    {
                        let f1 = rhs.child_by_field_name("left").map(|n| self.text(n).trim().to_string()).unwrap_or_default();
                        let f2 = rhs.child_by_field_name("right").map(|n| self.text(n).trim().to_string()).unwrap_or_default();
                        let facs: Vec<String> = [f1, f2].into_iter().filter(|s| !s.is_empty()).collect();
                        if !facs.is_empty() {
                            self.active_mul_factors.insert(lhs_txt.to_string(), facs);
                        } else {
                            self.active_mul_factors.remove(lhs_txt);
                        }
                    } else {
                        self.active_mul_factors.remove(lhs_txt);
                    }
                }

                self.emit_ptr_assign_constraints(nid.0, lhs_txt, rhs_txt);
                Some(nid)
            }
            "conditional_expression" => {
                let cond = e.child_by_field_name("condition");
                let cons = e.child_by_field_name("consequence");
                let alt = e.child_by_field_name("alternative");
                let mut then_g = Vec::new();
                let mut else_g = Vec::new();
                if let Some(c) = cond {
                    self.extract_fuzzy_guards(c, parent.0, &mut then_g, &mut else_g);
                    self.visit_expr(c, parent, false);
                }
                let saved = self.active_null_guards.clone();
                for g in then_g {
                    self.active_null_guards.insert(g);
                }
                let mut last = None;
                if let Some(t) = cons {
                    last = self.visit_expr(t, parent, is_write);
                }
                self.active_null_guards = saved.clone();
                for g in else_g {
                    self.active_null_guards.insert(g);
                }
                if let Some(a) = alt {
                    let al = self.visit_expr(a, parent, is_write);
                    if last.is_none() {
                        last = al;
                    }
                }
                self.active_null_guards = saved;
                last
            }
            "binary_expression" => {
                let op = e
                    .child_by_field_name("operator")
                    .map(|o| self.text(o))
                    .unwrap_or("");
                if op == ">>" {
                    if let Some(rnode) = e.child_by_field_name("right") {
                        let rtxt = self.text(rnode).trim();
                        if self.uninit_locals.contains(rtxt) {
                            self.uninit_locals.remove(rtxt);
                        }
                    }
                }
                let op_sym = self.b.intern(op);
                let nid = self.b.add_node(
                    NodeKind::BinaryOp,
                    NodeFlags::NONE,
                    op_sym,
                    SymbolId::NONE,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                let mut short_circuit_saved: Option<FxHashSet<String>> = None;
                if let Some(l) = e.child_by_field_name("left") {
                    self.visit_expr(l, nid, false);
                    if op == "&&" || op == "||" {
                        let mut then_g = Vec::new();
                        let mut else_g = Vec::new();
                        self.extract_fuzzy_guards(l, nid.0, &mut then_g, &mut else_g);
                        let guards = if op == "&&" { then_g } else { else_g };
                        if !guards.is_empty() {
                            short_circuit_saved = Some(self.active_null_guards.clone());
                            for g in guards {
                                self.active_null_guards.insert(g);
                            }
                        }
                    }
                }
                if let Some(r) = e.child_by_field_name("right") {
                    if matches!(op, "/" | "%") {
                        let raw_ltxt = e
                            .child_by_field_name("left")
                            .map(|ln| self.text(ln).trim())
                            .unwrap_or("");
                        let (ltxt, l_is_float_cast) = strip_parens_and_cast(raw_ltxt);
                        let raw_rtxt = self.text(r).trim();
                        let (rtxt, is_float_cast) = strip_parens_and_cast(raw_rtxt);
                        let has_float_lit = |s: &str| {
                            s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '.' || c == '_')).any(|tok| {
                                let b = tok.as_bytes();
                                b.len() >= 2
                                    && b[0].is_ascii_digit()
                                    && tok.contains('.')
                                    && tok.trim_end_matches(|c: char| matches!(c, 'f' | 'F' | 'l' | 'L')).parse::<f64>().is_ok()
                            })
                        };
                        let has_float_math = |s: &str| {
                            ["log(", "log10(", "log2(", "sin(", "cos(", "tan(", "sqrt(", "pow(", "exp(", "fabs(", "floor(", "ceil(", "atan(", "atan2(", "asin(", "acos("]
                                .iter()
                                .any(|p| s.contains(p))
                        };
                        let is_float_var = |s: &str| {
                            self.var_types
                                .get(s)
                                .is_some_and(|t| matches!(t.as_str(), "float" | "double" | "long double" | "lua_Number"))
                        };
                        let has_cpp_float_cast = |s: &str| {
                            s.contains("static_cast<double>")
                                || s.contains("static_cast<float>")
                                || s.contains("static_cast<long double>")
                        };
                        let has_c_float_cast = |s: &str| {
                            s.contains("(double)") || s.contains("(float)") || s.contains("(long double)")
                        };
                        let is_float_call = |s: &str| {
                            s.split_once('(').is_some_and(|(fname, _)| {
                                self.knowledge
                                    .func_return_types
                                    .get(fname.trim())
                                    .is_some_and(|rt| rt.contains("double") || rt.contains("float") || rt.contains("lua_Number"))
                            })
                        };
                        let is_float_div = op == "/"
                            && (is_float_cast
                                || l_is_float_cast
                                || has_c_float_cast(raw_rtxt)
                                || has_c_float_cast(raw_ltxt)
                                || has_cpp_float_cast(raw_rtxt)
                                || has_cpp_float_cast(raw_ltxt)
                                || has_float_lit(rtxt)
                                || has_float_lit(ltxt)
                                || has_float_math(rtxt)
                                || has_float_math(ltxt)
                                || is_float_var(rtxt)
                                || is_float_var(ltxt)
                                || is_float_call(rtxt)
                                || is_float_call(ltxt));
                        let mut rtxt = rtxt;
                        for ccast in ["static_cast<", "reinterpret_cast<", "const_cast<"] {
                            if let Some(rest) = rtxt.strip_prefix(ccast) {
                                if let Some(gt) = rest.find(">(") {
                                    if let Some(inner) = rest[gt + 2..].strip_suffix(')') {
                                        rtxt = inner.trim();
                                    }
                                }
                            }
                        }
                        let rtxt_no_arrow = rtxt.replace("->", ".");
                        let is_complex_div_expr = rtxt.is_empty()
                            || rtxt_no_arrow.contains(['+', '-', '*', '/', '%', '&', '|', '^', '?', ':', ' ']);
                        let is_stmt_fragment = rtxt.starts_with("if(")
                            || rtxt.starts_with("if ")
                            || rtxt.starts_with("while(")
                            || rtxt.starts_with("for(")
                            || rtxt.starts_with("switch(")
                            || rtxt.starts_with("return")
                            || rtxt.contains('\n');
                        let is_path_concat = op == "/"
                            && (rtxt.starts_with('"')
                                || rtxt.ends_with('"')
                                || ltxt.contains('"')
                                || rtxt.contains(".filename()")
                                || rtxt.contains(".parent_path()")
                                || rtxt.contains(".stem()")
                                || rtxt.contains(".extension()")
                                || ltxt.contains(".parent_path()")
                                || ltxt.contains("GetDataDir"));
                        if !is_float_div && !is_complex_div_expr && !is_stmt_fragment && !is_path_concat {
                            let rv = self.knowledge.eval_const(rtxt).unwrap_or(NO_INT_VAL);
                            let is_nonzero_const = rv != NO_INT_VAL && rv != 0;
                            let is_unsigned_plus_pos = self.is_expr_proven_positive(rtxt)
                                || is_nonzero_add_one(rtxt)
                                || self.is_known_nonzero_expr(rtxt)
                                || self.is_known_nonzero_expr(raw_rtxt);
                            let guarded = if is_nonzero_const
                                || is_unsigned_plus_pos
                                || self.active_null_guards.contains(rtxt)
                                || self.active_null_guards.contains(raw_rtxt)
                                || self.active_bounds_guards.contains(rtxt)
                            {
                                1
                            } else {
                                0
                            };
                            let rsym = self.b.intern(rtxt).0;
                            self.b.add_guard_meta(GuardMeta {
                                const_val: rv,
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                var_sym: rsym,
                                aux_sym: u32::MAX,
                                kind: 3,
                                is_guarded: guarded,
                                _pad: [0; 6],
                            });
                        }
                    }
                    self.visit_expr(r, nid, false);
                }
                if let Some(saved) = short_circuit_saved {
                    self.active_null_guards = saved;
                }
                Some(nid)
            }
            "update_expression" => {
                let op_txt = e.child_by_field_name("operator").map(|o| self.text(o).trim()).unwrap_or("++");
                let op_sym = self.b.intern(if op_txt == "--" { "--" } else { "++" });
                let nid = self.b.add_node(
                    NodeKind::UnaryOp,
                    NodeFlags::NONE,
                    op_sym,
                    SymbolId::NONE,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                if let Some(arg) = e.child_by_field_name("argument") {
                    let arg_txt = self.text(arg).trim();
                    if !arg_txt.is_empty() {
                        let asym = self.b.intern(arg_txt).0;
                        self.b.add_guard_meta(GuardMeta {
                            const_val: 3,
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            var_sym: asym,
                            aux_sym: u32::MAX,
                            kind: 7,
                            is_guarded: 0,
                            _pad: [0; 6],
                        });
                    }
                    self.visit_expr(arg, nid, true);
                }
                Some(nid)
            }
            "pointer_expression" => {
                let op = e
                    .child_by_field_name("operator")
                    .map(|o| self.text(o))
                    .unwrap_or("");
                let op_sym = self.b.intern(op);
                let nid = self.b.add_node(
                    NodeKind::UnaryOp,
                    NodeFlags::NONE,
                    op_sym,
                    SymbolId::NONE,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                if let Some(arg) = e.child_by_field_name("argument") {
                    if op == "*" {
                        let mut inner_arg = arg;
                        while inner_arg.kind() == "parenthesized_expression" {
                            if let Some(ch0) = inner_arg.named_child(0) {
                                inner_arg = ch0;
                            } else {
                                break;
                            }
                        }
                        if inner_arg.kind() == "binary_expression" {
                            let bop = inner_arg
                                .child_by_field_name("operator")
                                .map(|o| self.text(o).trim())
                                .unwrap_or("");
                            if bop == "+" {
                                if let (Some(bl), Some(br)) = (
                                    inner_arg.child_by_field_name("left"),
                                    inner_arg.child_by_field_name("right"),
                                ) {
                                    let b_txt = self.text(bl).trim();
                                    let i_txt = self.text(br).trim();
                                    if is_simple_ident(b_txt) && !i_txt.is_empty() {
                                        let bsym = self.b.intern(b_txt).0;
                                        let isym = self.b.intern(i_txt).0;
                                        let cval = self.knowledge.eval_const(i_txt).unwrap_or(NO_INT_VAL);
                                        self.b.add_guard_meta(GuardMeta {
                                            const_val: cval,
                                            node_id: nid.0,
                                            enclosing_fn: self.current_fn,
                                            var_sym: bsym,
                                            aux_sym: isym,
                                            kind: 1,
                                            is_guarded: 0,
                                            _pad: [0; 6],
                                        });
                                    }
                                }
                            }
                        }
                        let tgt = self.text(arg).trim();
                        if !tgt.is_empty() {
                            let guarded = if self.active_null_guards.contains(tgt) { 1 } else { 0 };
                            let tsym = self.b.intern(tgt).0;
                            self.b.add_guard_meta(GuardMeta {
                                const_val: 0,
                                node_id: nid.0,
                                enclosing_fn: self.current_fn,
                                var_sym: tsym,
                                aux_sym: u32::MAX,
                                kind: 2,
                                is_guarded: guarded,
                                _pad: [0; 6],
                            });
                        }
                    }
                    if op == "&" {
                        let a_txt = self.text(arg).trim();
                        self.uninit_locals.remove(a_txt);
                    }
                    if let Some(sn) = self.visit_expr(arg, nid, op == "&") {
                        self.b.add_edge(EdgeLayer::DataFlow, sn, nid);
                    }
                }
                Some(nid)
            }
            "identifier" => {
                let name = self.text(e);
                let sym = self.b.intern(name);
                // A field named bare inside a method is `this->field`, a member access as Clang has it.
                let kind = if self.method_fields.contains(name) && !self.local_decls.contains_key(name) {
                    NodeKind::MemberExpr
                } else {
                    NodeKind::Identifier
                };
                let nid = self.b.add_node(
                    kind,
                    NodeFlags::NONE,
                    sym,
                    SymbolId::NONE,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                if let Some(&dn) = self.local_decls.get(name) {
                    self.b.add_edge(EdgeLayer::DataFlow, dn, nid);
                    if !is_write && self.current_fn != u32::MAX && self.uninit_locals.contains(name) {
                        self.b.add_guard_meta(GuardMeta {
                            const_val: 0,
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            var_sym: sym.0,
                            aux_sym: u32::MAX,
                            kind: 14,
                            is_guarded: 0,
                            _pad: [0; 6],
                        });
                    }
                }
                if self.global_vars.contains(name) {
                    self.b.add_global_access(GlobalAccessMeta {
                        access_node: nid.0,
                        enclosing_fn: self.current_fn,
                        var_sym: sym.0,
                        rhs_fn_sym: u32::MAX,
                        is_write: if is_write { 1 } else { 0 },
                        is_global: 1,
                        _pad: [0; 6],
                    });
                }
                Some(nid)
            }
            "field_expression" => {
                let txt = self.text(e);
                let sym = self.b.intern(txt);
                let nid = self.b.add_node(
                    NodeKind::MemberExpr,
                    NodeFlags::NONE,
                    sym,
                    SymbolId::NONE,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                if let Some(arg) = e.child_by_field_name("argument") {
                    if txt.contains("->") {
                        let base_s = self.text(arg).trim();
                        let guarded = if self.active_null_guards.contains(base_s) { 1 } else { 0 };
                        let bsym = self.b.intern(base_s).0;
                        self.b.add_guard_meta(GuardMeta {
                            const_val: 0,
                            node_id: nid.0,
                            enclosing_fn: self.current_fn,
                            var_sym: bsym,
                            aux_sym: sym.0,
                            kind: 2,
                            is_guarded: guarded,
                            _pad: [0; 6],
                        });
                    }
                    if let Some(bn) = self.visit_expr(arg, nid, is_write) {
                        self.b.add_edge(EdgeLayer::DataFlow, bn, nid);
                    }
                }
                Some(nid)
            }
            "delete_expression" => {
                let raw_del = self.text(e).trim();
                let is_arr_del = raw_del.contains("delete[]")
                    || raw_del
                        .strip_prefix("::")
                        .unwrap_or(raw_del)
                        .strip_prefix("delete")
                        .is_some_and(|rest| rest.trim_start().starts_with('['));
                let del_sym = self.b.intern(if is_arr_del { "delete[]" } else { "delete" });
                let nid = self.b.add_node(
                    NodeKind::CallExpr,
                    NodeFlags::NONE,
                    del_sym,
                    SymbolId::NONE,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                let mut target_txt = String::new();
                let mut deleted_class = None;
                let mut c = e.walk();
                for ch in e.named_children(&mut c) {
                    let t = self.text(ch).trim();
                    if !t.is_empty() {
                        target_txt = t.trim_matches(|ch| ch == '(' || ch == ')').trim().to_string();
                    }
                    if let Some(ty) = self.expr_type(ch) {
                        let cls = short_type(&clean_type_name(&ty)).to_string();
                        if ty.ends_with('*') && self.is_class(&cls) {
                            deleted_class = Some(cls);
                        }
                    }
                    self.visit_expr(ch, nid, false);
                }
                if let Some(cls) = deleted_class {
                    let span = self.span(e);
                    if !is_arr_del && self.has_virtual_dtor(&cls) {
                        let name = format!("{}::~{}", cls, cls);
                        self.emit_named_call(&name, parent, span, NodeFlags::IS_IMPLICIT | NodeFlags::IS_INDIRECT);
                    } else {
                        let mut effects = Vec::new();
                        self.dtor_effects(&cls, 0, &mut effects);
                        for d in effects {
                            self.emit_named_call(&d, parent, span, NodeFlags::IS_IMPLICIT);
                        }
                    }
                }
                if !target_txt.is_empty() {
                    let vsym = self.b.intern(&target_txt).0;
                    self.b.add_guard_meta(GuardMeta {
                        const_val: if is_arr_del { 1 } else { 0 }, // 0=scalar delete, 1=delete[]
                        node_id: nid.0,
                        enclosing_fn: self.current_fn,
                        var_sym: vsym,
                        aux_sym: del_sym.0,
                        kind: 4,
                        is_guarded: 0,
                        _pad: [0; 6],
                    });
                }
                Some(nid)
            }
            "cast_expression" => {
                let v = e.child_by_field_name("value")?;
                let ty = e.child_by_field_name("type").map(|t| overload::pretty_type(self.text(t))).unwrap_or_default();
                let tsym = if ty.is_empty() { SymbolId::NONE } else { self.b.intern(&ty) };
                let nid = self.b.add_node(NodeKind::CastExpr, NodeFlags::NONE, tsym, tsym, self.span(e));
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                // The cast is in the AST; the value flows on as before the cast was a node, so the
                // value-flow passes still see the casted expression itself.
                let vn = self.visit_expr(v, nid, is_write);
                if let Some(vn) = vn {
                    self.b.add_edge(EdgeLayer::DataFlow, vn, nid);
                }
                vn.or(Some(nid))
            }
            "subscript_expression" => {
                let sym = self.b.intern(self.text(e).trim());
                let nid = self.b.add_node(NodeKind::ArraySubscript, NodeFlags::NONE, sym, SymbolId::NONE, self.span(e));
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                if let Some(arr) = e.child_by_field_name("argument") {
                    if let Some(an) = self.visit_expr(arr, nid, is_write) {
                        self.b.add_edge(EdgeLayer::DataFlow, an, nid);
                    }
                }
                if let Some(idx) = e.child_by_field_name("indices").or_else(|| e.child_by_field_name("index")) {
                    let mut ic = idx.walk();
                    let indices: Vec<Node<'_>> = if idx.kind() == "subscript_argument_list" {
                        idx.named_children(&mut ic).collect()
                    } else {
                        vec![idx]
                    };
                    for i in indices {
                        self.visit_expr(i, nid, false);
                    }
                }
                Some(nid)
            }
            "new_expression" if e.child_by_field_name("declarator").is_none() => {
                let ty = e.child_by_field_name("type").map(|t| self.text(t)).unwrap_or("");
                let cls = short_type(&clean_type_name(ty)).to_string();
                if !self.is_class(&cls) {
                    let mut c = e.walk();
                    let mut last = None;
                    for ch in e.named_children(&mut c) {
                        if let Some(n) = self.visit_expr(ch, parent, false) {
                            last = Some(n);
                        }
                    }
                    return last;
                }
                if let Some(pl) = e.child_by_field_name("placement") {
                    let mut pc = pl.walk();
                    for ch in pl.named_children(&mut pc) {
                        self.visit_expr(ch, parent, false);
                    }
                }
                let args: Vec<Node<'_>> = e
                    .child_by_field_name("arguments")
                    .map(|a| {
                        let mut ac = a.walk();
                        a.named_children(&mut ac).collect()
                    })
                    .unwrap_or_default();
                let span = self.span(e);
                self.emit_construction(&cls, &args, parent, span).first().copied()
            }
            "unary_expression" => {
                let raw_u = self.text(e).trim();
                let op = e
                    .child_by_field_name("operator")
                    .map(|o| self.text(o).trim())
                    .unwrap_or("");
                if op == "-"
                    && e.child_by_field_name("argument")
                        .is_some_and(|a| a.kind() == "number_literal")
                    && raw_u.len() <= 20
                {
                    let sym = self.b.intern(raw_u);
                    let nid = self.b.add_node(
                        NodeKind::Literal,
                        NodeFlags::NONE,
                        sym,
                        SymbolId::NONE,
                        self.span(e),
                    );
                    self.b.add_edge(EdgeLayer::Ast, parent, nid);
                    Some(nid)
                } else {
                    let op_sym = if !op.is_empty() {
                        self.b.intern(op)
                    } else {
                        SymbolId::NONE
                    };
                    let nid = self.b.add_node(
                        NodeKind::UnaryOp,
                        NodeFlags::NONE,
                        op_sym,
                        SymbolId::NONE,
                        self.span(e),
                    );
                    self.b.add_edge(EdgeLayer::Ast, parent, nid);
                    if let Some(arg) = e.child_by_field_name("argument") {
                        self.visit_expr(arg, nid, false);
                    }
                    Some(nid)
                }
            }
            "number_literal" | "string_literal" | "char_literal" | "null" | "nullptr" | "true" | "false" => {
                let sym = if e.kind() == "string_literal" {
                    self.b.intern(self.text(e).trim_matches('"'))
                } else if matches!(e.kind(), "null" | "nullptr") {
                    self.b.intern("NULL")
                } else if matches!(e.kind(), "number_literal" | "true" | "false") {
                    let t = self.text(e).trim();
                    if t.len() <= 16 {
                        self.b.intern(t)
                    } else {
                        SymbolId::NONE
                    }
                } else {
                    SymbolId::NONE
                };
                let lty = match self.literal_type(e) {
                    Some(t) => self.b.intern(t),
                    None => SymbolId::NONE,
                };
                let nid = self.b.add_node(
                    NodeKind::Literal,
                    NodeFlags::NONE,
                    sym,
                    lty,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                Some(nid)
            }
            _ => {
                let mut c = e.walk();
                let mut last = None;
                for ch in e.named_children(&mut c) {
                    if let Some(n) = self.visit_expr(ch, parent, false) {
                        last = Some(n);
                    }
                }
                last
            }
        }
    }
    fn emit_ptr_assign_constraints(&mut self, site_nid: u32, lhs_raw: &str, rhs_raw: &str) {
        let lhs = lhs_raw.trim();
        let rhs = rhs_raw.trim();
        if lhs.is_empty() || rhs.is_empty() {
            return;
        }
        // `*p = q` -> Store (`kind = 3`)
        if let Some(l_deref) = lhs.strip_prefix('*') {
            let l_base = l_deref.trim();
            let r_base = rhs.trim_start_matches('&').trim();
            if is_simple_ident(l_base) && is_simple_ident(r_base) {
                let lsym = self.b.intern(l_base).0;
                let rsym = self.b.intern(r_base).0;
                self.b.add_ptr_constraint(PtrConstraint {
                    node_id: site_nid,
                    enclosing_fn: self.current_fn,
                    lhs_sym: lsym,
                    rhs_sym: rsym,
                    field_sym: u32::MAX,
                    kind: 3,
                    _pad: [0; 3],
                });
            }
            return;
        }

        let clean_rhs = rhs.trim_start_matches('&').trim();
        // `obj->cb = func_name` or `fp = func_name` -> AddrOf (`kind = 0`)
        if !self.local_decls.contains_key(clean_rhs)
            && (self.knowledge.known_funcs.contains(clean_rhs)
                || self.func_nodes.contains_key(clean_rhs))
        {
            let canon_lhs = canonical_callee_name(lhs, &self.var_types, self.knowledge);
            let lsym = self.b.intern(&canon_lhs).0;
            let rsym = self.b.intern(clean_rhs).0;
            self.b.add_global_access(GlobalAccessMeta {
                access_node: site_nid,
                enclosing_fn: self.current_fn,
                var_sym: lsym,
                rhs_fn_sym: rsym,
                is_write: 1,
                is_global: 0,
                _pad: [0; 6],
            });
            self.b.add_ptr_constraint(PtrConstraint {
                node_id: site_nid,
                enclosing_fn: self.current_fn,
                lhs_sym: lsym,
                rhs_sym: rsym,
                field_sym: u32::MAX,
                kind: 0,
                _pad: [0; 3],
            });
            return;
        }

        // `s->field = rhs` or `s.field = rhs` -> FieldStore (`kind = 6`)
        if let Some((base, fld)) = lhs.rsplit_once("->").or_else(|| lhs.rsplit_once('.')) {
            let b = base.trim();
            let f = fld.trim();
            let r = clean_rhs;
            if is_simple_ident(b) && is_simple_ident(f) && is_simple_ident(r) {
                let bsym = self.b.intern(b).0;
                let fsym = self.b.intern(f).0;
                let rsym = self.b.intern(r).0;
                self.b.add_ptr_constraint(PtrConstraint {
                    node_id: site_nid,
                    enclosing_fn: self.current_fn,
                    lhs_sym: bsym,
                    rhs_sym: rsym,
                    field_sym: fsym,
                    kind: 6,
                    _pad: [0; 3],
                });
            }
            return;
        }

        if !is_simple_ident(lhs) {
            return;
        }
        let lsym = self.b.intern(lhs).0;

        // `p = &x` -> AddrOf (`kind = 0`)
        if let Some(addr_tgt) = rhs.strip_prefix('&') {
            let t = addr_tgt.trim();
            if is_simple_ident(t) {
                let rsym = self.b.intern(t).0;
                self.b.add_ptr_constraint(PtrConstraint {
                    node_id: site_nid,
                    enclosing_fn: self.current_fn,
                    lhs_sym: lsym,
                    rhs_sym: rsym,
                    field_sym: u32::MAX,
                    kind: 0,
                    _pad: [0; 3],
                });
            }
            return;
        }

        // `p = *q` -> Load (`kind = 2`)
        if let Some(load_tgt) = rhs.strip_prefix('*') {
            let t = load_tgt.trim();
            if is_simple_ident(t) {
                let rsym = self.b.intern(t).0;
                self.b.add_ptr_constraint(PtrConstraint {
                    node_id: site_nid,
                    enclosing_fn: self.current_fn,
                    lhs_sym: lsym,
                    rhs_sym: rsym,
                    field_sym: u32::MAX,
                    kind: 2,
                    _pad: [0; 3],
                });
            }
            return;
        }

        // `p = s->field` or `p = s.field` -> Field (`kind = 5`)
        if let Some((base, fld)) = rhs.rsplit_once("->").or_else(|| rhs.rsplit_once('.')) {
            let b = base.trim();
            let f = fld.trim();
            if is_simple_ident(b) && is_simple_ident(f) {
                let rsym = self.b.intern(b).0;
                let fsym = self.b.intern(f).0;
                self.b.add_ptr_constraint(PtrConstraint {
                    node_id: site_nid,
                    enclosing_fn: self.current_fn,
                    lhs_sym: lsym,
                    rhs_sym: rsym,
                    field_sym: fsym,
                    kind: 5,
                    _pad: [0; 3],
                });
            }
            return;
        }

        // `q = p` -> Copy (`kind = 1`)
        if is_simple_ident(rhs)
            && (self.local_decls.contains_key(rhs)
                || self.global_vars.contains(rhs)
                || self.var_types.contains_key(rhs))
        {
            let rsym = self.b.intern(rhs).0;
            self.b.add_ptr_constraint(PtrConstraint {
                node_id: site_nid,
                enclosing_fn: self.current_fn,
                lhs_sym: lsym,
                rhs_sym: rsym,
                field_sym: u32::MAX,
                kind: 1,
                _pad: [0; 3],
            });
        }
    }

    fn is_expr_proven_positive(&self, raw_in: &str) -> bool {
        let t = raw_in.trim().trim_matches('(').trim_matches(')').trim();
        if let Some((l, r)) = t.split_once('+') {
            let l = l.trim();
            let r = r.trim();
            if let Some(c) = self.knowledge.eval_const(r) {
                if c > 0 {
                    if self.raw_var_types.get(l).is_some_and(|ty| is_unsigned_type(ty, self.knowledge)) {
                        return true;
                    }
                    if self.knowledge.eval_const(l).is_some_and(|lv| lv >= 0) {
                        return true;
                    }
                }
            }
            if let Some(c) = self.knowledge.eval_const(l) {
                if c > 0 && self.raw_var_types.get(r).is_some_and(|ty| is_unsigned_type(ty, self.knowledge)) {
                    return true;
                }
            }
        }
        false
    }
}

fn is_simple_ident(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn find_child_kind<'a>(n: Node<'a>, target: &str) -> Option<Node<'a>> {
    let mut c = n.walk();
    for ch in n.named_children(&mut c) {
        if ch.kind() == target {
            return Some(ch);
        }
        if let Some(found) = find_child_kind(ch, target) {
            return Some(found);
        }
    }
    None
}

fn find_child_kind_or_self<'a>(n: Node<'a>, target: &str) -> Option<Node<'a>> {
    if n.kind() == target {
        return Some(n);
    }
    find_child_kind(n, target)
}

fn extract_declarator_name(n: Node<'_>, src: &[u8]) -> String {
    if matches!(n.kind(), "identifier" | "field_identifier" | "qualified_identifier" | "destructor_name" | "operator_name") {
        return std::str::from_utf8(&src[n.start_byte()..n.end_byte()])
            .unwrap_or("")
            .to_string();
    }
    if let Some(d) = n.child_by_field_name("declarator") {
        let s = extract_declarator_name(d, src);
        if !s.is_empty() {
            return s;
        }
    }
    let mut c = n.walk();
    for ch in n.named_children(&mut c) {
        if matches!(
            ch.kind(),
            "identifier"
                | "field_identifier"
                | "qualified_identifier"
                | "destructor_name"
                | "operator_name"
                | "pointer_declarator"
                | "reference_declarator"
                | "array_declarator"
                | "function_declarator"
                | "parenthesized_declarator"
                | "init_declarator"
        ) {
            let s = extract_declarator_name(ch, src);
            if !s.is_empty() {
                return s;
            }
        }
    }
    String::new()
}

fn is_noreturn_call_stmt(n: Node<'_>, src: &[u8]) -> bool {
    if n.kind() == "call_expression" {
        if let Some(fn_n) = n.child_by_field_name("function") {
            let name = std::str::from_utf8(&src[fn_n.start_byte()..fn_n.end_byte()])
                .unwrap_or("")
                .trim();
            if matches!(name, "ereport" | "elog" | "ereport_domain") {
                if let Some(args) = n.child_by_field_name("arguments") {
                    let atxt = std::str::from_utf8(&src[args.start_byte()..args.end_byte()])
                        .unwrap_or("")
                        .trim_start_matches('(')
                        .trim();
                    let first_arg = atxt.split(',').next().unwrap_or("").trim();
                    if matches!(first_arg, "ERROR" | "FATAL" | "PANIC") {
                        return true;
                    }
                }
            }
            return matches!(
                name,
                "exit"
                    | "_exit"
                    | "_Exit"
                    | "abort"
                    | "quick_exit"
                    | "thrd_exit"
                    | "pthread_exit"
                    | "longjmp"
                    | "siglongjmp"
                    | "err"
                    | "errx"
                    | "verr"
                    | "verrx"
                    | "die"
                    | "fatal"
                    | "panic"
            ) || name.ends_with("_errx")
                || name.ends_with("_fatal")
                || name.ends_with("_die")
                || name.ends_with("_panic")
                || name.ends_with("_abort");
        }
    }
    false
}

fn quick_scan_fn_names(src: &str) -> FxHashSet<String> {
    let mut out = FxHashSet::default();
    for line in src.lines() {
        let t = line.trim();
        if t.starts_with('#') || t.starts_with("//") || t.starts_with('*') {
            continue;
        }
        if let Some(lp) = t.find('(') {
            let before = t[..lp].trim();
            if let Some(name) = before.split_whitespace().last() {
                let clean = name.trim_start_matches('*');
                if !clean.is_empty()
                    && !matches!(clean, "if" | "for" | "while" | "switch" | "return" | "sizeof")
                    && clean
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    out.insert(clean.to_string());
                }
            }
        }
    }
    out
}

fn looks_like_cpp_header(src: &str) -> bool {
    for line in src.lines().take(400) {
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


fn extract_base_ident(s: &str) -> &str {
    let mut cur = s.trim();
    loop {
        if let Some(rest) = cur.strip_prefix('*').or_else(|| cur.strip_prefix('&')) {
            cur = rest.trim();
        } else if cur.starts_with('(') && cur.ends_with(')') && cur.len() >= 2 {
            cur = cur[1..cur.len() - 1].trim();
        } else {
            break;
        }
    }
    let end = cur
        .bytes()
        .position(|b| !(b.is_ascii_alphanumeric() || b == b'_'))
        .unwrap_or(cur.len());
    &cur[..end]
}

fn strip_parens_and_cast(mut s: &str) -> (&str, bool) {
    let mut is_float_cast = false;
    loop {
        s = s.trim();
        if s.starts_with('(') && s.ends_with(')') {
            let mut depth = 0i32;
            let mut wraps_all = true;
            for (i, ch) in s.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 && i + 1 < s.len() {
                            wraps_all = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if wraps_all {
                s = &s[1..s.len() - 1];
                continue;
            }
        }
        if s.starts_with('(') {
            if let Some(close) = s.find(')') {
                let cast_ty = s[1..close].trim();
                let rest = s[close + 1..].trim();
                if !cast_ty.is_empty()
                    && !rest.is_empty()
                    && !cast_ty.contains('+')
                    && !cast_ty.contains('-')
                    && !cast_ty.contains('/')
                    && !cast_ty.contains('%')
                {
                    if matches!(
                        cast_ty,
                        "float" | "double" | "float_t" | "double_t" | "long double"
                    ) || cast_ty.contains("float")
                        || cast_ty.contains("double")
                    {
                        is_float_cast = true;
                    }
                    s = rest;
                    continue;
                }
            }
        }
        break;
    }
    (s.trim(), is_float_cast)
}

fn is_nonzero_add_one(expr: &str) -> bool {
    let t = expr.trim();
    if let Some((lhs, rhs)) = t.rsplit_once('+') {
        let r = rhs
            .trim()
            .trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
        if let Ok(v) = r.parse::<i64>() {
            if v > 0 {
                let l = lhs.trim();
                if l.contains("LOAD")
                    || l.contains("len")
                    || l.contains("size")
                    || l.contains("count")
                    || l.contains("sizeof")
                {
                    return true;
                }
            }
        }
    }
    false
}


#[cfg(test)]
mod v1_tests {
    use super::*;

    #[test]
    fn raii_lock_guard_dtor_cfg_and_divzero_cast_norm() {
        let dir = std::env::temp_dir().join("cpg_v1_fuzzy_test");
        let _ = fs::create_dir_all(&dir);
        let cpp = r#"
class GuardedRes {
public:
    ~GuardedRes() {}
};
int mtx;
int work(int a, int b) {
    std::lock_guard<std::mutex> lk(mtx);
    GuardedRes r;
    double d = a / (double)0x2000;
    int q = a / _NFDBITS;
    return (int)d + q + b;
}
"#;
        let fpath = dir.join("raii_test.cpp");
        fs::write(&fpath, cpp).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec!["clang++".into(), "-DFEATURE_ON=1".into()],
        };
        let ext = FuzzyExtractor::new(&dir, &[cmd.clone()]);
        assert_eq!(ext.knowledge.int_consts.get("FEATURE_ON"), Some(&1));
        let shard = ext.extract(&cmd, 0).unwrap();
        // lock_guard must emit lock (is_unlock=0) and scope-exit unlock (is_unlock=1)
        assert!(shard.lock_events.iter().any(|e| e.is_unlock == 0));
        assert!(shard.lock_events.iter().any(|e| e.is_unlock == 1));
        // Custom class with ~GuardedRes must synthesize CallExpr `GuardedRes::~GuardedRes`
        let has_dtor_call = (0..shard.num_nodes()).any(|i| {
            shard.node_kind[i] == NodeKind::CallExpr.as_u8()
                && shard.symbol_str(shard.node_sym[i].0).contains("~GuardedRes")
        });
        assert!(has_dtor_call, "expected synthetic ~GuardedRes CFG call");
        // Float division `(double)0x2000` skipped; `_NFDBITS` is non-zero const (guarded=1)
        for gm in &shard.guard_metas {
            if gm.kind == 3 {
                assert_eq!(gm.is_guarded, 1, "expected _NFDBITS division to be guarded");
            }
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn clang_parity_do_while_zero_loop_update_and_cpp_overload() {
        let code_c = r#"
#include <stdlib.h>
#define RET_IF(c) do { if (c) { return; } } while (0)
struct S { int x; int **arr; int n; };
void f(struct S *s) {
    struct S *p = (struct S *)malloc(sizeof(*p));
    RET_IF(p == NULL);
    p->x = 1;
    for (int i = 0; i < s->n; i++) {
        free(s->arr[i]);
    }
    free(s->arr);
}
"#;
        let dir = std::env::temp_dir().join("cpg_fuzzy_parity_v20_test");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("sample.c");
        std::fs::write(&file, code_c).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: file.clone(),
            arguments: vec!["clang".into(), "-c".into(), file.to_string_lossy().to_string()],
        };
        let ext = FuzzyExtractor::new(&dir, std::slice::from_ref(&cmd));
        let shard = ext.extract(&cmd, 0).unwrap();
        // `p->x = 1` must be guarded via `do { if (p == NULL) return; } while (0)`
        let deref_p = shard.guard_metas.iter().find(|g| g.kind == 2 && shard.symbol_str(g.var_sym) == "p");
        assert!(deref_p.is_some_and(|g| g.is_guarded == 1), "do-while(0) guard must propagate to p->x");
        // `i++` must emit Reassign (kind=7)
        let upd_i = shard.guard_metas.iter().any(|g| g.kind == 7 && shard.symbol_str(g.var_sym) == "i");
        assert!(upd_i, "for-loop update i++ must emit Reassign guard meta");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn clang_parity_sizeof_shortcircuit_mop_and_do_while_macro() {
        let dir = std::env::temp_dir().join("cpg_v11_parity_test");
        let _ = fs::create_dir_all(&dir);
        let src = r#"
#include <stdlib.h>
#include <string.h>
#define zmemzero(dest, len) memset(dest, 0, len)
#define CLEAR_HASH(s) \
    do { \
        zmemzero(s, 64); \
    } while (0)

void f(size_t nitems, size_t size, int cond) {
    int *p = (int*)malloc(sizeof(*p));
    if (size && (nitems * size) / size != nitems) {
        return;
    }
    if (cond) {
        if (!p) return;
    }
    *p = 42;
    CLEAR_HASH(p);
    free(p);
}
"#;
        let fpath = dir.join("parity_test.c");
        fs::write(&fpath, src).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec!["clang".into()],
        };
        let ext = FuzzyExtractor::new(&dir, &[cmd.clone()]);
        let shard = ext.extract(&cmd, 0).unwrap();
        // 1. sizeof(*p) must NOT be recorded as an unguarded Deref (kind=2)
        let derefs: Vec<_> = shard
            .guard_metas
            .iter()
            .filter(|g| g.kind == 2 && shard.symbol_str(g.var_sym) == "p")
            .collect();
        assert_eq!(derefs.len(), 1, "only `*p = 42` should be a deref, not `sizeof(*p)`");
        // 2. Meet-Over-Paths: `if (cond) { if (!p) return; }` does NOT guard `*p = 42` on else path
        assert_eq!(derefs[0].is_guarded, 0, "MOP intersection must not treat one-branch null guard as dominating");
        // 3. Short-circuit `size && ... / size` MUST be guarded
        let divs: Vec<_> = shard
            .guard_metas
            .iter()
            .filter(|g| g.kind == 3 && shard.symbol_str(g.var_sym) == "size")
            .collect();
        assert_eq!(divs.len(), 1);
        assert_eq!(divs[0].is_guarded, 1, "short-circuit `size &&` must guard division by `size`");
        // 4. Multi-pass `CLEAR_HASH(p)` -> `zmemzero(p, 64)` -> `memset(p, 0, 64)`
        let has_memset = shard
            .call_sites
            .iter()
            .any(|cs| shard.symbol_str(cs.callee_sym) == "memset");
        assert!(has_memset, "CLEAR_HASH -> zmemzero -> memset multi-pass macro expansion must succeed");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn extracts_macro_and_cast_fn_ptr_init_bindings() {
        let dir = std::env::temp_dir().join("cpg_fuzzy_init_fnptr_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let src = r#"
#include <stdlib.h>
#define internal_malloc malloc
#define internal_free free
#define internal_realloc realloc

typedef struct internal_hooks {
    void *(*allocate)(size_t size);
    void (*deallocate)(void *pointer);
    void *(*reallocate)(void *pointer, size_t size);
} internal_hooks;

static internal_hooks global_hooks = {
    (void *(*)(size_t))internal_malloc,
    internal_free,
    internal_realloc
};

void *make_buf(size_t n) {
    return global_hooks.allocate(n);
}
"#;
        let fpath = dir.join("hooks.c");
        fs::write(&fpath, src).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec!["clang".into()],
        };
        let ext = FuzzyExtractor::new(&dir, &[cmd.clone()]);
        let shard = ext.extract(&cmd, 0).unwrap();

        let fn_bindings: Vec<(String, String, String)> = shard
            .init_bindings
            .iter()
            .filter(|b| b.is_func_ptr == 1)
            .map(|b| {
                (
                    shard.symbol_str(b.table_sym).to_string(),
                    shard.symbol_str(b.field_sym).to_string(),
                    shard.symbol_str(b.val_sym).to_string(),
                )
            })
            .collect();

        assert!(
            fn_bindings.iter().any(|(t, f, v)| t == "global_hooks" && f == "allocate" && v == "malloc"),
            "expected global_hooks.allocate -> malloc InitBinding, got {:?}",
            fn_bindings
        );
        assert!(
            fn_bindings.iter().any(|(t, f, v)| t == "global_hooks" && f == "deallocate" && v == "free"),
            "expected global_hooks.deallocate -> free InitBinding, got {:?}",
            fn_bindings
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn guards_mul_factor_ternary_and_unsigned_wraparound_div() {
        let dir = std::env::temp_dir().join("cpg_fuzzy_mul_wrap_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let src = r#"
#define l_unlikely(x) (__builtin_expect(((x) != 0), 0))
#define l_castS2U(i) ((unsigned)(i))

unsigned mul_ternary(unsigned nitems, unsigned size, unsigned read_n) {
    unsigned len = nitems * size;
    return len ? read_n / size : 0;
}

int wrap_div(int m, int n) {
    if (l_unlikely(l_castS2U(n) + 1u <= 1u)) {
        return 0;
    } else {
        return m / n;
    }
}
"#;
        let fpath = dir.join("div_guards.c");
        fs::write(&fpath, src).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec!["clang".into()],
        };
        let ext = FuzzyExtractor::new(&dir, &[cmd.clone()]);
        let shard = ext.extract(&cmd, 0).unwrap();

        let div_size = shard
            .guard_metas
            .iter()
            .find(|g| g.kind == 3 && shard.symbol_str(g.var_sym) == "size");
        assert!(div_size.is_some_and(|g| g.is_guarded == 1), "len ? .../size must be guarded via active_mul_factors");

        let div_n = shard
            .guard_metas
            .iter()
            .find(|g| g.kind == 3 && shard.symbol_str(g.var_sym) == "n");
        assert!(div_n.is_some_and(|g| g.is_guarded == 1), "l_unlikely(l_castS2U(n) + 1u <= 1u) must guard m / n");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn custom_zmalloc_does_not_match_std_malloc_heap_constraint() {
        let dir = std::env::temp_dir().join("cpg_fuzzy_zmalloc_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let src = r#"
void *zmalloc(unsigned long size);
void *malloc(unsigned long size);
void test_allocs(void) {
    char *a = (char*)zmalloc(16);
    char *b = (char*)malloc(16);
    a[0] = 1;
    b[0] = 1;
}
"#;
        let fpath = dir.join("alloc.c");
        fs::write(&fpath, src).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec!["clang".into()],
        };
        let ext = FuzzyExtractor::new(&dir, &[cmd.clone()]);
        let shard = ext.extract(&cmd, 0).unwrap();
        let heap_vars: Vec<String> = shard
            .ptr_constraints
            .iter()
            .filter(|pc| pc.kind == 4)
            .map(|pc| shard.symbol_str(pc.lhs_sym).to_string())
            .collect();
        assert!(!heap_vars.iter().any(|v| v == "a"), "zmalloc must not produce nullable heap@ constraint");
        assert!(heap_vars.iter().any(|v| v == "b"), "malloc must produce heap@ constraint");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn early_return_if_emits_negated_path_cond_for_fallthrough() {
        let dir = std::env::temp_dir().join("cpg_fuzzy_early_ret_pathcond_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let src = r#"
#include <string.h>
int copy_bounded(const char *src, unsigned long explen) {
    char dbuf[18];
    if (explen > 17)
        return -1;
    memcpy(dbuf, src, explen);
    return 0;
}
"#;
        let fpath = dir.join("hsts_like.c");
        fs::write(&fpath, src).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec!["clang".into()],
        };
        let ext = FuzzyExtractor::new(&dir, &[cmd.clone()]);
        let shard = ext.extract(&cmd, 0).unwrap();

        // op: 0=LT, 1=LE, 2=GT, 3=GE; fallthrough must have LE (op=1) const_val=17, NOT GT/GE
        let has_le_17 = shard.path_conds.iter().any(|pc| {
            shard.symbol_str(pc.lhs_sym) == "explen" && pc.op == 1 && pc.const_val == 17 && pc.is_true_branch == 0
        });
        let has_gt_17 = shard.path_conds.iter().any(|pc| {
            shard.symbol_str(pc.lhs_sym) == "explen" && pc.op == 2 && pc.const_val == 17
        });
        assert!(has_le_17, "early-return `if (explen > 17) return;` must emit `explen <= 17` for fallthrough");
        assert!(!has_gt_17, "early-return `if (explen > 17) return;` must not leak `explen > 17` onto fallthrough");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn recognizes_local_fn_ptr_and_star_member_indirect_calls() {
        let dir = std::env::temp_dir().join("cpg_fuzzy_fnptr_norm_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let src = r#"
typedef int (*writer_fn)(int);
typedef struct {
    writer_fn writer;
} DumpState;

int my_writer(int x) { return x + 1; }

int run_cb(writer_fn cb, DumpState *D, int v) {
    D->writer = cb;
    int a = cb(v);
    int b = (*D->writer)(a);
    return b;
}
"#;
        let fpath = dir.join("fnptr.c");
        fs::write(&fpath, src).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec!["clang".into()],
        };
        let ext = FuzzyExtractor::new(&dir, &[cmd.clone()]);
        let shard = ext.extract(&cmd, 0).unwrap();

        let indirect_callees: Vec<String> = shard
            .call_sites
            .iter()
            .filter(|cs| cs.is_indirect == 1)
            .map(|cs| shard.symbol_str(cs.callee_sym).to_string())
            .collect();
        assert!(
            indirect_callees.iter().any(|c| c == "cb"),
            "local/param callback call `cb(v)` must be marked indirect, got {:?}",
            indirect_callees
        );
        assert!(
            indirect_callees.iter().any(|c| c.ends_with("writer")),
            "`(*D->writer)(a)` must normalize `(*...)` and be marked indirect, got {:?}",
            indirect_callees
        );
        assert!(
            shard.ptr_constraints.iter().any(|pc| pc.kind == 6 && shard.symbol_str(pc.field_sym) == "writer" && shard.symbol_str(pc.rhs_sym) == "cb"),
            "`D->writer = cb` must emit FieldStore PtrConstraint"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn extracts_direct_fn_ptr_param_declarator_and_marks_indirect() {
        let dir = std::env::temp_dir().join("cpg_fuzzy_paren_decl_test");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let src = r#"
static int traverse(int (*cb)(void *, int), void *d) {
    return cb(d, 1);
}
"#;
        let fpath = dir.join("trav.c");
        fs::write(&fpath, src).unwrap();
        let cmd = CompileCommand {
            directory: dir.clone(),
            file: fpath.clone(),
            arguments: vec!["clang".into()],
        };
        let ext = FuzzyExtractor::new(&dir, &[cmd.clone()]);
        let shard = ext.extract(&cmd, 0).unwrap();

        let has_cb_param = (0..shard.num_nodes()).any(|i| {
            shard.node_kind[i] == NodeKind::ParamDecl.as_u8()
                && shard.symbol_str(shard.node_sym[i].0) == "cb"
        });
        assert!(has_cb_param, "ParamDecl `cb` must be extracted from `int (*cb)(void *, int)`");
        let has_indirect_cb = shard.call_sites.iter().any(|cs| {
            cs.is_indirect == 1 && shard.symbol_str(cs.callee_sym) == "cb"
        });
        assert!(has_indirect_cb, "`cb(d, 1)` must be marked indirect");
        let _ = fs::remove_dir_all(&dir);
    }
}
