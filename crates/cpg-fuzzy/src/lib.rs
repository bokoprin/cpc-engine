//! Compiler-Free High-Precision C/C++ Extractor (`cpg-fuzzy`).
//! Embeds Tree-sitter C/C++ + Project-Wide Header/Enum/Macro Preprocessor (`ProjectKnowledge`)
//! directly in-process in Rust — zero external compiler, zero subprocess spawns, 100% parallel.

pub mod builtins;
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
                fcmd.arguments.push("__cpg_fuzzy_v20__".to_string());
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
            knowledge: &self.knowledge,
            b: &mut builder,
            current_fn: u32::MAX,
            current_fn_name: String::new(),
            current_switch_cond: SymbolId::NONE,
            lock_seq: 0,
            local_decls: FxHashMap::default(),
            var_types: FxHashMap::default(),
            raw_var_types: FxHashMap::default(),
            global_vars: FxHashSet::default(),
            func_nodes: FxHashMap::default(),
            func_overloads: FxHashMap::default(),
            active_null_guards: FxHashSet::default(),
            active_bounds_guards: FxHashSet::default(),
            active_mul_factors: FxHashMap::default(),
            pending_calls: Vec::new(),
            raii_scopes: Vec::new(),
            current_record: None,
            current_record_bases: Vec::new(),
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

        // Wire intra-TU direct calls (avoiding false self-loops on overloaded C++ methods)
        let mut overloaded_callers: FxHashSet<(u32, String)> = FxHashSet::default();
        for &(_, caller_fn, ref cname) in &ctx.pending_calls {
            if ctx.func_overloads.get(cname).is_some_and(|v| v.len() > 1) {
                overloaded_callers.insert((caller_fn, cname.clone()));
            }
        }
        for &(call_nid, caller_fn, ref cname) in &ctx.pending_calls {
            if let Some(ov) = ctx.func_overloads.get(cname) {
                if ov.len() > 1 {
                    if let Some(&target) = ov
                        .iter()
                        .find(|&&t| t.0 != caller_fn && !overloaded_callers.contains(&(t.0, cname.clone())))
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
    knowledge: &'a ProjectKnowledge,
    b: &'a mut TuShardBuilder,
    current_fn: u32,
    current_fn_name: String,
    current_switch_cond: SymbolId,
    lock_seq: u32,
    local_decls: FxHashMap<String, NodeId>,
    var_types: FxHashMap<String, String>,
    raw_var_types: FxHashMap<String, String>,
    global_vars: FxHashSet<String>,
    func_nodes: FxHashMap<String, NodeId>,
    func_overloads: FxHashMap<String, Vec<NodeId>>,
    active_null_guards: FxHashSet<String>,
    active_bounds_guards: FxHashSet<String>,
    active_mul_factors: FxHashMap<String, Vec<String>>,
    pending_calls: Vec<(NodeId, u32, String)>,
    raii_scopes: Vec<Vec<(u32, u32, u8, String, Option<u32>)>>,
    current_record: Option<String>,
    current_record_bases: Vec<String>,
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
            "namespace_definition" | "linkage_specification" | "declaration_list"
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

        let saved_rec = self.current_record.replace(name.to_string());
        let saved_bases = std::mem::replace(&mut self.current_record_bases, bases);

        let mut c = body.walk();
        for ch in body.named_children(&mut c) {
            self.visit_record_member(ch, nid, name);
        }

        self.current_record = saved_rec;
        self.current_record_bases = saved_bases;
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
            let base_key = self.b.intern(&format!("{}::{}", base, short_method)).0;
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
            if let Some(binfo) = self.knowledge.record_layouts.get(&base) {
                for gb in &binfo.base_classes {
                    if !seen.contains(gb) {
                        bases_to_visit.push(gb.clone());
                    }
                }
            }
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
        } else {
            raw_fn_name.clone()
        };
        let ret_ty = n
            .child_by_field_name("type")
            .map(|t| self.text(t))
            .unwrap_or("");
        let raw_text = self.text(n);
        let mut flags = NodeFlags::IS_DEFINITION;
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
            let usr_sym = self.b.intern(&format!("{}#{}", scoped_fn, param_arity)).0;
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
                if !mth.starts_with('~') && mth != cls && (is_virt_or_override || has_base) {
                    self.emit_vtable_bindings(cls, mth, &fn_name, fn_nid.0);
                }
            }
        }

        let saved_fn = self.current_fn;
        let saved_fn_name = std::mem::replace(&mut self.current_fn_name, scoped_fn);
        let saved_locals = std::mem::take(&mut self.local_decls);
        let saved_null = std::mem::take(&mut self.active_null_guards);
        let saved_bounds = std::mem::take(&mut self.active_bounds_guards);
        let saved_mul = std::mem::take(&mut self.active_mul_factors);
        self.current_fn = fn_nid.0;
        if let Some((cls, _)) = fn_name.rsplit_once("::") {
            self.var_types.insert("this".to_string(), cls.to_string());
        } else if let Some(ref cls) = self.current_record {
            if !cls.is_empty() {
                self.var_types.insert("this".to_string(), cls.clone());
            }
        }

        // Extract parameters
        if let Some(params) = find_child_kind(decl, "parameter_list") {
            let mut c = params.walk();
            for p in params.named_children(&mut c) {
                if p.kind() == "parameter_declaration" {
                    let pname = extract_declarator_name(p, self.src);
                    let pty = p
                        .child_by_field_name("type")
                        .map(|t| self.text(t))
                        .unwrap_or("");
                    if !pname.is_empty() {
                        let psym = self.b.intern(&pname);
                        let ptysym = if pty.is_empty() {
                            SymbolId::NONE
                        } else {
                            self.b.intern(pty)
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

        if let Some(body) = n.child_by_field_name("body") {
            self.visit_stmt(body, fn_nid, &[fn_nid], None);
        }

        self.current_fn = saved_fn;
        self.current_fn_name = saved_fn_name;
        self.local_decls = saved_locals;
        self.active_null_guards = saved_null;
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
                            .is_some_and(|r| r.has_dtor));
                if ch.kind() == "function_declarator" && !is_cpp_ctor_decl {
                    let fname = extract_declarator_name(ch, self.src);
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
                let tysym = if ty_str.is_empty() {
                    SymbolId::NONE
                } else {
                    self.b.intern(ty_str)
                };
                let vnid = self
                    .b
                    .add_node(NodeKind::VarDecl, flags, vsym, tysym, self.span(ch));
                self.b.add_edge(EdgeLayer::Ast, parent, vnid);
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
                    let has_dtor = rk != 0
                        || self
                            .knowledge
                            .record_layouts
                            .get(&clean_ty)
                            .is_some_and(|r| r.has_dtor);
                    if has_dtor {
                        let mut lock_sym_opt: Option<u32> = None;
                        if rk == 2 {
                            let decl_txt = self.text(ch);
                            if let Some(lp) = decl_txt.find('(') {
                                if let Some(rp) = decl_txt[lp + 1..].find(')') {
                                    let inner = decl_txt[lp + 1..lp + 1 + rp]
                                        .split(',')
                                        .next()
                                        .unwrap_or("")
                                        .trim()
                                        .trim_start_matches('&')
                                        .trim();
                                    if !inner.is_empty() {
                                        let lsym = self.b.intern(inner).0;
                                        lock_sym_opt = Some(lsym);
                                        let seq = self.lock_seq;
                                        self.lock_seq += 1;
                                        self.b.add_lock_event(LockEventMeta {
                                            node_id: vnid.0,
                                            enclosing_fn: self.current_fn,
                                            lock_sym: lsym,
                                            api_sym: tysym.0,
                                            seq_order: seq,
                                            is_unlock: 0,
                                            _pad: [0; 3],
                                        });
                                    }
                                }
                            }
                        }
                        if let Some(scope) = self.raii_scopes.last_mut() {
                            scope.push((vsym.0, tysym.0, rk, clean_ty.clone(), lock_sym_opt));
                        }
                    }
                }
                if !clean_ty.is_empty() {
                    self.var_types.insert(vname.clone(), clean_ty.clone());
                    self.raw_var_types.insert(vname.clone(), ty_str.to_string());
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

                if ch.kind() == "init_declarator" {
                    if let Some(val) = ch.child_by_field_name("value") {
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
                            if Self::has_std_alloc_call(vtxt) {
                                let hsym = self.b.intern(&format!(
                                    "heap@{}:{}",
                                    self.tu_file_id,
                                    vnid.0
                                ));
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
                            if self.active_null_guards.contains(vtxt) {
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
        if depth > 4 {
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
                let desig = ch.child_by_field_name("designator").map(|d| self.text(d).trim_start_matches('.').to_string()).unwrap_or_default();
                let v = ch.child_by_field_name("value").unwrap_or(ch);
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
                let mut seen = [String::new(), String::new(), String::new(), String::new()];
                for step in 0..4 {
                    if let Some(exp) = self.knowledge.macros.get(&cur) {
                        let next = Self::strip_init_fn_expr(exp);
                        if !Self::is_simple_c_ident(next) || next == cur || seen[..step].iter().any(|s| s == next) {
                            break;
                        }
                        seen[step] = cur;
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
        match st.kind() {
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
                                let dtor_name = format!("{}::~{}", cty, cty);
                                let dsym = self.b.intern(&dtor_name);
                                let dnid = self.b.add_node(
                                    NodeKind::CallExpr,
                                    NodeFlags::NONE,
                                    dsym,
                                    SymbolId::NONE,
                                    exit_span,
                                );
                                self.b.add_edge(EdgeLayer::Ast, nid, dnid);
                                self.connect_cfg(&cur, dnid);
                                self.pending_calls.push((dnid, self.current_fn, dtor_name));
                                cur = vec![dnid];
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
                    self.active_null_guards.insert(g.clone());
                }
                let then_node = st.child_by_field_name("consequence");
                let then_exits = then_node
                    .map(|t| self.visit_stmt(t, nid, &[nid], Some(nid)))
                    .unwrap_or_else(|| vec![nid]);
                let then_exited = then_exits.is_empty();
                let then_out_guards = self.active_null_guards.clone();

                self.active_null_guards = base_null.clone();
                for g in &else_null {
                    self.active_null_guards.insert(g.clone());
                }
                let else_node = st.child_by_field_name("alternative");
                let else_exits = else_node
                    .map(|e| self.visit_stmt(e, nid, &[nid], Some(nid)))
                    .unwrap_or_else(|| vec![nid]);
                let else_exited = else_node.is_some() && else_exits.is_empty();
                if let Some(cond) = cond_opt {
                    if then_exited && else_node.is_none() {
                        // Early-exit `if (cond) return;`: fallthrough path takes `!cond`
                        self.emit_fuzzy_path_conds(cond, nid.0, nid.0, false);
                    } else {
                        if !then_exited {
                            self.emit_fuzzy_path_conds(cond, nid.0, nid.0, true);
                        }
                        if else_node.is_some() && !else_exited {
                            self.emit_fuzzy_path_conds(cond, nid.0, nid.0, false);
                        }
                    }
                }
                let else_out_guards = self.active_null_guards.clone();

                if then_exited && !else_exited {
                    self.active_null_guards = else_out_guards;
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
                if let Some(init) = st.child_by_field_name("initializer") {
                    self.visit_stmt(init, nid, &[nid], Some(nid));
                    let itxt = self.text(init);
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
                if let Some(cond) = st.child_by_field_name("condition") {
                    let mut then_g = Vec::new();
                    let mut else_g = Vec::new();
                    self.extract_fuzzy_guards(cond, nid.0, &mut then_g, &mut else_g);
                    for g in then_g {
                        self.active_null_guards.insert(g);
                    }
                    self.emit_fuzzy_path_conds(cond, nid.0, nid.0, true);
                    self.visit_expr(cond, nid, false);
                }
                if let Some(body) = st.child_by_field_name("body") {
                    let exits = self.visit_stmt(body, nid, &[nid], Some(nid));
                    if let Some(upd) = st.child_by_field_name("update") {
                        self.visit_expr(upd, nid, false);
                    }
                    for e in exits {
                        self.b.add_edge(EdgeLayer::Cfg, e, nid);
                    }
                }
                self.active_null_guards = saved_null;
                vec![nid]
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
                let mut exits = Vec::new();
                if let Some(body) = st.child_by_field_name("body") {
                    exits.extend(self.visit_stmt(body, nid, &[nid], cdg_ctrl));
                }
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
                        if let Some(cbody) = ch.child_by_field_name("body") {
                            exits.extend(self.visit_stmt(cbody, cnid, &[cnid], cdg_ctrl));
                        }
                    }
                }
                exits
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
                let mut c = st.walk();
                for ch in st.named_children(&mut c) {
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
                let mut ret_prev = nid;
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
                        let dtor_name = format!("{}::~{}", cty, cty);
                        let dsym = self.b.intern(&dtor_name);
                        let dnid = self.b.add_node(
                            NodeKind::CallExpr,
                            NodeFlags::NONE,
                            dsym,
                            SymbolId::NONE,
                            self.span(st),
                        );
                        self.b.add_edge(EdgeLayer::Ast, nid, dnid);
                        self.b.add_edge(EdgeLayer::Cfg, ret_prev, dnid);
                        self.pending_calls.push((dnid, self.current_fn, dtor_name));
                        ret_prev = dnid;
                    }
                }
                Vec::new() // Terminates CFG!
            }
            "break_statement" | "continue_statement" | "goto_statement" => Vec::new(),
            "declaration" => {
                if let Some(nid) = self.visit_declaration(st, parent, false) {
                    self.connect_cfg(prev_cfg, nid);
                    if let Some(c) = cdg_ctrl {
                        self.b.add_edge(EdgeLayer::Cdg, c, nid);
                    }
                    vec![nid]
                } else {
                    prev_cfg.to_vec()
                }
            }
            "expression_statement" => {
                let mut c = st.walk();
                let mut cur = prev_cfg.to_vec();
                let mut is_noreturn = false;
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
            if matches!(r, "NULL" | "0" | "nullptr") {
                if l.contains(['<', '>', '=', '!', '&', '|']) {
                    self.extract_guards_from_text(l, if_nid, then_null, else_null);
                } else {
                    self.push_guard_with_factors(l, then_null);
                }
            } else if matches!(l, "NULL" | "0" | "nullptr") {
                if r.contains(['<', '>', '=', '!', '&', '|']) {
                    self.extract_guards_from_text(r, if_nid, then_null, else_null);
                } else {
                    self.push_guard_with_factors(r, then_null);
                }
            }
        } else if let Some((l, r)) = raw.split_once("==") {
            let (l, r) = (l.trim(), r.trim());
            if matches!(r, "NULL" | "0" | "nullptr") {
                self.push_guard_with_factors(l, else_null);
            } else if matches!(l, "NULL" | "0" | "nullptr") {
                self.push_guard_with_factors(r, else_null);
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
            if let Some(v) = self.knowledge.eval_const(r_clean) {
                if v <= 0 {
                    else_null.push(l.to_string());
                } else if v == 1 {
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
        } else if let Some((l, r)) = raw.split_once('>') {
            let (l, r) = (l.trim(), r.trim());
            if self.knowledge.eval_const(r).is_some_and(|v| v >= 0) {
                self.push_guard_with_factors(l, then_null);
            }
        } else if let Some((l, r)) = raw.split_once('<') {
            let (l, r) = (l.trim(), r.trim());
            let r_clean = r.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
            if self.knowledge.eval_const(l).is_some_and(|v| v >= 0) {
                self.push_guard_with_factors(r, then_null);
            } else if let Some(v) = self.knowledge.eval_const(r_clean) {
                if v <= 0 {
                    else_null.push(l.to_string());
                } else if v == 2 {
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
        } else if raw.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '-' || c == '>') {
            self.push_guard_with_factors(raw, then_null);
        }
    }

    fn emit_fuzzy_path_conds(&mut self, cond: Node<'_>, branch_nid: u32, target_nid: u32, is_true: bool) {
        let raw = self.text(cond).trim().trim_matches('(').trim_matches(')').trim();
        if let Some((lhs, rhs)) = raw.split_once("&&") {
            if is_true {
                self.parse_single_cond_text(lhs.trim(), branch_nid, target_nid, true);
                self.parse_single_cond_text(rhs.trim(), branch_nid, target_nid, true);
            }
            return;
        }
        if let Some((lhs, rhs)) = raw.split_once("||") {
            if !is_true {
                self.parse_single_cond_text(lhs.trim(), branch_nid, target_nid, false);
                self.parse_single_cond_text(rhs.trim(), branch_nid, target_nid, false);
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
                let is_indirect = raw_callee.contains("->")
                    || raw_callee.contains('.')
                    || raw_callee.contains('[')
                    || raw_callee.starts_with("(*");
                let norm_callee = Self::strip_fn_ptr_deref(raw_callee);
                let mut callee_clean = canonical_callee_name(norm_callee, &self.var_types, self.knowledge);
                let is_indirect = if is_indirect
                    && callee_clean.contains("::")
                    && (raw_callee.contains("const_cast")
                        || raw_callee.contains("static_cast")
                        || raw_callee.starts_with("this->")
                        || self.func_nodes.contains_key(&callee_clean)
                        || self.knowledge.known_funcs.contains(&callee_clean))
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
                    if let Some(ref rec) = self.current_record {
                        let qual = format!("{}::{}", rec, callee_clean);
                        if self.func_nodes.contains_key(&qual) || self.knowledge.known_funcs.contains(&qual) {
                            callee_clean = qual;
                        }
                    } else if let Some((cls, _)) = self.current_fn_name.rsplit_once("::") {
                        let qual = format!("{}::{}", cls, callee_clean);
                        if self.func_nodes.contains_key(&qual) || self.knowledge.known_funcs.contains(&qual) {
                            callee_clean = qual;
                        }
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

                let is_input_src = matches!(
                    callee_clean.as_str(),
                    "read" | "recv" | "recvfrom" | "fread" | "fgets" | "recv_msg" | "xQueueReceive"
                );

                if let Some(args) = e.child_by_field_name("arguments") {
                    let mut c = args.walk();
                    for (idx, a) in args.named_children(&mut c).enumerate() {
                        let atxt = self.text(a).trim().trim_start_matches('&').trim();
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
                        let anid_opt = self.visit_expr(a, nid, false);
                        self.b.add_call_arg(CallArgMeta {
                            arg_int: aint,
                            call_node: nid.0,
                            arg_node: anid_opt.map(|x| x.0).unwrap_or(nid.0),
                            arg_sym: asym,
                            arg_index: idx as u16,
                            _pad: [0; 2],
                        });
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

                if !is_indirect {
                    self.pending_calls.push((nid, self.current_fn, callee_clean.clone()));
                    let upper_callee = callee_clean.to_ascii_uppercase();
                    if matches!(
                        upper_callee.as_str(),
                        "ASSERT" | "MG_ASSERT" | "TIXMLASSERT" | "XMLASSERT" | "CHECK" | "DCHECK" | "G_ASSERT"
                    ) {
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
                Some(nid)
            }
            "assignment_expression" => {
                let op_sym = self.b.intern("=");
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

                if !lhs_txt.starts_with('*') && !lhs_txt.is_empty() {
                    let rhs_raw_str = self.text(rhs).trim();
                    let assign_state: i64 = if matches!(rhs_raw_str, "NULL" | "0" | "nullptr") {
                        0 // assigned NULL
                    } else if rhs_raw_str.starts_with('&') || rhs_raw_str.starts_with('"') {
                        1 // proven non-null
                    } else if Self::has_std_alloc_call(rhs_raw_str) {
                        2 // freshly heap-allocated (nullable)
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
                    if assign_state == 1 || self.active_null_guards.contains(rhs_txt) {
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
                            s.contains('.')
                                && s.chars().next().is_some_and(|c| c.is_ascii_digit())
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
                        let is_float_div = op == "/"
                            && (is_float_cast
                                || l_is_float_cast
                                || has_cpp_float_cast(raw_rtxt)
                                || has_cpp_float_cast(raw_ltxt)
                                || has_float_lit(rtxt)
                                || has_float_lit(ltxt)
                                || has_float_math(rtxt)
                                || has_float_math(ltxt)
                                || is_float_var(rtxt)
                                || is_float_var(ltxt));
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
                        if !is_float_div && !is_complex_div_expr && !is_stmt_fragment {
                            let rv = self.knowledge.eval_const(rtxt).unwrap_or(NO_INT_VAL);
                            let is_nonzero_const = rv != NO_INT_VAL && rv != 0;
                            let is_unsigned_plus_pos = self.is_expr_proven_positive(rtxt)
                                || is_nonzero_add_one(rtxt);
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
                let op_sym = self.b.intern("++");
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
                    if let Some(sn) = self.visit_expr(arg, nid, false) {
                        self.b.add_edge(EdgeLayer::DataFlow, sn, nid);
                    }
                }
                Some(nid)
            }
            "identifier" => {
                let name = self.text(e);
                let sym = self.b.intern(name);
                let nid = self.b.add_node(
                    NodeKind::Identifier,
                    NodeFlags::NONE,
                    sym,
                    SymbolId::NONE,
                    self.span(e),
                );
                self.b.add_edge(EdgeLayer::Ast, parent, nid);
                if let Some(&dn) = self.local_decls.get(name) {
                    self.b.add_edge(EdgeLayer::DataFlow, dn, nid);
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
            "cast_expression" => {
                if let Some(v) = e.child_by_field_name("value") {
                    self.visit_expr(v, parent, is_write)
                } else {
                    None
                }
            }
            "number_literal" | "string_literal" | "char_literal" => {
                let sym = if e.kind() == "string_literal" {
                    self.b.intern(self.text(e).trim_matches('"'))
                } else {
                    SymbolId::NONE
                };
                let nid = self.b.add_node(
                    NodeKind::Literal,
                    NodeFlags::NONE,
                    sym,
                    SymbolId::NONE,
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
    if matches!(n.kind(), "identifier" | "field_identifier" | "qualified_identifier") {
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
                | "pointer_declarator"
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
                    | "__assert_fail"
                    | "uv_fatal_error"
            );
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
