//! Embedded ultra-fast project-wide C/C++ header scanner & mini-preprocessor.
//! Scans all `.h`/`.hpp` files in parallel (typically 1-5 ms) to recover compiler-grade
//! macro constants, enum integer values, and struct/typedef field maps without an external compiler.

use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Default)]
pub struct FieldInfo {
    pub name: String,
    pub ty: String,
    pub offset_bytes: u64,
    pub size_bytes: u32,
}

#[derive(Debug, Clone, Default)]
pub struct RecordInfo {
    pub name: String,
    pub base_class: Option<String>,
    pub size_bytes: u64,
    pub align_bytes: u32,
    pub has_dtor: bool,
    pub is_union: bool,
    pub fields: Vec<FieldInfo>,
}

#[derive(Debug, Clone, Default)]
pub struct FuncMacro {
    pub params: Vec<String>,
    pub body: String,
}

#[derive(Debug, Clone, Default)]
pub struct ProjectKnowledge {
    /// Object-like `#define NAME VALUE` -> raw replacement text
    pub macros: FxHashMap<String, String>,
    /// Function-like `#define NAME(a, b) BODY`
    pub func_macros: FxHashMap<String, FuncMacro>,
    /// Evaluated integer constants from `#define` and `enum { A = 0, B, ... }`
    pub int_consts: FxHashMap<String, i64>,
    /// Typedef alias -> target type string (`typedef struct foo bar_t;` -> `bar_t` -> `foo`)
    pub typedef_map: FxHashMap<String, String>,
    /// Struct/typedef field name -> owning struct type name(s) (for canonical `StructType::field`)
    pub field_to_struct: FxHashMap<String, String>,
    pub struct_fields: FxHashMap<String, Vec<String>>,
    /// Detailed record layouts (size, alignment, base class, destructor, field offsets)
    pub record_layouts: FxHashMap<String, RecordInfo>,
    /// Function name -> return type (cleaned)
    pub func_return_types: FxHashMap<String, String>,
    /// Function name -> parameter names in order
    pub func_param_names: FxHashMap<String, Vec<String>>,
    /// Known function names across project headers/sources (for distinguishing fn-ptr initializers)
    pub known_funcs: rustc_hash::FxHashSet<String>,
}

impl ProjectKnowledge {
    /// Scans all headers and sources under `root` in parallel to build `ProjectKnowledge`.
    pub fn scan_project(root: &Path, source_files: &[PathBuf]) -> Self {
        let mut scan_files: Vec<PathBuf> = source_files.to_vec();
        collect_headers(root, &mut scan_files);
        scan_files.sort();
        scan_files.dedup();

        let partials: Vec<ProjectKnowledge> = scan_files
            .par_iter()
            .filter_map(|p| fs::read_to_string(p).ok())
            .map(|text| scan_text(&text))
            .collect();

        let mut merged = ProjectKnowledge::default();
        for part in partials {
            merged.macros.extend(part.macros);
            merged.func_macros.extend(part.func_macros);
            merged.int_consts.extend(part.int_consts);
            merged.typedef_map.extend(part.typedef_map);
            merged.field_to_struct.extend(part.field_to_struct);
            merged.struct_fields.extend(part.struct_fields);
            merged.record_layouts.extend(part.record_layouts);
            merged.func_return_types.extend(part.func_return_types);
            merged.func_param_names.extend(part.func_param_names);
            merged.known_funcs.extend(part.known_funcs);
        }
        // Second pass: resolve multi-hop macro constants using full merged table
        let keys: Vec<String> = merged.macros.keys().cloned().collect();
        for k in keys {
            if !merged.int_consts.contains_key(&k) {
                if let Some(v) = merged.eval_const_expr(&k, 0) {
                    merged.int_consts.insert(k, v);
                }
            }
        }
        merged
    }

    pub fn resolve_typedef(&self, ty: &str) -> String {
        let mut cur = ty
            .replace("const ", "")
            .replace("volatile ", "")
            .replace("struct ", "")
            .replace("union ", "")
            .replace('*', "")
            .trim()
            .to_string();
        for _ in 0..8 {
            if let Some(next) = self.typedef_map.get(&cur) {
                if next == &cur {
                    break;
                }
                cur = next.clone();
            } else {
                break;
            }
        }
        cur
    }

    pub fn eval_const(&self, expr: &str) -> Option<i64> {
        self.eval_const_expr(expr, 0)
    }

    pub fn eval_const_expr(&self, expr: &str, depth: usize) -> Option<i64> {
        if depth > 8 || expr.len() > 256 {
            return None;
        }
        let mut s = expr.trim().to_string();
        if s.is_empty() {
            return None;
        }
        // Simple token-safe single-pass function-like macro expansion `MAX(a, b)`
        if let Some(lp) = s.find('(') {
            if s.ends_with(')') {
                let mname = s[..lp].trim();
                if let Some(fm) = self.func_macros.get(mname) {
                    let arg_str = &s[lp + 1..s.len() - 1];
                    let args: Vec<&str> = arg_str.split(',').map(|a| a.trim()).collect();
                    if args.len() == fm.params.len() && fm.body.len() <= 256 {
                        let expanded = expand_macro_tokens(&fm.body, &fm.params, &args);
                        if expanded.len() <= 512 {
                            if let Some(v) = self.eval_const_expr(&expanded, depth + 1) {
                                return Some(v);
                            }
                        }
                    }
                }
            }
        }
        // Strip outer matching parens
        while s.starts_with('(') && s.ends_with(')') {
            let inner = &s[1..s.len() - 1];
            let mut bal = 0i32;
            let mut valid = true;
            for ch in inner.chars() {
                if ch == '(' {
                    bal += 1;
                } else if ch == ')' {
                    bal -= 1;
                    if bal < 0 {
                        valid = false;
                        break;
                    }
                }
            }
            if valid && bal == 0 {
                s = inner.trim().to_string();
            } else {
                break;
            }
        }

        if let Some(v) = parse_c_int(&s) {
            return Some(v);
        }
        if let Some(&v) = self.int_consts.get(&s) {
            return Some(v);
        }
        if let Some(rep) = self.macros.get(&s) {
            return self.eval_const_expr(rep, depth + 1);
        }
        if let Some(after_so) = s.strip_prefix("sizeof") {
            let inner = after_so.trim().trim_start_matches('(').trim_end_matches(')').trim();
            if let Some(rec) = self.record_layouts.get(inner) {
                return Some(rec.size_bytes as i64);
            }
            if let Some(sz) = known_primitive_size(inner) {
                return Some(sz);
            }
            return None;
        }
        eval_arith_str(&s, self, depth)
    }
}

fn collect_headers(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if !matches!(name, ".git" | "build" | "target" | "doc" | "docs") {
                collect_headers(&p, out);
            }
        } else if let Some(ext) = p.extension().and_then(|e| e.to_str()) {
            if matches!(ext, "h" | "hpp" | "hh" | "hxx") {
                out.push(p);
            }
        }
    }
}

pub fn parse_c_int(s: &str) -> Option<i64> {
    let t = s.trim().trim_end_matches(|c| matches!(c, 'u' | 'U' | 'l' | 'L'));
    if t.is_empty() {
        return None;
    }
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        i64::from_str_radix(bin, 2).ok()
    } else {
        t.parse::<i64>().ok()
    }
}

fn scan_text(text: &str) -> ProjectKnowledge {
    let mut pk = ProjectKnowledge::default();
    let mut in_enum = false;
    let mut next_enum_val: i64 = 0;

    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with("//") || line.starts_with('*') {
            continue;
        }

        // 1. `#define NAME VALUE` or `#define NAME(a,b) BODY`
        if let Some(rest) = line.strip_prefix("#define").or_else(|| {
            line.strip_prefix('#')
                .map(|r| r.trim_start())
                .and_then(|r| r.strip_prefix("define"))
        }) {
            let rest = rest.trim();
            if let Some(lp) = rest.find('(') {
                let before_lp = &rest[..lp];
                if is_ident(before_lp) {
                    if let Some(rp) = rest[lp + 1..].find(')') {
                        let params_raw = &rest[lp + 1..lp + 1 + rp];
                        let body = rest[lp + 1 + rp + 1..]
                            .split("//")
                            .next()
                            .unwrap_or("")
                            .split("/*")
                            .next()
                            .unwrap_or("")
                            .trim();
                        if !body.is_empty() {
                            let params: Vec<String> = params_raw
                                .split(',')
                                .map(|p| p.trim().to_string())
                                .filter(|p| !p.is_empty())
                                .collect();
                            pk.func_macros.insert(
                                before_lp.to_string(),
                                FuncMacro {
                                    params,
                                    body: body.to_string(),
                                },
                            );
                        }
                        continue;
                    }
                }
            }
            if let Some((name, val)) = rest.split_once(char::is_whitespace) {
                if !name.contains('(') && is_ident(name) {
                    let val_clean = val.split("//").next().unwrap_or("").split("/*").next().unwrap_or("").trim();
                    if !val_clean.is_empty() {
                        pk.macros.insert(name.to_string(), val_clean.to_string());
                        if let Some(iv) = parse_c_int(val_clean.trim_matches('(').trim_matches(')')) {
                            pk.int_consts.insert(name.to_string(), iv);
                        }
                    }
                }
            }
            continue;
        }

        // 1b. Simple `typedef OLD NEW;`
        if line.starts_with("typedef ") && line.ends_with(';') && !line.contains('{') && !line.contains("(*") {
            let body = line.strip_prefix("typedef ").unwrap().trim_end_matches(';').trim();
            if let Some(last) = body.split_whitespace().last() {
                let alias = last.trim_start_matches('*').trim();
                let orig = body[..body.len().saturating_sub(last.len())]
                    .replace("struct ", "")
                    .replace("union ", "")
                    .replace("enum ", "")
                    .trim()
                    .to_string();
                if is_ident(alias) && !orig.is_empty() {
                    pk.typedef_map.insert(alias.to_string(), orig);
                }
            }
        }

        // 2. Enum value tracking (`enum { ST_IDLE = 0, ST_ACTIVE, ... };`)
        if line.contains("enum ") || line.starts_with("enum{") || line.starts_with("typedef enum") {
            if line.contains('{') {
                in_enum = true;
                next_enum_val = 0;
            }
        }
        if in_enum {
            let body = line.split('{').last().unwrap_or(line);
            let before_close = body.split('}').next().unwrap_or(body);
            for item in before_close.split(',') {
                let it = item.split("/*").next().unwrap_or("").split("//").next().unwrap_or("").trim();
                if it.is_empty() {
                    continue;
                }
                if let Some((k, v)) = it.split_once('=') {
                    let k = k.trim();
                    let v = v.trim();
                    if is_ident(k) {
                        if let Some(iv) = parse_c_int(v) {
                            pk.int_consts.insert(k.to_string(), iv);
                            next_enum_val = iv + 1;
                        }
                    }
                } else if is_ident(it) {
                    pk.int_consts.insert(it.to_string(), next_enum_val);
                    next_enum_val += 1;
                }
            }
            if line.contains('}') {
                in_enum = false;
            }
        }
    }

    // 3. Scan `typedef struct / struct / class / union` for positional initializer & layout estimation
    let mut in_struct = false;
    let mut cur_fields: Vec<String> = Vec::new();
    let mut cur_field_infos: Vec<FieldInfo> = Vec::new();
    let mut cur_offset: u64 = 0;
    let mut max_align: u32 = 1;
    let mut named_struct = String::new();
    let mut base_class: Option<String> = None;
    let mut has_dtor = false;
    let mut is_union = false;

    for raw_line in text.lines() {
        let line = raw_line.trim();
        let starts_rec = line.starts_with("typedef struct")
            || line.starts_with("struct ")
            || line.starts_with("class ")
            || line.starts_with("typedef union")
            || line.starts_with("union ");
        if starts_rec && line.contains('{') && !line.contains('}') {
            in_struct = true;
            cur_fields.clear();
            cur_field_infos.clear();
            cur_offset = 0;
            max_align = 1;
            has_dtor = false;
            is_union = line.contains("union");
            base_class = None;
            let header = line.split('{').next().unwrap_or(line);
            if let Some((_, base_part)) = header.split_once(':') {
                let bname = base_part
                    .replace("public", "")
                    .replace("protected", "")
                    .replace("private", "")
                    .trim()
                    .to_string();
                if !bname.is_empty() {
                    base_class = Some(bname);
                }
            }
            let clean_hdr = header.split(':').next().unwrap_or(header);
            let parts: Vec<&str> = clean_hdr.split_whitespace().collect();
            named_struct = if parts.len() >= 2
                && matches!(parts[0], "struct" | "class" | "union")
                && is_ident(parts[1])
            {
                parts[1].to_string()
            } else {
                String::new()
            };
            continue;
        }
        if in_struct {
            if let Some(after_brace) = line.strip_prefix('}') {
                let tname = after_brace.trim().trim_end_matches(';').trim();
                let total_size = if is_union {
                    cur_field_infos.iter().map(|f| f.size_bytes as u64).max().unwrap_or(1)
                } else {
                    let a = max_align.max(1) as u64;
                    (cur_offset + a - 1) & !(a - 1)
                }.max(1);

                let record_name = if is_ident(tname) {
                    tname.to_string()
                } else {
                    named_struct.clone()
                };

                if is_ident(tname) && !cur_fields.is_empty() {
                    pk.struct_fields.insert(tname.to_string(), cur_fields.clone());
                }
                if !named_struct.is_empty() && !cur_fields.is_empty() {
                    pk.struct_fields.insert(named_struct.clone(), cur_fields.clone());
                }
                if !record_name.is_empty() {
                    let info = RecordInfo {
                        name: record_name.clone(),
                        base_class: base_class.clone(),
                        size_bytes: total_size,
                        align_bytes: max_align,
                        has_dtor,
                        is_union,
                        fields: cur_field_infos.clone(),
                    };
                    pk.record_layouts.insert(record_name, info.clone());
                    if !named_struct.is_empty() {
                        pk.record_layouts.insert(named_struct.clone(), info);
                    }
                }
                in_struct = false;
                continue;
            }
            let clean = line.split("//").next().unwrap_or("").split("/*").next().unwrap_or("").trim();
            if clean.starts_with('~') {
                has_dtor = true;
            }
            if let Some(before_semi) = clean.strip_suffix(';') {
                if let Some(fp_start) = before_semi.find("(*") {
                    if let Some(fp_end) = before_semi[fp_start + 2..].find(')') {
                        let fname = before_semi[fp_start + 2..fp_start + 2 + fp_end].trim();
                        if is_ident(fname) {
                            let align = 8u32;
                            let off = if is_union { 0 } else { (cur_offset + 7) & !7 };
                            if !is_union { cur_offset = off + 8; }
                            max_align = max_align.max(align);
                            cur_fields.push(fname.to_string());
                            cur_field_infos.push(FieldInfo {
                                name: fname.to_string(),
                                ty: "fn_ptr".to_string(),
                                offset_bytes: off,
                                size_bytes: 8,
                            });
                        }
                    }
                } else if let Some(last) = before_semi.split_whitespace().last() {
                    let fname = last.trim_start_matches('*').split('[').next().unwrap_or("");
                    if is_ident(fname) {
                        let fty = before_semi[..before_semi.len().saturating_sub(last.len())].trim();
                        let is_ptr = last.starts_with('*') || fty.contains('*');
                        let arr_len = last
                            .split('[')
                            .nth(1)
                            .and_then(|s| s.split(']').next())
                            .and_then(|s| parse_c_int(s))
                            .unwrap_or(1)
                            .max(1) as u32;
                        let (elem_sz, align) = if is_ptr { (8u32, 8u32) } else { estimate_c_type_size_align(fty) };
                        let sz = elem_sz.saturating_mul(arr_len);
                        let a = align.max(1) as u64;
                        let off = if is_union { 0 } else { (cur_offset + a - 1) & !(a - 1) };
                        if !is_union { cur_offset = off + sz as u64; }
                        max_align = max_align.max(align);
                        cur_fields.push(fname.to_string());
                        cur_field_infos.push(FieldInfo {
                            name: fname.to_string(),
                            ty: fty.to_string(),
                            offset_bytes: off,
                            size_bytes: sz,
                        });
                    }
                }
            }
        }
    }

    // 4. Lightweight function signature scan (return type + parameter names)
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty()
            || line.starts_with('#')
            || line.starts_with("//")
            || line.starts_with('*')
            || line.starts_with("typedef ")
        {
            continue;
        }
        if let Some(lp) = line.find('(') {
            if let Some(rp) = line[lp + 1..].find(')') {
                let before = line[..lp].trim();
                let after_rp = line[lp + 1 + rp + 1..].trim();
                if !(after_rp.starts_with('{') || after_rp == ";" || after_rp.is_empty()) {
                    continue;
                }
                if let Some(raw_name) = before.split_whitespace().last() {
                    let fname = raw_name.trim_start_matches('*');
                    if !fname.is_empty()
                        && !matches!(fname, "if" | "for" | "while" | "switch" | "return" | "sizeof")
                        && fname.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == ':')
                    {
                        pk.known_funcs.insert(fname.to_string());
                        let ret_ty = before[..before.len().saturating_sub(raw_name.len())]
                            .replace("static ", "")
                            .replace("inline ", "")
                            .replace("extern ", "")
                            .trim()
                            .to_string();
                        if !ret_ty.is_empty() && !matches!(ret_ty.as_str(), "void" | "return") {
                            pk.func_return_types.insert(fname.to_string(), ret_ty);
                        }
                        let params_str = &line[lp + 1..lp + 1 + rp];
                        let pnames: Vec<String> = params_str
                            .split(',')
                            .filter_map(|p| {
                                let pt = p.trim();
                                if pt.is_empty() || pt == "void" {
                                    return None;
                                }
                                pt.split_whitespace()
                                    .last()
                                    .map(|x| x.trim_start_matches('*').split('[').next().unwrap_or("").to_string())
                                    .filter(|x| is_ident(x))
                            })
                            .collect();
                        if !pnames.is_empty() {
                            pk.func_param_names.insert(fname.to_string(), pnames);
                        }
                    }
                }
            }
        }
    }

    pk
}

fn is_ident(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => {
            chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        }
        _ => false,
    }
}

fn estimate_c_type_size_align(ty: &str) -> (u32, u32) {
    let t = ty.replace("const ", "").replace("volatile ", "").trim().to_string();
    match t.as_str() {
        "bool" | "_Bool" | "char" | "signed char" | "unsigned char" | "int8_t" | "uint8_t" => (1, 1),
        "short" | "unsigned short" | "int16_t" | "uint16_t" => (2, 2),
        "int" | "unsigned" | "unsigned int" | "int32_t" | "uint32_t" | "float" => (4, 4),
        "long" | "unsigned long" | "long long" | "unsigned long long" | "int64_t" | "uint64_t"
        | "double" | "size_t" | "ssize_t" | "ptrdiff_t" | "intptr_t" | "uintptr_t" => (8, 8),
        _ => (8, 8),
    }
}

fn expand_macro_tokens(body: &str, params: &[String], args: &[&str]) -> String {
    let mut out = String::with_capacity(body.len() + 32);
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let tok = &body[start..i];
            if let Some(idx) = params.iter().position(|p| p == tok) {
                out.push_str(args[idx]);
            } else {
                out.push_str(tok);
            }
        } else {
            out.push(c as char);
            i += 1;
        }
        if out.len() > 512 {
            break;
        }
    }
    out
}

fn known_primitive_size(ty: &str) -> Option<i64> {
    let t = ty.replace("const ", "").replace("volatile ", "").trim().to_string();
    match t.as_str() {
        "bool" | "_Bool" | "char" | "signed char" | "unsigned char" | "int8_t" | "uint8_t" => Some(1),
        "short" | "unsigned short" | "int16_t" | "uint16_t" => Some(2),
        "int" | "unsigned" | "unsigned int" | "int32_t" | "uint32_t" | "float" => Some(4),
        "long" | "unsigned long" | "long long" | "unsigned long long" | "int64_t" | "uint64_t"
        | "double" | "size_t" | "ssize_t" | "ptrdiff_t" | "intptr_t" | "uintptr_t" => Some(8),
        _ if t.ends_with('*') => Some(8),
        _ => None,
    }
}

fn find_top_level_op(s: &str, ops: &[&str]) -> Option<(usize, &'static str)> {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    // Scan right-to-left for left-associative binary operators outside parens
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        match bytes[i] {
            b')' => depth += 1,
            b'(' => depth -= 1,
            _ if depth == 0 => {
                for &op in ops {
                    let ob = op.as_bytes();
                    if i + 1 >= ob.len() && &bytes[i + 1 - ob.len()..=i] == ob {
                        let start = i + 1 - ob.len();
                        // Avoid splitting unary +/- or scientific notation or << vs <
                        if start == 0 {
                            continue;
                        }
                        if (op == "+" || op == "-")
                            && matches!(bytes[start - 1], b'+' | b'-' | b'*' | b'/' | b'<' | b'>' | b'&' | b'|' | b'^')
                        {
                            continue;
                        }
                        let static_op: &'static str = match op {
                            "<<" => "<<",
                            ">>" => ">>",
                            "+" => "+",
                            "-" => "-",
                            "*" => "*",
                            "/" => "/",
                            "%" => "%",
                            "|" => "|",
                            "&" => "&",
                            "^" => "^",
                            _ => "",
                        };
                        return Some((start, static_op));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn eval_arith_str(s: &str, pk: &ProjectKnowledge, depth: usize) -> Option<i64> {
    // Precedence (lowest to highest, split lowest first)
    let tiers: [&[&str]; 5] = [
        &["|"],
        &["^"],
        &["&"],
        &["<<", ">>"],
        &["+", "-"],
    ];
    for tier in tiers {
        if let Some((pos, op)) = find_top_level_op(s, tier) {
            let l = pk.eval_const_expr(&s[..pos], depth + 1)?;
            let r = pk.eval_const_expr(&s[pos + op.len()..], depth + 1)?;
            return match op {
                "|" => Some(l | r),
                "^" => Some(l ^ r),
                "&" => Some(l & r),
                "<<" => Some(l.wrapping_shl((r as u32) & 63)),
                ">>" => Some(l.wrapping_shr((r as u32) & 63)),
                "+" => l.checked_add(r),
                "-" => l.checked_sub(r),
                _ => None,
            };
        }
    }
    if let Some((pos, op)) = find_top_level_op(s, &["*", "/", "%"]) {
        let l = pk.eval_const_expr(&s[..pos], depth + 1)?;
        let r = pk.eval_const_expr(&s[pos + op.len()..], depth + 1)?;
        return match op {
            "*" => l.checked_mul(r),
            "/" if r != 0 => l.checked_div(r),
            "%" if r != 0 => l.checked_rem(r),
            _ => None,
        };
    }
    if let Some(rest) = s.strip_prefix('-') {
        return pk.eval_const_expr(rest, depth + 1)?.checked_neg();
    }
    if let Some(rest) = s.strip_prefix('~') {
        return Some(!pk.eval_const_expr(rest, depth + 1)?);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preproc_evaluates_const_expr_func_macro_and_typedef() {
        let src = r#"
#define BASE_SZ 1024
#define TOTAL_SZ (BASE_SZ + (1 << 4))
#define DOUBLE_IT(x) ((x) * 2)
typedef unsigned int u32_t;
typedef struct my_ctx ctx_t;
struct my_ctx { int a; char buf[16]; };
"#;
        let pk = scan_text(src);
        assert_eq!(pk.eval_const("TOTAL_SZ"), Some(1040));
        assert_eq!(pk.eval_const("DOUBLE_IT(8)"), Some(16));
        assert_eq!(pk.resolve_typedef("ctx_t"), "my_ctx");
        assert_eq!(pk.resolve_typedef("u32_t"), "unsigned int");
    }
}
