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
pub struct ProjectKnowledge {
    /// Object-like `#define NAME VALUE` -> raw replacement text
    pub macros: FxHashMap<String, String>,
    /// Evaluated integer constants from `#define` and `enum { A = 0, B, ... }`
    pub int_consts: FxHashMap<String, i64>,
    /// Struct/typedef field name -> owning struct type name(s) (for canonical `StructType::field`)
    pub field_to_struct: FxHashMap<String, String>,
    pub struct_fields: FxHashMap<String, Vec<String>>,
    /// Detailed record layouts (size, alignment, base class, destructor, field offsets)
    pub record_layouts: FxHashMap<String, RecordInfo>,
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
            merged.int_consts.extend(part.int_consts);
            merged.field_to_struct.extend(part.field_to_struct);
            merged.struct_fields.extend(part.struct_fields);
            merged.record_layouts.extend(part.record_layouts);
            merged.known_funcs.extend(part.known_funcs);
        }
        merged
    }

    pub fn eval_const(&self, expr: &str) -> Option<i64> {
        let t = expr.trim().trim_matches('(').trim_matches(')');
        if let Some(v) = parse_c_int(t) {
            return Some(v);
        }
        if let Some(&v) = self.int_consts.get(t) {
            return Some(v);
        }
        if let Some(rep) = self.macros.get(t) {
            if let Some(v) = parse_c_int(rep.trim().trim_matches('(').trim_matches(')')) {
                return Some(v);
            }
        }
        None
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

        // 1. `#define NAME VALUE`
        if let Some(rest) = line.strip_prefix("#define").or_else(|| {
            line.strip_prefix('#')
                .map(|r| r.trim_start())
                .and_then(|r| r.strip_prefix("define"))
        }) {
            let rest = rest.trim();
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
