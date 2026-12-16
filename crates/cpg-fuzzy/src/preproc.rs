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
    pub base_classes: Vec<String>,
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
    pub is_variadic: bool,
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
    pub virtual_bases: FxHashMap<String, Vec<String>>,
    pub record_layouts: FxHashMap<String, RecordInfo>,
    /// Function name -> return type (cleaned)
    pub func_return_types: FxHashMap<String, String>,
    /// Function name -> parameter names in order
    pub func_param_names: FxHashMap<String, Vec<String>>,
    /// Known function names across project headers/sources (for distinguishing fn-ptr initializers)
    pub known_funcs: rustc_hash::FxHashSet<String>,
    /// `Class::method` (and qualified free functions) -> each declared parameter list, for overloads
    pub method_params: FxHashMap<String, Vec<crate::overload::Sig>>,
    pub nonzero_const_arrays: rustc_hash::FxHashSet<String>,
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
            .filter_map(|p| {
                let text = fs::read_to_string(p).ok()?;
                let is_cpp = p
                    .extension()
                    .and_then(|e| e.to_str())
                    .is_some_and(|e| matches!(e, "cc" | "cpp" | "cxx" | "C" | "hpp" | "hh" | "hxx"));
                Some((text, is_cpp))
            })
            .map(|(text, is_cpp)| {
                let pruned = prune_inactive_conditionals(&text, is_cpp, crate::type_resolver::TargetAbi::default());
                scan_text(&pruned)
            })
            .collect();

        let mut merged = ProjectKnowledge::default();
        for part in partials {
            merged.macros.extend(part.macros);
            merged.func_macros.extend(part.func_macros);
            merged.int_consts.extend(part.int_consts);
            merged.typedef_map.extend(part.typedef_map);
            merged.field_to_struct.extend(part.field_to_struct);
            merged.struct_fields.extend(part.struct_fields);
            merged.virtual_bases.extend(part.virtual_bases);
            merged.record_layouts.extend(part.record_layouts);
            merged.func_return_types.extend(part.func_return_types);
            merged.func_param_names.extend(part.func_param_names);
            merged.known_funcs.extend(part.known_funcs);
            for (name, sigs) in part.method_params {
                let all = merged.method_params.entry(name).or_default();
                for sig in sigs {
                    if !all.contains(&sig) {
                        all.push(sig);
                    }
                }
            }
            merged.nonzero_const_arrays.extend(part.nonzero_const_arrays);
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
            if !matches!(name, ".git" | "build" | "target" | "doc" | "docs" | "test" | "tests" | "examples" | "bench") {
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
        i64::from_str_radix(hex, 16)
            .ok()
            .or_else(|| u64::from_str_radix(hex, 16).ok().map(|u| u as i64))
    } else if let Some(bin) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        i64::from_str_radix(bin, 2)
            .ok()
            .or_else(|| u64::from_str_radix(bin, 2).ok().map(|u| u as i64))
    } else {
        t.parse::<i64>()
            .ok()
            .or_else(|| t.parse::<u64>().ok().map(|u| u as i64))
    }
}

fn scan_text(text: &str) -> ProjectKnowledge {
    let mut pk = ProjectKnowledge::default();
    let mut in_enum = false;
    let mut next_enum_val: i64 = 0;

    let raw_lines_vec: Vec<&str> = text.lines().collect();
    for li in 0..raw_lines_vec.len() {
        let joined_line_buf;
        let raw_line: &str = {
            let cur = raw_lines_vec[li];
            let ct = cur.trim();
            if ct.ends_with('=') && (ct.contains("constexpr ") || ct.contains("const ")) && li + 1 < raw_lines_vec.len() {
                joined_line_buf = format!("{} {}", ct, raw_lines_vec[li + 1].trim());
                joined_line_buf.as_str()
            } else {
                cur
            }
        };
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
                                    is_variadic: params.last().is_some_and(|p| p == "..." || p.ends_with("...")),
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

        // 1b-2. Single-line C++ class-scoped `enum { name = expr };` compile-time bit-width constants
        if let Some(rest) = line.strip_prefix("enum").map(|s| s.trim()) {
            if let Some(inner) = rest.strip_prefix('{').and_then(|s| s.split('}').next()) {
                for item in inner.split(',') {
                    if let Some((k, v)) = item.split_once('=') {
                        let ename = k.trim();
                        let ev = v.trim();
                        if !ename.is_empty() && ename.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                            if let Some(iv) = parse_c_int(ev) {
                                pk.int_consts.entry(ename.to_string()).or_insert(iv);
                            } else if ev.contains("num_bits") || (ev.contains("numeric_limits") && ev.contains("::digits")) || (ev.contains("sizeof(") && ev.contains('*')) {
                                pk.int_consts.entry(ename.to_string()).or_insert(32);
                            }
                        }
                    }
                }
            }
        }
        // 1b-3. Constant non-zero lookup table arrays: `static const int p10s[] = { 10, 100, ... };`
        if line.contains("const ") && line.contains('[') && (line.contains("]=") || line.contains("] =")) && line.contains('{') {
            if let Some(lb) = line.find('[') {
                if let Some(eq) = line[lb..].find('=') {
                    let before_lb = line[..lb].trim();
                    if let Some(aname) = before_lb.split_whitespace().last() {
                        let aname = aname.trim_start_matches('*');
                        if is_ident(aname) {
                            let mut init_buf = line[lb + eq + 1..].to_string();
                            let mut look = li + 1;
                            while !init_buf.contains('}') && look < raw_lines_vec.len() && look <= li + 8 {
                                init_buf.push(' ');
                                init_buf.push_str(raw_lines_vec[look].trim());
                                look += 1;
                            }
                            if let (Some(ob), Some(cb)) = (init_buf.find('{'), init_buf.find('}')) {
                                if cb > ob + 1 {
                                    let body = &init_buf[ob + 1..cb];
                                    let mut count = 0usize;
                                    let mut all_nz = true;
                                    for elem in body.split(',') {
                                        let et = elem.trim();
                                        if et.is_empty() { continue; }
                                        let ec = et.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
                                        let v = if let Some(hx) = ec.strip_prefix("0x").or_else(|| ec.strip_prefix("0X")) {
                                            i64::from_str_radix(hx, 16).ok()
                                        } else {
                                            ec.parse::<i64>().ok()
                                        };
                                        if let Some(n) = v {
                                            if n == 0 { all_nz = false; break; }
                                            count += 1;
                                        } else {
                                            all_nz = false;
                                            break;
                                        }
                                    }
                                    if all_nz && count >= 2 {
                                        pk.nonzero_const_arrays.insert(aname.to_string());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // 1c. C++ compile-time `const` / `constexpr` / `static const` integral constants
        // e.g., `static const int kBlockSize = 32768;`, `constexpr int days_per_week = 7;`,
        //       `static const size_t kFilterBase = 1 << kFilterBaseLg;`
        if (line.contains("constexpr ") || line.contains("const "))
            && line.contains('=')
            && !line.contains("==")
            && !line.contains("!=")
            && !line.contains("<=")
            && !line.contains(">=")
        {
            let code_part = line
                .split("//")
                .next()
                .unwrap_or("")
                .split("/*")
                .next()
                .unwrap_or("")
                .trim();
            if let Some(stmt) = code_part.strip_suffix(';') {
                if let Some((lhs_raw, rhs_raw)) = stmt.split_once('=') {
                    let lhs = lhs_raw.trim();
                    let rhs = rhs_raw.trim();
                    if !lhs.contains('(')
                        && !lhs.contains('*')
                        && !lhs.contains('&')
                        && !lhs.contains('[')
                        && !rhs.is_empty()
                        && rhs.len() <= 96
                        && !rhs.contains('"')
                        && !rhs.contains('{')
                        && rhs.bytes().all(|b| {
                            b.is_ascii_alphanumeric()
                                || matches!(b, b'_' | b' ' | b'+' | b'-' | b'*' | b'/' | b'<' | b'>' | b'|' | b'&' | b'^' | b'(' | b')' | b'~' | b':')
                        })
                    {
                        let tokens: Vec<&str> = lhs.split_whitespace().collect();
                        if tokens.len() >= 2 {
                            let cname = tokens[tokens.len() - 1];
                            let has_const_kw = tokens[..tokens.len() - 1]
                                .iter()
                                .any(|&t| matches!(t, "const" | "constexpr"));
                            let looks_integral = tokens[..tokens.len() - 1].iter().any(|&t| {
                                matches!(
                                    t,
                                    "int"
                                        | "long"
                                        | "short"
                                        | "char"
                                        | "unsigned"
                                        | "signed"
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
                                        | "auto"
                                ) || t.ends_with("_t")
                            });
                            if has_const_kw && looks_integral && is_ident(cname) {
                                // Only record if not already defined (avoid shadowing by unrelated local)
                                pk.macros
                                    .entry(cname.to_string())
                                    .or_insert_with(|| rhs.to_string());
                                if let Some(iv) = parse_c_int(rhs.trim_matches('(').trim_matches(')')) {
                                    pk.int_consts.entry(cname.to_string()).or_insert(iv);
                                } else if rhs.contains("numeric_limits") && rhs.contains("::digits") {
                                    pk.int_consts.entry(cname.to_string()).or_insert(32);
                                }
                            }
                        }
                    }
                }
            }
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

        // 1c. C++ alias `using NEW = OLD;`
        if let Some(body) = line.strip_prefix("using ").and_then(|b| b.strip_suffix(';')) {
            if let Some((alias, orig)) = body.split_once('=') {
                let (alias, orig) = (alias.trim(), orig.trim().replace("struct ", "").replace("class ", ""));
                if is_ident(alias) && !orig.is_empty() && !orig.contains('(') {
                    pk.typedef_map.insert(alias.to_string(), orig.trim().to_string());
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
    // `class X : public Y` whose `{` opens on the next line.
    let mut pending_header: Option<String> = None;
    let mut virtual_bases = Vec::new();
    let mut base_list: Vec<String> = Vec::new();

    for raw_line in text.lines() {
        let joined_header: String;
        let mut line = raw_line.trim();
        if let Some(h) = pending_header.take() {
            if line.starts_with('{') && !in_struct {
                joined_header = format!("{} {}", h, line);
                line = joined_header.as_str();
            }
        }
        let starts_rec = line.starts_with("typedef struct")
            || line.starts_with("struct ")
            || line.starts_with("class ")
            || line.starts_with("typedef union")
            || line.starts_with("union ");
        if starts_rec && !in_struct && !line.contains('{') && !line.contains(';') && !line.contains('(') {
            pending_header = Some(line.to_string());
            continue;
        }
        if starts_rec && line.contains('{') && !line.contains('}') {
            in_struct = true;
            cur_fields.clear();
            cur_field_infos.clear();
            cur_offset = 0;
            max_align = 1;
            has_dtor = false;
            is_union = line.contains("union");
            base_class = None;
            base_list.clear();
            virtual_bases.clear();
            let header = line.split('{').next().unwrap_or(line);
            if let Some((_, base_part)) = header.split_once(" : ").or_else(|| header.split_once(':').filter(|(_, r)| !r.starts_with(':'))) {
                for part in crate::overload::split_top_level(base_part) {
                    let bname = part
                        .split_whitespace()
                        .filter(|w| !matches!(*w, "public" | "protected" | "private" | "virtual"))
                        .collect::<Vec<_>>()
                        .join(" ");
                    if !bname.is_empty() {
                        if part.split_whitespace().any(|t| t == "virtual") {
                            virtual_bases.push(bname.clone());
                        }
                        base_list.push(bname);
                    }
                }
                base_class = base_list.first().cloned();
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
                        base_classes: base_list.clone(),
                        size_bytes: total_size,
                        align_bytes: max_align,
                        has_dtor,
                        is_union,
                        fields: cur_field_infos.clone(),
                    };
                    if !virtual_bases.is_empty() {
                        pk.virtual_bases.insert(record_name.clone(), virtual_bases.clone());
                    }
                    pk.record_layouts.insert(record_name, info.clone());
                    if !named_struct.is_empty() {
                        pk.record_layouts.insert(named_struct.clone(), info);
                    }
                }
                in_struct = false;
                continue;
            }
            let clean = line.split("//").next().unwrap_or("").split("/*").next().unwrap_or("").trim();
            if let Some((mname, sig)) = crate::overload::parse_decl_line(clean) {
                if mname.starts_with('~') {
                    has_dtor = true;
                }
                if !named_struct.is_empty() && !mname.contains("::") {
                    let all = pk.method_params.entry(format!("{}::{}", named_struct, mname)).or_default();
                    if !all.contains(&sig) {
                        all.push(sig);
                    }
                }
            } else if clean.starts_with('~') {
                has_dtor = true;
            }
            if let Some(before_semi) = clean.strip_suffix(';') {
                if let Some(fname) = extract_fn_ptr_field_name(before_semi) {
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
                        if fname.contains("::") {
                            if let Some((qname, sig)) = crate::overload::parse_decl_line(line) {
                                if qname == fname {
                                    let all = pk.method_params.entry(qname).or_default();
                                    if !all.contains(&sig) {
                                        all.push(sig);
                                    }
                                }
                            }
                        }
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

/// Extracts function-pointer field name from declarations like:
/// `void (*cb)(int)`, `void *(CJSON_CDECL *allocate)(size_t sz)`, `int (__stdcall *fn)(void)`.
fn extract_fn_ptr_field_name(before_semi: &str) -> Option<&str> {
    let bytes = before_semi.as_bytes();
    let mut pos = 0usize;
    while let Some(rel_lp) = before_semi[pos..].find('(') {
        let lp = pos + rel_lp;
        let rest = &before_semi[lp + 1..];
        if let Some(rel_rp) = rest.find(')') {
            let inside = rest[..rel_rp].trim();
            let after_rp = rest[rel_rp + 1..].trim_start();
            if after_rp.starts_with('(') {
                if let Some(star) = inside.rfind('*') {
                    let candidate = inside[star + 1..].trim().split('[').next().unwrap_or("").trim();
                    if is_ident(candidate) {
                        return Some(candidate);
                    }
                }
            }
        }
        pos = lp + 1;
        if pos >= bytes.len() {
            break;
        }
    }
    None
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
        if out.len() > 4096 {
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


/// Result of TU-level C/C++ preprocessing prior to tree-sitter parsing.
#[derive(Debug, Clone)]
pub struct PreprocessedTu {
    pub source: String,
    pub active_lines: usize,
    pub pruned_lines: usize,
    pub macros_expanded: usize,
}

#[derive(Clone, Debug)]
struct CondFrame {
    parent_active: bool,
    branch_active: bool,
    any_taken: bool,
}

/// Zero-clone macro environment overlay: TU-local `#define`/`#undef` layered over shared `ProjectKnowledge`.
struct MacroEnv<'a> {
    base_obj: Option<&'a FxHashMap<String, String>>,
    base_func: Option<&'a FxHashMap<String, FuncMacro>>,
    known_funcs: Option<&'a rustc_hash::FxHashSet<String>>,
    int_consts: Option<&'a FxHashMap<String, i64>>,
    local_obj: FxHashMap<String, String>,
    local_func: FxHashMap<String, FuncMacro>,
    undefs: rustc_hash::FxHashSet<String>,
}

impl<'a> MacroEnv<'a> {
    fn new(
        knowledge: Option<&'a ProjectKnowledge>,
        extra_defines: &[(String, String)],
        is_cpp: bool,
        abi: crate::type_resolver::TargetAbi,
    ) -> Self {
        let mut local_obj: FxHashMap<String, String> = FxHashMap::default();
        local_obj.insert("__STDC__".into(), "1".into());
        local_obj.insert("__STDC_VERSION__".into(), "201112L".into());
        local_obj.insert("__STDC_IEC_559__".into(), "1".into());
        for (k, v) in [
            ("FLT_RADIX", "2"), ("FLT_MANT_DIG", "24"), ("FLT_DIG", "6"),
            ("FLT_MIN_EXP", "-125"), ("FLT_MAX_EXP", "128"),
            ("FLT_MIN_10_EXP", "-37"), ("FLT_MAX_10_EXP", "38"),
            ("DBL_MANT_DIG", "53"), ("DBL_DIG", "15"),
            ("DBL_MIN_EXP", "-1021"), ("DBL_MAX_EXP", "1024"),
            ("DBL_MIN_10_EXP", "-307"), ("DBL_MAX_10_EXP", "308"),
        ] {
            local_obj.insert(k.into(), v.into());
        }
        local_obj.insert("__GNUC__".into(), "12".into());
        local_obj.insert("__GNUC_MINOR__".into(), "0".into());
        local_obj.insert("__ORDER_LITTLE_ENDIAN__".into(), "1234".into());
        local_obj.insert("__ORDER_BIG_ENDIAN__".into(), "4321".into());
        local_obj.insert("__BYTE_ORDER__".into(), "1234".into());
        local_obj.insert("__CHAR_BIT__".into(), "8".into());
        local_obj.insert("CHAR_BIT".into(), "8".into());
        local_obj.insert("__SIZEOF_INT__".into(), "4".into());
        local_obj.insert("__SIZEOF_SHORT__".into(), "2".into());
        local_obj.insert("__SIZEOF_LONG_LONG__".into(), "8".into());
        local_obj.insert("__SIZEOF_SIZE_T__".into(), "8".into());
        local_obj.insert("SHRT_MAX".into(), "32767".into());
        local_obj.insert("USHRT_MAX".into(), "65535".into());
        local_obj.insert("INT_MAX".into(), "2147483647".into());
        local_obj.insert("UINT_MAX".into(), "4294967295".into());
        local_obj.insert("LLONG_MAX".into(), "9223372036854775807".into());
        local_obj.insert("ULLONG_MAX".into(), "18446744073709551615".into());
        match abi {
            crate::type_resolver::TargetAbi::Lp64 => {
                local_obj.insert("__LP64__".into(), "1".into());
                local_obj.insert("__x86_64__".into(), "1".into());
                local_obj.insert("__amd64__".into(), "1".into());
                local_obj.insert("__linux__".into(), "1".into());
                local_obj.insert("__unix__".into(), "1".into());
                local_obj.insert("unix".into(), "1".into());
                local_obj.insert("__SIZEOF_LONG__".into(), "8".into());
                local_obj.insert("__SIZEOF_POINTER__".into(), "8".into());
                local_obj.insert("LONG_MAX".into(), "9223372036854775807".into());
                local_obj.insert("ULONG_MAX".into(), "18446744073709551615".into());
                local_obj.insert("SIZE_MAX".into(), "18446744073709551615".into());
                // Standard POSIX <fcntl.h>/<unistd.h>/<stdio.h> feature macros on Linux LP64
                for (k, v) in [
                    ("O_RDONLY", "0"), ("O_WRONLY", "1"), ("O_RDWR", "2"),
                    ("O_CREAT", "64"), ("O_EXCL", "128"), ("O_TRUNC", "512"),
                    ("O_APPEND", "1024"), ("O_NONBLOCK", "2048"),
                    ("SEEK_SET", "0"), ("SEEK_CUR", "1"), ("SEEK_END", "2"),
                    ("STDIN_FILENO", "0"), ("STDOUT_FILENO", "1"), ("STDERR_FILENO", "2"),
                ] {
                    local_obj.insert(k.into(), v.into());
                }
            }
            crate::type_resolver::TargetAbi::Ilp32 => {
                local_obj.insert("__ILP32__".into(), "1".into());
                local_obj.insert("__arm__".into(), "1".into());
            }
            crate::type_resolver::TargetAbi::Llp64 => {
                local_obj.insert("_WIN32".into(), "1".into());
                local_obj.insert("_WIN64".into(), "1".into());
            }
            crate::type_resolver::TargetAbi::Avr16 => {
                local_obj.insert("__AVR__".into(), "1".into());
            }
        }
        let mut undefs = rustc_hash::FxHashSet::default();
        if is_cpp {
            local_obj.insert("__cplusplus".into(), "201703L".into());
        } else {
            undefs.insert("__cplusplus".into());
        }
        for (k, v) in extra_defines {
            undefs.remove(k);
            local_obj.insert(k.clone(), v.clone());
        }
        Self {
            base_obj: knowledge.map(|k| &k.macros),
            base_func: knowledge.map(|k| &k.func_macros),
            known_funcs: knowledge.map(|k| &k.known_funcs),
            int_consts: knowledge.map(|k| &k.int_consts),
            local_obj,
            local_func: FxHashMap::default(),
            undefs,
        }
    }

    #[inline]
    fn get_obj(&self, name: &str) -> Option<&str> {
        if self.undefs.contains(name) || self.local_func.contains_key(name) {
            return None;
        }
        if let Some(v) = self.local_obj.get(name) {
            return Some(v.as_str());
        }
        self.base_obj.and_then(|m| m.get(name).map(|s| s.as_str()))
    }

    #[inline]
    fn get_func(&self, name: &str) -> Option<&FuncMacro> {
        if self.undefs.contains(name) || self.local_obj.contains_key(name) {
            return None;
        }
        if let Some(v) = self.local_func.get(name) {
            return Some(v);
        }
        self.base_func.and_then(|m| m.get(name))
    }

    #[inline]
    fn is_defined(&self, name: &str) -> bool {
        // Strict TU-local visibility for `#ifdef`/`defined(...)`: only target
        // predefined macros, CLI `-D` flags, and macros `#define`d in this TU
        // or its `#include`d headers are considered defined. Falling back to
        // project-wide `base_obj`/`base_func` leaks macros from other TUs or
        // inactive `#ifdef` branches (e.g. `NO_MEMCPY`, `ASMINF`, `Z_REG32`).
        !name.is_empty()
            && !self.undefs.contains(name)
            && (self.local_obj.contains_key(name) || self.local_func.contains_key(name))
    }

    #[inline]
    fn is_known_func(&self, name: &str) -> bool {
        self.known_funcs.is_some_and(|kf| kf.contains(name))
    }

    fn define_obj(&mut self, name: String, body: String) {
        self.undefs.remove(&name);
        self.local_func.remove(&name);
        self.local_obj.insert(name, body);
    }

    fn define_func(&mut self, name: String, fm: FuncMacro) {
        self.undefs.remove(&name);
        self.local_obj.remove(&name);
        self.local_func.insert(name, fm);
    }

    fn undef(&mut self, name: &str) {
        self.local_obj.remove(name);
        self.local_func.remove(name);
        self.undefs.insert(name.to_string());
    }
}

/// Lightweight `#if`/`#ifdef`/`#elif`/`#else`/`#endif` pruner used during header scanning
/// so inactive platform branches (e.g. `#ifdef _WIN32`, `#elif defined(__ARMCC_VERSION)`)
/// do not overwrite active target definitions in `ProjectKnowledge`.
pub fn prune_inactive_conditionals(
    source: &str,
    is_cpp: bool,
    abi: crate::type_resolver::TargetAbi,
) -> String {
    let mut env = MacroEnv::new(None, &[], is_cpp, abi);
    let raw_lines: Vec<&str> = source.split('\n').collect();
    let mut out_lines: Vec<&str> = Vec::with_capacity(raw_lines.len());
    let mut cond_stack: Vec<CondFrame> = Vec::new();

    let mut i = 0usize;
    while i < raw_lines.len() {
        let cur_active = cond_stack.last().map_or(true, |f| f.branch_active);
        let line = raw_lines[i];
        let trimmed = line.trim_start();
        if trimmed.starts_with('#') {
            let mut joined = trimmed[1..].to_string();
            let mut extra_lines = 0usize;
            while joined.trim_end().ends_with('\\') && i + 1 + extra_lines < raw_lines.len() {
                let end_len = joined.trim_end().len() - 1;
                joined.truncate(end_len);
                extra_lines += 1;
                joined.push(' ');
                joined.push_str(raw_lines[i + extra_lines].trim_start());
            }
            let dir = strip_line_comments(&joined);
            let (kw, rest) = split_first_ident(dir.trim());
            match kw {
                "ifdef" => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    let take = cur_active && env.is_defined(sym);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                }
                "ifndef" => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    let take = cur_active && !env.is_defined(sym);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                }
                "if" => {
                    let take = cur_active && eval_pp_if_expr(rest, &env);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                }
                "elif" => {
                    if let Some(top) = cond_stack.last_mut() {
                        if top.parent_active && !top.any_taken {
                            let cond = eval_pp_if_expr(rest, &env);
                            top.branch_active = cond;
                            if cond { top.any_taken = true; }
                        } else {
                            top.branch_active = false;
                        }
                    }
                }
                "else" => {
                    if let Some(top) = cond_stack.last_mut() {
                        top.branch_active = top.parent_active && !top.any_taken;
                        if top.branch_active { top.any_taken = true; }
                    }
                }
                "endif" => {
                    cond_stack.pop();
                }
                "define" if cur_active => {
                    parse_local_define(rest, &mut env);
                    for k in 0..=extra_lines {
                        out_lines.push(raw_lines[i + k]);
                    }
                    i += 1 + extra_lines;
                    continue;
                }
                "undef" if cur_active => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    env.undef(sym);
                }
                _ => {
                    if cur_active {
                        for k in 0..=extra_lines {
                            out_lines.push(raw_lines[i + k]);
                        }
                        i += 1 + extra_lines;
                        continue;
                    }
                }
            }
            for _ in 0..=extra_lines {
                out_lines.push("");
            }
            i += 1 + extra_lines;
            continue;
        }
        if cur_active {
            out_lines.push(line);
        } else {
            out_lines.push("");
        }
        i += 1;
    }
    out_lines.join("\n")
}

/// Evaluates `#if` / `#ifdef` / `#ifndef` / `#elif` / `#else` / `#endif`, tracks TU-local
/// `#define` / `#undef`, and expands declaration/linkage/wrapper/alias macros token-safely before
/// tree-sitter parses the file (preserving 1-to-1 line count for accurate diagnostics).
pub fn preprocess_source_for_tu(
    source: &str,
    knowledge: &ProjectKnowledge,
    extra_defines: &[(String, String)],
    is_cpp: bool,
    abi: crate::type_resolver::TargetAbi,
) -> PreprocessedTu {
    preprocess_source_for_tu_with_includes(source, knowledge, extra_defines, is_cpp, abi, None, &[])
}

/// Full TU preprocessor with `#include "local.h"` in-order macro loading (supporting X-Macros)
/// and multi-line function-like macro call expansion while preserving 1-to-1 line count.
pub fn preprocess_source_for_tu_with_includes(
    source: &str,
    knowledge: &ProjectKnowledge,
    extra_defines: &[(String, String)],
    is_cpp: bool,
    abi: crate::type_resolver::TargetAbi,
    current_file: Option<&Path>,
    include_dirs: &[PathBuf],
) -> PreprocessedTu {
    let mut env = MacroEnv::new(Some(knowledge), extra_defines, is_cpp, abi);
    let mut included_headers: rustc_hash::FxHashSet<PathBuf> = rustc_hash::FxHashSet::default();

    let raw_lines: Vec<&str> = source.split('\n').collect();
    let mut out_lines: Vec<String> = Vec::with_capacity(raw_lines.len());
    let mut cond_stack: Vec<CondFrame> = Vec::new();
    let mut active_lines = 0usize;
    let mut pruned_lines = 0usize;
    let mut macros_expanded = 0usize;
    let mut in_block_comment = false;
    let mut in_directive_block_comment = false;

    let mut i = 0usize;
    while i < raw_lines.len() {
        let cur_active = cond_stack.last().map_or(true, |f| f.branch_active);
        let line = raw_lines[i];
        if in_directive_block_comment {
            if let Some(end_pos) = line.find("*/") {
                in_directive_block_comment = false;
                let rest = &line[end_pos + 2..];
                if rest.trim().is_empty() || !cur_active {
                    out_lines.push(String::new());
                } else {
                    let (expanded, n_exp, next_comment) = expand_code_line(rest, in_block_comment, &env);
                    in_block_comment = next_comment;
                    macros_expanded += n_exp;
                    out_lines.push(expanded);
                }
            } else {
                out_lines.push(String::new());
            }
            pruned_lines += 1;
            i += 1;
            continue;
        }
        let trimmed = line.trim_start();

        if !in_block_comment && trimmed.starts_with('#') {
            let mut joined = trimmed[1..].to_string();
            let mut extra_lines = 0usize;
            while joined.trim_end().ends_with('\\') && i + 1 + extra_lines < raw_lines.len() {
                let end_len = joined.trim_end().len() - 1;
                joined.truncate(end_len);
                extra_lines += 1;
                joined.push(' ');
                joined.push_str(raw_lines[i + extra_lines].trim_start());
            }

            let dir = strip_line_comments(&joined);
            let (kw, rest) = split_first_ident(dir.trim());

            match kw {
                "ifdef" => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    let take = cur_active && env.is_defined(sym);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                    if has_unclosed_block_comment(&joined) {
                        in_directive_block_comment = true;
                    }
                    emit_blank_lines(&mut out_lines, 1 + extra_lines);
                }
                "ifndef" => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    let take = cur_active && !env.is_defined(sym);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                    if has_unclosed_block_comment(&joined) {
                        in_directive_block_comment = true;
                    }
                    emit_blank_lines(&mut out_lines, 1 + extra_lines);
                }
                "if" => {
                    let take = cur_active && eval_pp_if_expr(rest, &env);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                    if has_unclosed_block_comment(&joined) {
                        in_directive_block_comment = true;
                    }
                    emit_blank_lines(&mut out_lines, 1 + extra_lines);
                }
                "elif" => {
                    if let Some(top) = cond_stack.last_mut() {
                        if top.parent_active && !top.any_taken {
                            let cond = eval_pp_if_expr(rest, &env);
                            top.branch_active = cond;
                            if cond { top.any_taken = true; }
                        } else {
                            top.branch_active = false;
                        }
                    }
                    if has_unclosed_block_comment(&joined) {
                        in_directive_block_comment = true;
                    }
                    emit_blank_lines(&mut out_lines, 1 + extra_lines);
                }
                "else" => {
                    if let Some(top) = cond_stack.last_mut() {
                        top.branch_active = top.parent_active && !top.any_taken;
                        if top.branch_active { top.any_taken = true; }
                    }
                    if has_unclosed_block_comment(&joined) {
                        in_directive_block_comment = true;
                    }
                    emit_blank_lines(&mut out_lines, 1 + extra_lines);
                }
                "endif" => {
                    cond_stack.pop();
                    if has_unclosed_block_comment(&joined) {
                        in_directive_block_comment = true;
                    }
                    emit_blank_lines(&mut out_lines, 1 + extra_lines);
                }
                "define" if cur_active => {
                    parse_local_define(rest, &mut env);
                    for k in 0..=extra_lines {
                        out_lines.push(raw_lines[i + k].to_string());
                    }
                    active_lines += 1 + extra_lines;
                }
                "undef" if cur_active => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    env.undef(sym);
                    emit_blank_lines(&mut out_lines, 1 + extra_lines);
                }
                "include" if cur_active => {
                    let mut xmacro_inline: Option<String> = None;
                    if let Some(inc_name) = parse_local_include_name(rest) {
                        if let Some(inc_path) = resolve_include_path(inc_name, current_file, include_dirs) {
                            if let Ok(inc_text) = fs::read_to_string(&inc_path) {
                                let already_seen = !included_headers.insert(inc_path.clone());
                                let is_src_file = inc_name.ends_with(".c")
                                    || inc_name.ends_with(".cc")
                                    || inc_name.ends_with(".cpp")
                                    || inc_name.ends_with(".cxx");
                                let is_xmacro = !is_src_file
                                    && inc_text.len() <= 32_768
                                    && (already_seen || looks_like_xmacro_header(&inc_text, &env));
                                if is_xmacro {
                                    let (expanded_x, n_x) = expand_xmacro_include(&inc_text, &mut env);
                                    if n_x > 0 && !expanded_x.trim().is_empty() {
                                        macros_expanded += n_x;
                                        xmacro_inline = Some(expanded_x);
                                    }
                                } else {
                                    load_header_macros_in_order(
                                        &inc_text,
                                        &inc_path,
                                        include_dirs,
                                        &mut env,
                                        &mut included_headers,
                                        1,
                                    );
                                }
                            }
                        }
                    }
                    if let Some(inline_code) = xmacro_inline {
                        out_lines.push(inline_code);
                        if extra_lines > 0 {
                            emit_blank_lines(&mut out_lines, extra_lines);
                        }
                        active_lines += 1 + extra_lines;
                    } else {
                        for k in 0..=extra_lines {
                            out_lines.push(raw_lines[i + k].to_string());
                        }
                        active_lines += 1 + extra_lines;
                    }
                }
                _ => {
                    if cur_active {
                        for k in 0..=extra_lines {
                            out_lines.push(raw_lines[i + k].to_string());
                        }
                        active_lines += 1 + extra_lines;
                    } else {
                        emit_blank_lines(&mut out_lines, 1 + extra_lines);
                        pruned_lines += 1 + extra_lines;
                    }
                }
            }
            i += 1 + extra_lines;
            continue;
        }

        if !cur_active {
            out_lines.push(String::new());
            pruned_lines += 1;
            i += 1;
            continue;
        }

        if !in_block_comment && has_unclosed_func_macro_call(line, &env) {
            let mut joined = line.to_string();
            let mut extra = 0usize;
            while extra < 16 && i + 1 + extra < raw_lines.len() && has_unclosed_func_macro_call(&joined, &env) {
                extra += 1;
                joined.push(' ');
                joined.push_str(raw_lines[i + extra].trim());
            }
            active_lines += 1 + extra;
            let (expanded, n_exp, next_comment) = expand_code_line(&joined, in_block_comment, &env);
            in_block_comment = next_comment;
            macros_expanded += n_exp;
            out_lines.push(expanded);
            emit_blank_lines(&mut out_lines, extra);
            i += 1 + extra;
            continue;
        }

        // C/C++ Phase-2 line splicing for non-comment lines ending with `\` (e.g., multi-line string literals)
        if !in_block_comment && line.trim_end().ends_with('\\') && i + 1 < raw_lines.len() {
            let mut joined = line.trim_end().trim_end_matches('\\').to_string();
            let mut extra = 0usize;
            while i + 1 + extra < raw_lines.len() {
                extra += 1;
                let nxt = raw_lines[i + extra];
                if nxt.trim_end().ends_with('\\') && i + 1 + extra < raw_lines.len() {
                    joined.push_str(nxt.trim_end().trim_end_matches('\\'));
                } else {
                    joined.push_str(nxt);
                    break;
                }
            }
            active_lines += 1 + extra;
            let (expanded, n_exp, next_comment) = expand_code_line(&joined, in_block_comment, &env);
            in_block_comment = next_comment;
            macros_expanded += n_exp;
            out_lines.push(expanded);
            emit_blank_lines(&mut out_lines, extra);
            i += 1 + extra;
            continue;
        }
        active_lines += 1;
        let (expanded, n_exp, next_comment) = expand_code_line(line, in_block_comment, &env);
        in_block_comment = next_comment;
        macros_expanded += n_exp;
        out_lines.push(expanded);
        i += 1;
    }

    PreprocessedTu {
        source: out_lines.join("\n"),
        active_lines,
        pruned_lines,
        macros_expanded,
    }
}

fn emit_blank_lines(out: &mut Vec<String>, n: usize) {
    for _ in 0..n {
        out.push(String::new());
    }
}

fn split_first_ident(s: &str) -> (&str, &str) {
    let bytes = s.as_bytes();
    let mut end = 0usize;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    (&s[..end], s[end..].trim_start())
}

fn strip_line_comments(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'/' {
            break;
        }
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'*' {
            i += 2;
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(b.len());
            out.push(' ');
            continue;
        }
        out.push(b[i] as char);
        i += 1;
    }
    out
}

fn parse_local_define(rest: &str, env: &mut MacroEnv<'_>) {
    let bytes = rest.as_bytes();
    let mut end = 0usize;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    if end == 0 {
        return;
    }
    let name = rest[..end].to_string();
    let after = &rest[end..];
    if let Some(after_lp) = after.strip_prefix('(') {
        if let Some(rp) = after_lp.find(')') {
            let params_raw = &after_lp[..rp];
            let body = after_lp[rp + 1..].trim().to_string();
            let params: Vec<String> = params_raw
                .split(',')
                .map(|p| p.trim().to_string())
                .filter(|p| !p.is_empty())
                .collect();
            let is_variadic = params.last().is_some_and(|p| p == "..." || p.ends_with("..."));
            env.define_func(name, FuncMacro { params, body, is_variadic });
            return;
        }
    }
    let body = after.trim().to_string();
    env.define_obj(name, body);
}

fn eval_pp_if_expr(expr: &str, env: &MacroEnv<'_>) -> bool {
    let resolved = resolve_defined_ops(expr, env);
    eval_pp_int_expr(&resolved, env, 0).unwrap_or(0) != 0
}

fn resolve_defined_ops(expr: &str, env: &MacroEnv<'_>) -> String {
    let bytes = expr.as_bytes();
    let mut out = String::with_capacity(expr.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &expr[start..i];
            if ident == "defined" {
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                let has_paren = i < bytes.len() && bytes[i] == b'(';
                if has_paren {
                    i += 1;
                    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                        i += 1;
                    }
                }
                let mstart = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let mname = &expr[mstart..i];
                if has_paren {
                    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                        i += 1;
                    }
                    if i < bytes.len() && bytes[i] == b')' {
                        i += 1;
                    }
                }
                out.push(if env.is_defined(mname) { '1' } else { '0' });
            } else {
                out.push_str(ident);
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

fn eval_pp_int_expr(raw: &str, env: &MacroEnv<'_>, depth: usize) -> Option<i64> {
    if depth > 64 {
        return Some(0);
    }
    let mut s = raw.trim();
    if s.is_empty() {
        return Some(0);
    }
    while s.starts_with('(') && s.ends_with(')') {
        let mut bal = 0i32;
        let mut wraps = true;
        for (idx, ch) in s.char_indices() {
            if ch == '(' {
                bal += 1;
            } else if ch == ')' {
                bal -= 1;
                if bal == 0 && idx + 1 < s.len() {
                    wraps = false;
                    break;
                }
            }
        }
        if wraps && bal == 0 {
            s = s[1..s.len() - 1].trim();
        } else {
            break;
        }
    }

    if let Some((pos, _)) = find_top_level_op_pp(s, &["||"]) {
        let l = eval_pp_int_expr(&s[..pos], env, depth + 1)?;
        if l != 0 {
            return Some(1);
        }
        let r = eval_pp_int_expr(&s[pos + 2..], env, depth + 1)?;
        return Some(if r != 0 { 1 } else { 0 });
    }
    if let Some((pos, _)) = find_top_level_op_pp(s, &["&&"]) {
        let l = eval_pp_int_expr(&s[..pos], env, depth + 1)?;
        if l == 0 {
            return Some(0);
        }
        let r = eval_pp_int_expr(&s[pos + 2..], env, depth + 1)?;
        return Some(if r != 0 { 1 } else { 0 });
    }
    if let Some((pos, op)) = find_top_level_op_pp(s, &["==", "!=", "<=", ">=", "<", ">"]) {
        let l = eval_pp_int_expr(&s[..pos], env, depth + 1)?;
        let r = eval_pp_int_expr(&s[pos + op.len()..], env, depth + 1)?;
        let b = match op {
            "==" => l == r,
            "!=" => l != r,
            "<=" => l <= r,
            ">=" => l >= r,
            "<" => l < r,
            ">" => l > r,
            _ => false,
        };
        return Some(if b { 1 } else { 0 });
    }
    for tier in [&["|"][..], &["^"][..], &["&"][..], &["<<", ">>"][..], &["+", "-"][..], &["*", "/", "%"][..]] {
        if let Some((pos, op)) = find_top_level_op_pp(s, tier) {
            let l = eval_pp_int_expr(&s[..pos], env, depth + 1)?;
            let r = eval_pp_int_expr(&s[pos + op.len()..], env, depth + 1)?;
            return match op {
                "|" => Some(l | r),
                "^" => Some(l ^ r),
                "&" => Some(l & r),
                "<<" => Some(l.wrapping_shl((r as u32) & 63)),
                ">>" => Some(l.wrapping_shr((r as u32) & 63)),
                "+" => Some(l.wrapping_add(r)),
                "-" => Some(l.wrapping_sub(r)),
                "*" => Some(l.wrapping_mul(r)),
                "/" => if r != 0 { Some(l / r) } else { Some(0) },
                "%" => if r != 0 { Some(l % r) } else { Some(0) },
                _ => Some(0),
            };
        }
    }
    if let Some(rest) = s.strip_prefix('!') {
        let v = eval_pp_int_expr(rest, env, depth + 1)?;
        return Some(if v == 0 { 1 } else { 0 });
    }
    if let Some(rest) = s.strip_prefix('-') {
        return Some(eval_pp_int_expr(rest, env, depth + 1)?.wrapping_neg());
    }
    if let Some(rest) = s.strip_prefix('~') {
        return Some(!eval_pp_int_expr(rest, env, depth + 1)?);
    }
    if let Some(v) = parse_c_int(s) {
        return Some(v);
    }
    if let Some(rep) = env.get_obj(s) {
        if rep.trim().is_empty() {
            return Some(0);
        }
        return eval_pp_int_expr(rep, env, depth + 1);
    }
    if let Some(&v) = env.int_consts.and_then(|ic| ic.get(s)) {
        return Some(v);
    }
    Some(0)
}

fn find_top_level_op_pp<'a>(s: &str, ops: &[&'a str]) -> Option<(usize, &'a str)> {
    let b = s.as_bytes();
    let mut depth = 0i32;
    let mut i = b.len();
    while i > 0 {
        i -= 1;
        match b[i] {
            b')' => depth += 1,
            b'(' => depth -= 1,
            _ if depth == 0 => {
                for &op in ops {
                    let ob = op.as_bytes();
                    if i + 1 >= ob.len() && &b[i + 1 - ob.len()..=i] == ob {
                        let start = i + 1 - ob.len();
                        if start == 0 {
                            continue;
                        }
                        if op == "<" && (b.get(start + 1) == Some(&b'=') || b.get(start + 1) == Some(&b'<') || b[start - 1] == b'<') {
                            continue;
                        }
                        if op == ">" && (b.get(start + 1) == Some(&b'=') || b.get(start + 1) == Some(&b'>') || b[start - 1] == b'>') {
                            continue;
                        }
                        if op == "&" && (b.get(start + 1) == Some(&b'&') || b[start - 1] == b'&') {
                            continue;
                        }
                        if op == "|" && (b.get(start + 1) == Some(&b'|') || b[start - 1] == b'|') {
                            continue;
                        }
                        if (op == "+" || op == "-")
                            && matches!(b[start - 1], b'+' | b'-' | b'*' | b'/' | b'<' | b'>' | b'&' | b'|' | b'^' | b'=' | b'!')
                        {
                            continue;
                        }
                        return Some((start, op));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn should_expand_obj_macro(ident: &str, body: &str, env: &MacroEnv<'_>) -> bool {
    let t = body.trim();
    if t.is_empty()
        || t.starts_with("__attribute__")
        || t.starts_with("__declspec")
    {
        return true;
    }
    if matches!(
        t,
        "static"
            | "extern"
            | "inline"
            | "const"
            | "volatile"
            | "unsigned"
            | "signed"
            | "struct"
            | "void"
            | "static inline"
            | "extern \"C\""
    ) {
        return true;
    }
    // Expand C/C++ storage-class / inline / attribute qualifier macros
    // (e.g. `#define static_inline static yyjson_inline`, `#define yyjson_inline __inline__ __attribute__((always_inline))`)
    if t.starts_with("static ")
        || t.starts_with("inline ")
        || t.starts_with("__inline")
        || t.starts_with("__forceinline")
        || t.starts_with("extern ")
        || t.contains("__attribute__")
        || t.contains("__declspec")
    {
        return true;
    }
    // Expand single-identifier function aliases (TU-local or header-defined, e.g., `#define zmemcpy memcpy`)
    if !t.is_empty()
        && t != ident
        && t.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && (env.is_known_func(t)
            || matches!(
                t,
                "malloc" | "calloc" | "realloc" | "free" | "memcpy" | "memmove" | "memset"
                    | "strcpy" | "strncpy" | "strcat" | "strncat" | "sprintf" | "snprintf"
            ))
    {
        return true;
    }
    false
}

fn should_expand_func_macro(ident: &str, fm: &FuncMacro, env: &MacroEnv<'_>) -> bool {
    // Never expand standard C/POSIX I/O or memory functions from non-TU-local header macros
    // (e.g. Win32 `#ifdef _WIN32 #define recv win32_recv` in sockcompat.h).
    if !env.local_func.contains_key(ident)
        && matches!(
            ident,
            "recv" | "recvfrom" | "read" | "fread" | "fgets"
                | "malloc" | "calloc" | "realloc" | "free"
                | "memcpy" | "memmove" | "memset"
                | "strcpy" | "strncpy" | "strcat" | "strncat"
                | "sprintf" | "snprintf" | "printf" | "fprintf"
        )
    {
        return false;
    }
    let t = fm.body.trim();
    let has_call_ident = |hay: &str, pat: &str| -> bool {
        let mut start = 0;
        let hb = hay.as_bytes();
        while let Some(pos) = hay[start..].find(pat) {
            let abs = start + pos;
            let prev_ok = abs == 0 || !(hb[abs - 1].is_ascii_alphanumeric() || hb[abs - 1] == b'_');
            if prev_ok {
                return true;
            }
            start = abs + 1;
        }
        false
    };
    let calls_std_sink_any = ["malloc(", "calloc(", "realloc(", "free(", "memcpy(", "memmove(", "memset(", "strcpy(", "strncpy(", "strcat(", "strncat(", "sprintf(", "snprintf("]
        .iter()
        .any(|pat| has_call_ident(t, pat));
    let is_do_while = t.starts_with("do")
        && t.contains("while")
        && t.bytes().filter(|&b| b == b'{').count() == t.bytes().filter(|&b| b == b'}').count();
    let max_len = if calls_std_sink_any && is_do_while && env.local_func.contains_key(ident) {
        1200
    } else {
        240
    };
    if t.len() > max_len {
        return false;
    }
    // Expand TU-local function-like macros (e.g., X-Macros `X(a, b)` or local wrappers)
    // unless they are assert-like macros we want to inspect structurally.
    let upper = ident.to_ascii_uppercase();
    if upper.contains("ASSERT") {
        return false;
    }
    if env.local_func.contains_key(ident) {
        if !t.contains('{') && !t.contains('}') {
            return true;
        }
        // Also expand `do { ... } while (0)` statement-wrapper macros (e.g. `CLEAR_HASH(s)`,
        // `incr_len`) and balanced `{ ... }` unroll/block macros (e.g. `repeat16_incr(x)`).
        let balanced_braces = t.bytes().filter(|&b| b == b'{').count()
            == t.bytes().filter(|&b| b == b'}').count();
        // A guarded statement `if (c) { f(x); }` the TU defines.
        let guarded_block = (t.starts_with("if (") || t.starts_with("if("))
            && t.ends_with('}')
            && t.len() <= 300
            && !t.contains("return")
            && !t.contains("goto ");
        if balanced_braces
            && (guarded_block
                || (t.starts_with('{') && t.ends_with('}') && t.len() <= 300)
                || ((t.starts_with("do") || t.starts_with('{'))
                    && (calls_std_sink_any
                        || t.contains("return ")
                        || t.contains("return;")
                        || t.contains("goto ")
                        || env.local_func.keys().any(|k| k != ident && t.contains(&format!("{}(", k)))
                        || env.local_obj.keys().any(|k| k != ident && t.contains(k.as_str()) && k.len() >= 4))))
        {
            return true;
        }
    }
    if t.starts_with("for (") || t.starts_with("for(") || t.starts_with("while (") || t.starts_with("while(") {
        return !t.contains('{') && !t.contains('}');
    }
    if t.contains(';') || t.contains('{') || t.contains('}') {
        return false;
    }
    let calls_std_sink = ["malloc(", "calloc(", "realloc(", "free(", "memcpy(", "memmove(", "memset(", "strcpy(", "strncpy(", "strcat(", "strncat(", "sprintf(", "snprintf("]
        .iter()
        .any(|pat| t.contains(pat));
    t.is_empty()
        || t.contains("##")
        || calls_std_sink
        || fm.params.iter().any(|p| t == p || t == format!("({})", p) || t.contains("extern") || t.contains("static"))
}

fn expand_code_line(
    line: &str,
    in_block_comment: bool,
    env: &MacroEnv<'_>,
) -> (String, usize, bool) {
    let (mut cur, mut total_exp, end_comment) = expand_code_line_once(line, in_block_comment, env);
    let mut pass = 0;
    while total_exp > 0 && pass < 2 && cur.len() < 4096 {
        let (next, n2, _) = expand_code_line_once(&cur, in_block_comment, env);
        if n2 == 0 || next == cur {
            break;
        }
        cur = next;
        total_exp += n2;
        pass += 1;
    }
    (cur, total_exp, end_comment)
}

fn expand_code_line_once(
    line: &str,
    mut in_block_comment: bool,
    env: &MacroEnv<'_>,
) -> (String, usize, bool) {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0usize;
    let mut expanded_count = 0usize;

    while i < bytes.len() {
        if in_block_comment {
            if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                out.push_str("*/");
                i += 2;
                in_block_comment = false;
            } else {
                out.push(bytes[i] as char);
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            out.push_str(&line[i..]);
            break;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            out.push_str("/*");
            i += 2;
            in_block_comment = true;
            continue;
        }
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            let q = bytes[i];
            out.push(q as char);
            i += 1;
            while i < bytes.len() {
                let c = bytes[i];
                out.push(c as char);
                i += 1;
                if c == b'\\' && i < bytes.len() {
                    out.push(bytes[i] as char);
                    i += 1;
                } else if c == q {
                    break;
                }
            }
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &line[start..i];

            if let Some(fm) = env.get_func(ident) {
                if should_expand_func_macro(ident, fm, env) {
                    let mut j = i;
                    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if j < bytes.len() && bytes[j] == b'(' {
                        if let Some((args, after_rp)) = parse_macro_call_args(line, j) {
                            let expanded = expand_func_macro_body(fm, &args);
                            out.push_str(&expanded);
                            expanded_count += 1;
                            i = after_rp;
                            continue;
                        }
                    }
                }
            }

            if let Some(body) = env.get_obj(ident) {
                if should_expand_obj_macro(ident, body, env) {
                    let bt = body.trim();
                    if !bt.is_empty()
                        && !bt.starts_with("__attribute__")
                        && !bt.starts_with("__declspec")
                    {
                        let cleaned = if let Some(attr_idx) = bt.find("__attribute__") {
                            bt[..attr_idx].trim_end()
                        } else if let Some(decl_idx) = bt.find("__declspec") {
                            bt[..decl_idx].trim_end()
                        } else {
                            body
                        };
                        let norm = cleaned
                            .replace("__inline__", "inline")
                            .replace("__forceinline", "inline")
                            .replace("__inline", "inline");
                        out.push_str(&norm);
                    }
                    expanded_count += 1;
                    continue;
                }
            }

            out.push_str(ident);
            continue;
        }

        let ch = line[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    (out, expanded_count, in_block_comment)
}

fn parse_macro_call_args(line: &str, lp_idx: usize) -> Option<(Vec<String>, usize)> {
    let bytes = line.as_bytes();
    let mut i = lp_idx + 1;
    let mut depth = 1i32;
    let mut args = Vec::new();
    let mut cur_start = i;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                let q = bytes[i];
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == q {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                continue;
            }
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    let seg = line[cur_start..i].trim().to_string();
                    if !seg.is_empty() || !args.is_empty() {
                        args.push(seg);
                    }
                    return Some((args, i + 1));
                }
            }
            b',' if depth == 1 => {
                args.push(line[cur_start..i].trim().to_string());
                cur_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn expand_func_macro_body(fm: &FuncMacro, args: &[String]) -> String {
    let mut body = fm.body.clone();
    if fm.is_variadic {
        let fixed = fm.params.len().saturating_sub(1);
        let va = if args.len() > fixed {
            args[fixed..].join(", ")
        } else {
            String::new()
        };
        body = body.replace("__VA_ARGS__", &va);
    }
    for (p, a) in fm.params.iter().zip(args.iter()) {
        let hash_p = format!("#{}", p);
        if body.contains(&hash_p) && !body.contains("##") {
            let quoted = format!("\"{}\"", a.replace('\\', "\\\\").replace('"', "\\\""));
            body = body.replace(&hash_p, &quoted);
        }
    }
    let arg_refs: Vec<&str> = args.iter().map(|s| s.as_str()).collect();
    let fixed_params: Vec<String> = fm
        .params
        .iter()
        .take(arg_refs.len())
        .cloned()
        .collect();
    let substituted = expand_macro_tokens(&body, &fixed_params, &arg_refs);
    if substituted.contains("##") {
        substituted
            .split("##")
            .map(|s| s.trim())
            .collect::<Vec<_>>()
            .join("")
    } else {
        substituted
    }
}


fn parse_local_include_name(rest: &str) -> Option<&str> {
    let t = rest.trim();
    if let Some(after) = t.strip_prefix('"') {
        let end = after.find('"')?;
        let name = after[..end].trim();
        if !name.is_empty() {
            return Some(name);
        }
    }
    None
}

fn resolve_include_path(inc_name: &str, current_file: Option<&Path>, include_dirs: &[PathBuf]) -> Option<PathBuf> {
    if let Some(cur) = current_file {
        if let Some(parent) = cur.parent() {
            let cand = parent.join(inc_name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    for dir in include_dirs {
        let cand = dir.join(inc_name);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn looks_like_xmacro_header(text: &str, env: &MacroEnv<'_>) -> bool {
    if env.local_func.is_empty() {
        return false;
    }
    // If header has a classic `#ifndef FOO_H` guard, it's a normal header unless re-included
    let first_nonempty: Vec<&str> = text
        .lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty() && !l.starts_with("//") && !l.starts_with("/*") && !l.starts_with('*'))
        .take(3)
        .collect();
    if first_nonempty.first().is_some_and(|l| l.starts_with("#ifndef") || l.starts_with("#pragma once")) {
        return false;
    }
    // Reject full C/C++ implementation headers (e.g., skipset.h) that contain includes,
    // typedefs, or function return statements rather than pure X-Macro tables.
    if text.contains("#include ") || text.contains("return ") || text.contains("typedef ") {
        return false;
    }
    for line in text.lines() {
        let t = line.trim();
        if let Some(lp) = t.find('(') {
            let ident = t[..lp].trim();
            if is_ident(ident) && env.local_func.contains_key(ident) {
                return true;
            }
        }
    }
    false
}

fn expand_xmacro_include(text: &str, env: &mut MacroEnv<'_>) -> (String, usize) {
    let mut parts: Vec<String> = Vec::new();
    let mut total_exp = 0usize;
    let mut in_comment = false;
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        let (exp, n, next_c) = expand_code_line(t, in_comment, env);
        in_comment = next_c;
        total_exp += n;
        if !exp.trim().is_empty() {
            parts.push(exp);
        }
    }
    (parts.join(" "), total_exp)
}

fn load_header_macros_in_order(
    text: &str,
    header_path: &Path,
    include_dirs: &[PathBuf],
    env: &mut MacroEnv<'_>,
    included_headers: &mut rustc_hash::FxHashSet<PathBuf>,
    depth: usize,
) {
    if depth > 6 {
        return;
    }
    let raw_lines: Vec<&str> = text.split('\n').collect();
    let mut cond_stack: Vec<CondFrame> = Vec::new();
    let mut i = 0usize;
    while i < raw_lines.len() {
        let cur_active = cond_stack.last().map_or(true, |f| f.branch_active);
        let trimmed = raw_lines[i].trim_start();
        if trimmed.starts_with('#') {
            let mut joined = trimmed[1..].to_string();
            let mut extra = 0usize;
            while joined.trim_end().ends_with('\\') && i + 1 + extra < raw_lines.len() {
                let end_len = joined.trim_end().len() - 1;
                joined.truncate(end_len);
                extra += 1;
                joined.push(' ');
                joined.push_str(raw_lines[i + extra].trim_start());
            }
            let dir = strip_line_comments(&joined);
            let (kw, rest) = split_first_ident(dir.trim());
            match kw {
                "ifdef" => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    let take = cur_active && env.is_defined(sym);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                }
                "ifndef" => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    let take = cur_active && !env.is_defined(sym);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                }
                "if" => {
                    let take = cur_active && eval_pp_if_expr(rest, env);
                    cond_stack.push(CondFrame { parent_active: cur_active, branch_active: take, any_taken: take });
                }
                "elif" => {
                    if let Some(top) = cond_stack.last_mut() {
                        if top.parent_active && !top.any_taken {
                            let cond = eval_pp_if_expr(rest, env);
                            top.branch_active = cond;
                            if cond { top.any_taken = true; }
                        } else {
                            top.branch_active = false;
                        }
                    }
                }
                "else" => {
                    if let Some(top) = cond_stack.last_mut() {
                        top.branch_active = top.parent_active && !top.any_taken;
                        if top.branch_active { top.any_taken = true; }
                    }
                }
                "endif" => {
                    cond_stack.pop();
                }
                "define" if cur_active => {
                    parse_local_define(rest, env);
                }
                "undef" if cur_active => {
                    let sym = rest.split_whitespace().next().unwrap_or("");
                    env.undef(sym);
                }
                "include" if cur_active => {
                    if let Some(inc_name) = parse_local_include_name(rest) {
                        if let Some(inc_path) = resolve_include_path(inc_name, Some(header_path), include_dirs) {
                            if included_headers.insert(inc_path.clone()) {
                                if let Ok(inc_text) = fs::read_to_string(&inc_path) {
                                    load_header_macros_in_order(
                                        &inc_text,
                                        &inc_path,
                                        include_dirs,
                                        env,
                                        included_headers,
                                        depth + 1,
                                    );
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            i += 1 + extra;
            continue;
        }
        i += 1;
    }
}

/// Returns true if `line` contains a call to an expandable function-like macro whose `(` is not yet closed on this line.
fn has_unclosed_func_macro_call(line: &str, env: &MacroEnv<'_>) -> bool {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            break;
        }
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            let q = bytes[i];
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == q {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &line[start..i];
            if let Some(fm) = env.get_func(ident) {
                if should_expand_func_macro(ident, fm, env) {
                    let mut j = i;
                    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if j < bytes.len() && bytes[j] == b'(' {
                        if parse_macro_call_args(line, j).is_none() {
                            return true;
                        }
                    }
                }
            }
            continue;
        }
        i += 1;
    }
    false
}

/// Returns true if `s` opens a `/*` block comment (outside string literals) without closing it.
fn has_unclosed_block_comment(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0usize;
    let mut in_block = false;
    let mut in_str = false;
    while i < b.len() {
        if in_block {
            if i + 1 < b.len() && b[i] == b'*' && b[i + 1] == b'/' {
                in_block = false;
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if in_str {
            if b[i] == b'\\' && i + 1 < b.len() {
                i += 2;
                continue;
            }
            if b[i] == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b[i] == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'/' {
            break;
        }
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'*' {
            in_block = true;
            i += 2;
            continue;
        }
        i += 1;
    }
    in_block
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

    #[test]
    fn tu_preprocessor_prunes_if_branches_and_expands_signature_macros() {
        let mut pk = ProjectKnowledge::default();
        crate::builtins::seed_builtins(&mut pk);
        let src = r#"
#ifdef _WIN32
int win_only_dead_func(void) { return 1; }
#else
CJSON_PUBLIC(int) live_func OF((int x, int y)) {
    return x + y;
}
#endif
#define MY_API
class MY_API Widget {
public:
    int val;
};
"#;
        let pp = preprocess_source_for_tu(src, &pk, &[], true, crate::type_resolver::TargetAbi::Lp64);
        assert!(pp.pruned_lines >= 1);
        assert!(pp.macros_expanded >= 3);
        assert!(!pp.source.contains("win_only_dead_func"));
        assert!(pp.source.contains("int live_func (int x, int y)"));
        assert!(pp.source.contains("class  Widget") || pp.source.contains("class Widget"));
    }

    #[test]
    fn extracts_fn_ptr_field_with_calling_convention_multiline_and_xmacro() {
        let dir = std::env::temp_dir().join("cpg_preproc_p3_test");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let xh = dir.join("items.def");
        std::fs::write(&xh, "X(alpha, 1)\nX(beta, 2)\n").unwrap();
        let main_c = dir.join("main.c");

        let src = r#"
typedef struct internal_hooks {
    void *(CJSON_CDECL *allocate)(size_t sz);
    void (CJSON_CDECL *deallocate)(void *ptr);
} internal_hooks;
#define MY_EXPORT __attribute__((visibility("default")))
#define MAKE_FN(ret, name) ret name(void)
#define X(n, v) int n = v;
#include "items.def"
class MY_EXPORT Widget { int a; };
MAKE_FN(
    int,
    multi_line_fn
) { return 0; }
"#;
        let pk = scan_text(src);
        assert_eq!(
            pk.struct_fields.get("internal_hooks").map(|v| v.as_slice()),
            Some(&["allocate".to_string(), "deallocate".to_string()][..])
        );

        let pp = preprocess_source_for_tu_with_includes(
            src,
            &pk,
            &[],
            true,
            crate::type_resolver::TargetAbi::Lp64,
            Some(&main_c),
            &[dir.clone()],
        );
        assert_eq!(pp.source.lines().count(), src.lines().count());
        assert!(pp.source.contains("int alpha = 1;") && pp.source.contains("int beta = 2;"));
        assert!(pp.source.contains("int multi_line_fn(void)"));
        assert!(pp.source.contains("class  Widget") || pp.source.contains("class Widget"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn strips_multiline_block_comment_trailing_on_endif_directive() {
        let src = "\
#ifdef FOO
int a = 1;
#endif /* (HAVE_GETADDRINFO && HAVE_GETADDRINFO_THREADSAFE) ||
          HAVE_GETHOSTBYNAME_R */
#if 1
if (h) { x = 1; }
#endif
";
        let pk = scan_text(src);
        let pp = preprocess_source_for_tu(
            src,
            &pk,
            &[],
            false,
            crate::type_resolver::TargetAbi::Lp64,
        );
        assert!(
            !pp.source.contains("*/") && !pp.source.contains("HAVE_GETHOSTBYNAME_R"),
            "trailing multiline block comment after #endif must be stripped, got:\n{}",
            pp.source
        );
        assert!(pp.source.contains("if (h) { x = 1; }"));
    }
}
