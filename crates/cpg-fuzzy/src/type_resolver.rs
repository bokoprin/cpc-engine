//! Structured C/C++ Type System, Target ABI & Expression Type Resolver (`cpg-fuzzy`).
//! Preserves pointer depth (`T*`, `T**`), array lengths (`T[N]`), casts (`(Type*)x`, `static_cast<T>(x)`),
//! dereference/address-of, array subscript, template arguments (`std::vector<T>`, `std::unique_ptr<T>`),
//! multi-step member chains (`a->b->c`), and multiple-inheritance field lookup without Clang.

use crate::preproc::ProjectKnowledge;
use rustc_hash::FxHashMap;

/// Target data model / ABI for accurate `sizeof` and pointer/integer widths.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum TargetAbi {
    /// Linux / macOS / BSD 64-bit (`ptr=8, long=8, int=4`)
    Lp64,
    /// 32-bit ARM / RISC-V / x86 embedded (`ptr=4, long=4, int=4`)
    Ilp32,
    /// Windows 64-bit (`ptr=8, long=4, int=4`)
    Llp64,
    /// 16-bit MCU (AVR / MSP430) (`ptr=2, long=4, int=2`)
    Avr16,
}

impl Default for TargetAbi {
    fn default() -> Self {
        Self::Lp64
    }
}

impl TargetAbi {
    pub const fn ptr_size(self) -> u64 {
        match self {
            Self::Lp64 | Self::Llp64 => 8,
            Self::Ilp32 => 4,
            Self::Avr16 => 2,
        }
    }

    pub const fn long_size(self) -> u64 {
        match self {
            Self::Lp64 => 8,
            Self::Ilp32 | Self::Llp64 | Self::Avr16 => 4,
        }
    }

    pub const fn int_size(self) -> u64 {
        match self {
            Self::Lp64 | Self::Ilp32 | Self::Llp64 => 4,
            Self::Avr16 => 2,
        }
    }
}

/// Structured C/C++ type preserving pointer depth, array extent, qualifiers, and template args.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CType {
    pub base: String,
    pub ptr_depth: u8,
    pub array_len: Option<usize>,
    pub is_const: bool,
    pub is_unsigned: bool,
    pub is_fn_ptr: bool,
    pub template_args: Vec<String>,
}

impl CType {
    /// Parses a raw C/C++ type string and resolves typedef chains while accumulating pointer depth.
    pub fn parse(raw: &str, knowledge: &ProjectKnowledge) -> Self {
        let mut s = raw.trim().to_string();
        let is_const = s.contains("const ") || s.ends_with(" const") || s.contains("const*");
        let is_fn_ptr = s.contains("(*") && s.contains(")(");

        // Extract trailing array extent `[N]`
        let mut array_len: Option<usize> = None;
        if let Some(lb) = s.rfind('[') {
            if let Some(rb) = s.rfind(']') {
                if rb > lb {
                    let dim_str = s[lb + 1..rb].trim();
                    if let Some(v) = knowledge.eval_const(dim_str) {
                        if v >= 0 {
                            array_len = Some(v as usize);
                        }
                    }
                    s.truncate(lb);
                }
            }
        }

        // Count pointer indirections (`*`) outside template angle brackets
        let mut ptr_depth = count_top_level_stars(&s);
        let s_no_ptr = strip_top_level_stars_and_refs(&s);

        // Extract template arguments `<T1, T2>` if present
        let (base_raw, template_args) = split_template_args(&s_no_ptr);

        // Strip storage/type qualifiers
        let mut base = strip_qualifiers(&base_raw);
        let mut is_unsigned = base.contains("unsigned");

        // Resolve typedef chains while accumulating pointer depth and unsigned-ness
        for _ in 0..8 {
            if let Some(next) = knowledge.typedef_map.get(&base) {
                if next == &base {
                    break;
                }
                let next_stars = count_top_level_stars(next);
                ptr_depth = ptr_depth.saturating_add(next_stars);
                let next_clean = strip_qualifiers(&strip_top_level_stars_and_refs(next));
                if next_clean.contains("unsigned") {
                    is_unsigned = true;
                }
                if next_clean.is_empty() || next_clean == base {
                    break;
                }
                base = next_clean;
            } else {
                break;
            }
        }

        if !is_unsigned {
            let lower = base.to_ascii_lowercase();
            is_unsigned = lower.contains("unsigned")
                || matches!(
                    lower.as_str(),
                    "size_t"
                        | "uint8_t"
                        | "uint16_t"
                        | "uint32_t"
                        | "uint64_t"
                        | "uintptr_t"
                        | "u_int"
                        | "ulong"
                        | "uchar"
                        | "ushort"
                        | "uint"
                );
        }

        Self {
            base,
            ptr_depth,
            array_len,
            is_const,
            is_unsigned,
            is_fn_ptr,
            template_args,
        }
    }

    pub fn deref(&self) -> Self {
        let mut out = self.clone();
        if out.array_len.is_some() {
            out.array_len = None;
        } else if out.ptr_depth > 0 {
            out.ptr_depth -= 1;
        }
        out
    }

    pub fn addr_of(&self) -> Self {
        let mut out = self.clone();
        out.array_len = None;
        out.ptr_depth = out.ptr_depth.saturating_add(1);
        out
    }

    pub fn size_bytes(&self, knowledge: &ProjectKnowledge, abi: TargetAbi) -> i64 {
        if self.is_fn_ptr || (self.ptr_depth > 0 && self.array_len.is_none()) {
            return abi.ptr_size() as i64;
        }
        let elem_size: i64 = if self.ptr_depth > 0 {
            abi.ptr_size() as i64
        } else if let Some(rec) = knowledge.record_layouts.get(&self.base) {
            rec.size_bytes as i64
        } else {
            primitive_size_abi(&self.base, abi)
        };
        if let Some(len) = self.array_len {
            elem_size.saturating_mul(len as i64)
        } else {
            elem_size
        }
    }
}

fn count_top_level_stars(s: &str) -> u8 {
    let mut depth = 0i32;
    let mut stars = 0u8;
    for ch in s.chars() {
        match ch {
            '<' | '(' => depth += 1,
            '>' | ')' => depth = (depth - 1).max(0),
            '*' if depth == 0 => stars = stars.saturating_add(1),
            _ => {}
        }
    }
    stars
}

fn strip_top_level_stars_and_refs(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut depth = 0i32;
    for ch in s.chars() {
        match ch {
            '<' | '(' => {
                depth += 1;
                out.push(ch);
            }
            '>' | ')' => {
                depth = (depth - 1).max(0);
                out.push(ch);
            }
            '*' | '&' if depth == 0 => {}
            _ => out.push(ch),
        }
    }
    out.trim().to_string()
}

fn split_template_args(s: &str) -> (String, Vec<String>) {
    let Some(lt) = s.find('<') else {
        return (s.to_string(), Vec::new());
    };
    let Some(gt) = s.rfind('>') else {
        return (s.to_string(), Vec::new());
    };
    if gt <= lt {
        return (s.to_string(), Vec::new());
    }
    let base = s[..lt].trim().to_string();
    let inner = &s[lt + 1..gt];
    let mut args = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    for ch in inner.chars() {
        match ch {
            '<' | '(' => {
                depth += 1;
                cur.push(ch);
            }
            '>' | ')' => {
                depth -= 1;
                cur.push(ch);
            }
            ',' if depth == 0 => {
                let t = cur.trim().to_string();
                if !t.is_empty() {
                    args.push(t);
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    let t = cur.trim().to_string();
    if !t.is_empty() {
        args.push(t);
    }
    (base, args)
}

fn strip_qualifiers(s: &str) -> String {
    let mut tokens: Vec<&str> = Vec::new();
    for tok in s.split_whitespace() {
        if matches!(
            tok,
            "const"
                | "volatile"
                | "static"
                | "extern"
                | "register"
                | "mutable"
                | "inline"
                | "struct"
                | "class"
                | "union"
                | "enum"
                | "typename"
                | "restrict"
                | "__restrict"
                | "__restrict__"
        ) {
            continue;
        }
        tokens.push(tok);
    }
    tokens.join(" ")
}

fn primitive_size_abi(base: &str, abi: TargetAbi) -> i64 {
    match base {
        "char" | "uint8_t" | "int8_t" | "unsigned char" | "signed char" | "bool" | "_Bool" => 1,
        "short" | "short int" | "uint16_t" | "int16_t" | "unsigned short" | "unsigned short int" => 2,
        "int" | "signed" | "signed int" | "unsigned int" | "unsigned" => abi.int_size() as i64,
        "uint32_t" | "int32_t" | "float" => 4,
        "long" | "long int" | "unsigned long" | "unsigned long int" => abi.long_size() as i64,
        "long long"
        | "long long int"
        | "unsigned long long"
        | "unsigned long long int"
        | "uint64_t"
        | "int64_t"
        | "double" => 8,
        "long double" => 16,
        "size_t" | "ssize_t" | "ptrdiff_t" | "intptr_t" | "uintptr_t" => abi.ptr_size() as i64,
        "void" => 1,
        _ => abi.ptr_size() as i64, // unknown struct/opaque handle defaults to word size rather than 1
    }
}

pub fn clean_type_name(ty: &str) -> String {
    let stripped = strip_top_level_stars_and_refs(ty);
    let (base, _) = split_template_args(&stripped);
    strip_qualifiers(&base)
}

pub fn is_unsigned_type(ty: &str, knowledge: &ProjectKnowledge) -> bool {
    CType::parse(ty, knowledge).is_unsigned
}

pub fn estimate_type_size(ty: &str, knowledge: &ProjectKnowledge) -> i64 {
    estimate_type_size_abi(ty, knowledge, TargetAbi::default())
}

pub fn estimate_type_size_abi(ty: &str, knowledge: &ProjectKnowledge, abi: TargetAbi) -> i64 {
    CType::parse(ty, knowledge).size_bytes(knowledge, abi)
}

/// Resolves the structured `CType` of an expression (`var`, `(Type*)x`, `static_cast<T>(x)`,
/// `*p`, `&x`, `arr[i]`, `a->b->c`, `obj->get()->x`, `fn(...)`).
pub fn resolve_expr_ctype(
    expr: &str,
    var_types: &FxHashMap<String, String>,
    knowledge: &ProjectKnowledge,
) -> Option<CType> {
    let t = strip_outer_parens(expr.trim());
    if t.is_empty() {
        return None;
    }

    // 1. C++ named casts: `static_cast<Type>(expr)`, `reinterpret_cast<Type>(expr)`, etc.
    for cast_kw in ["static_cast<", "reinterpret_cast<", "const_cast<", "dynamic_cast<"] {
        if let Some(rest) = t.strip_prefix(cast_kw) {
            if let Some(gt) = find_matching_angle(rest) {
                let target_ty = &rest[..gt];
                return Some(CType::parse(target_ty, knowledge));
            }
        }
    }

    // 2. C-style cast: `(Type*)expr` or `(const struct Foo *)expr`
    if t.starts_with('(') {
        if let Some(rp) = find_matching_paren(t) {
            let inside = t[1..rp].trim();
            let after = t[rp + 1..].trim();
            if !after.is_empty() && looks_like_type_name(inside, knowledge) {
                return Some(CType::parse(inside, knowledge));
            }
        }
    }

    // 3. Unary dereference `*expr` / address-of `&expr`
    if let Some(inner) = t.strip_prefix('*') {
        return resolve_expr_ctype(inner, var_types, knowledge).map(|ct| ct.deref());
    }
    if let Some(inner) = t.strip_prefix('&') {
        if !inner.starts_with('&') {
            return resolve_expr_ctype(inner, var_types, knowledge).map(|ct| ct.addr_of());
        }
    }

    // 4. Multi-step member / call / subscript chain: `a->b[i].c->get()`
    let segments = split_member_chain(t);
    if segments.len() >= 2 {
        let mut cur = resolve_atom_ctype(segments[0], var_types, knowledge)?;
        for &seg in &segments[1..] {
            cur = resolve_member_step(&cur, seg, knowledge)?;
        }
        return Some(cur);
    }

    resolve_atom_ctype(t, var_types, knowledge)
}

fn resolve_atom_ctype(
    atom: &str,
    var_types: &FxHashMap<String, String>,
    knowledge: &ProjectKnowledge,
) -> Option<CType> {
    let t = strip_outer_parens(atom.trim());
    // Array subscript `base[idx]`
    if let Some(lb) = t.rfind('[') {
        if t.ends_with(']') {
            let base = t[..lb].trim();
            if let Some(ct) = resolve_atom_ctype(base, var_types, knowledge) {
                // STL container subscript `std::vector<T>` -> `T`
                if matches!(ct.base.as_str(), "std::vector" | "vector" | "std::array" | "array") {
                    if let Some(elem) = ct.template_args.first() {
                        return Some(CType::parse(elem, knowledge));
                    }
                }
                return Some(ct.deref());
            }
        }
    }
    // Function call `foo(...)`
    if let Some(lp) = t.find('(') {
        if t.ends_with(')') && !t.starts_with('(') {
            let fname = t[..lp].trim();
            let short = fname.rsplit("::").next().unwrap_or(fname);
            if let Some(rty) = knowledge
                .func_return_types
                .get(fname)
                .or_else(|| knowledge.func_return_types.get(short))
            {
                return Some(CType::parse(rty, knowledge));
            }
        }
    }
    // Simple variable
    if let Some(vty) = var_types.get(t) {
        return Some(CType::parse(vty, knowledge));
    }
    None
}

fn resolve_member_step(
    owner: &CType,
    seg: &str,
    knowledge: &ProjectKnowledge,
) -> Option<CType> {
    let s = seg.trim();
    // Handle trailing subscript on member `arr[i]`
    if let Some(lb) = s.rfind('[') {
        if s.ends_with(']') {
            let base = s[..lb].trim();
            let ct = resolve_member_step(owner, base, knowledge)?;
            if matches!(ct.base.as_str(), "std::vector" | "vector" | "std::array" | "array") {
                if let Some(elem) = ct.template_args.first() {
                    return Some(CType::parse(elem, knowledge));
                }
            }
            return Some(ct.deref());
        }
    }
    // Handle method call on member: `obj->get()` or `ptr.get()`
    if let Some(lp) = s.find('(') {
        if s.ends_with(')') {
            let mname = s[..lp].trim();
            // Smart pointer / container methods
            if matches!(
                owner.base.as_str(),
                "std::unique_ptr" | "unique_ptr" | "std::shared_ptr" | "shared_ptr"
            ) && mname == "get"
            {
                if let Some(elem) = owner.template_args.first() {
                    return Some(CType::parse(elem, knowledge).addr_of());
                }
            }
            if matches!(owner.base.as_str(), "std::vector" | "vector")
                && matches!(mname, "data" | "front" | "back" | "at")
            {
                if let Some(elem) = owner.template_args.first() {
                    let ct = CType::parse(elem, knowledge);
                    return Some(if mname == "data" { ct.addr_of() } else { ct });
                }
            }
            // Scoped method lookup `Owner::method` then fallback `method`
            let scoped = format!("{}::{}", owner.base, mname);
            if let Some(rty) = knowledge
                .func_return_types
                .get(&scoped)
                .or_else(|| knowledge.func_return_types.get(mname))
            {
                return Some(CType::parse(rty, knowledge));
            }
            return None;
        }
    }

    // Smart pointer transparent `->` member access (`std::unique_ptr<Foo> p; p->bar`)
    let lookup_base = if matches!(
        owner.base.as_str(),
        "std::unique_ptr" | "unique_ptr" | "std::shared_ptr" | "shared_ptr"
    ) {
        owner
            .template_args
            .first()
            .map(|t| clean_type_name(t))
            .unwrap_or_else(|| owner.base.clone())
    } else {
        owner.base.clone()
    };

    resolve_field_ctype(&lookup_base, s, knowledge)
}

/// Resolves the canonical base type name of an expression (backward-compatible wrapper).
pub fn resolve_expr_type(
    expr: &str,
    var_types: &FxHashMap<String, String>,
    knowledge: &ProjectKnowledge,
) -> Option<String> {
    resolve_expr_ctype(expr, var_types, knowledge).map(|ct| ct.base)
}

/// Normalizes `ctx->ops->write` into `OpsType::write` using multi-step member chain resolution.
pub fn canonical_callee_name(
    raw: &str,
    var_types: &FxHashMap<String, String>,
    knowledge: &ProjectKnowledge,
) -> String {
    let raw_t = raw.trim();
    // Handle C++ casts on receiver: `const_cast<const XMLNode*>(this)->FirstChildElement`
    if let Some((lhs, rhs)) = raw_t.rsplit_once("->") {
        let method = rhs.trim();
        let lhs_t = lhs.trim().trim_start_matches('(').trim_end_matches(')').trim();
        if let Some(lt) = lhs_t.find('<') {
            if let Some(gt) = lhs_t[lt + 1..].find('>') {
                let cast_ty = clean_type_name(&lhs_t[lt + 1..lt + 1 + gt]);
                if !cast_ty.is_empty() && !method.is_empty() {
                    return format!("{}::{}", cast_ty, method);
                }
            }
        }
    }

    let s = raw
        .trim()
        .trim_start_matches("(*")
        .trim_end_matches(')')
        .trim();
    if let Some((base, field)) = s.rsplit_once("->").or_else(|| s.rsplit_once('.')) {
        let base_clean = base.trim().trim_matches('(').trim_matches(')');
        let field_clean = field.trim();
        if let Some(ty) = resolve_expr_type(base_clean, var_types, knowledge) {
            return format!("{}::{}", ty, field_clean);
        }
        return format!("{}.{}", base_clean, field_clean);
    }
    if let Some((base, _)) = s.split_once('[') {
        return base.trim().to_string();
    }
    s.to_string()
}

pub fn classify_raii_kind(ty: &str) -> u8 {
    if ty.contains("lock_guard")
        || ty.contains("unique_lock")
        || ty.contains("scoped_lock")
        || ty.contains("shared_lock")
    {
        2
    } else if ty.contains("unique_ptr") || ty.contains("shared_ptr") || ty.contains("auto_ptr") {
        1
    } else {
        0
    }
}

fn strip_outer_parens(mut s: &str) -> &str {
    while s.starts_with('(') && s.ends_with(')') {
        if find_matching_paren(s) == Some(s.len() - 1) {
            s = s[1..s.len() - 1].trim();
        } else {
            break;
        }
    }
    s
}

fn find_matching_paren(s: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_matching_angle(s: &str) -> Option<usize> {
    let mut depth = 1i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' => depth += 1,
            '>' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn looks_like_type_name(s: &str, knowledge: &ProjectKnowledge) -> bool {
    if s.is_empty() || s.contains(';') || s.contains('=') || s.contains('+') {
        return false;
    }
    if s.contains('*')
        || s.starts_with("struct ")
        || s.starts_with("const ")
        || s.starts_with("unsigned ")
        || s.starts_with("signed ")
    {
        return true;
    }
    let cleaned = clean_type_name(s);
    knowledge.record_layouts.contains_key(&cleaned)
        || knowledge.typedef_map.contains_key(&cleaned)
        || matches!(
            cleaned.as_str(),
            "void"
                | "char"
                | "short"
                | "int"
                | "long"
                | "long long"
                | "float"
                | "double"
                | "bool"
                | "size_t"
                | "ssize_t"
                | "int8_t"
                | "uint8_t"
                | "int16_t"
                | "uint16_t"
                | "int32_t"
                | "uint32_t"
                | "int64_t"
                | "uint64_t"
                | "uintptr_t"
                | "intptr_t"
        )
}

fn split_member_chain(expr: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let bytes = expr.as_bytes();
    let mut i = 0usize;
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;

    while i < bytes.len() {
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = (paren - 1).max(0),
            b'[' => bracket += 1,
            b']' => bracket = (bracket - 1).max(0),
            b'<' if paren == 0 && bracket == 0 => angle += 1,
            b'>' if angle > 0 && paren == 0 && bracket == 0 => angle -= 1,
            b'-' if paren == 0
                && bracket == 0
                && angle == 0
                && i + 1 < bytes.len()
                && bytes[i + 1] == b'>' =>
            {
                let seg = expr[start..i].trim();
                if !seg.is_empty() {
                    parts.push(seg);
                }
                i += 2;
                start = i;
                continue;
            }
            b'.' if paren == 0 && bracket == 0 && angle == 0 => {
                let seg = expr[start..i].trim();
                if !seg.is_empty() {
                    parts.push(seg);
                }
                i += 1;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = expr[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn resolve_field_ctype(
    owner_ty: &str,
    field_name: &str,
    knowledge: &ProjectKnowledge,
) -> Option<CType> {
    let mut queue = vec![owner_ty.to_string()];
    let mut visited = rustc_hash::FxHashSet::default();
    let mut steps = 0usize;
    while let Some(cur_ty) = queue.pop() {
        if steps >= 12 || !visited.insert(cur_ty.clone()) {
            continue;
        }
        steps += 1;
        let short = cur_ty.rsplit("::").next().unwrap_or(&cur_ty);
        let Some(rec) = knowledge
            .record_layouts
            .get(&cur_ty)
            .or_else(|| knowledge.record_layouts.get(short))
        else {
            continue;
        };
        if let Some(fi) = rec.fields.iter().find(|f| f.name == field_name) {
            return Some(CType::parse(&fi.ty, knowledge));
        }
        for b in &rec.base_classes {
            queue.push(clean_type_name(b));
        }
        if let Some(ref b) = rec.base_class {
            queue.push(clean_type_name(b));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::preproc::{FieldInfo, RecordInfo};

    #[test]
    fn resolves_multilevel_member_chain_and_func_return_type() {
        let mut pk = ProjectKnowledge::default();
        pk.typedef_map.insert("my_ops_t".into(), "MyOps".into());
        pk.func_return_types.insert("get_ctx".into(), "Ctx*".into());
        pk.record_layouts.insert(
            "Ctx".into(),
            RecordInfo {
                name: "Ctx".into(),
                fields: vec![FieldInfo {
                    name: "ops".into(),
                    ty: "my_ops_t*".into(),
                    offset_bytes: 0,
                    size_bytes: 8,
                }],
                ..Default::default()
            },
        );
        let mut vars = FxHashMap::default();
        vars.insert("c".into(), "Ctx".into());

        assert_eq!(
            resolve_expr_type("c->ops", &vars, &pk).as_deref(),
            Some("MyOps")
        );
        assert_eq!(
            canonical_callee_name("c->ops->write", &vars, &pk),
            "MyOps::write"
        );
        assert_eq!(
            resolve_expr_type("get_ctx()", &vars, &pk).as_deref(),
            Some("Ctx")
        );
    }

    #[test]
    fn ctype_preserves_pointer_depth_casts_subscripts_templates_and_abi() {
        let mut pk = ProjectKnowledge::default();
        crate::builtins::seed_builtins(&mut pk);
        pk.typedef_map.insert("WidgetPtr".into(), "Widget*".into());
        pk.record_layouts.insert(
            "Widget".into(),
            RecordInfo {
                name: "Widget".into(),
                size_bytes: 32,
                align_bytes: 8,
                fields: vec![FieldInfo {
                    name: "val".into(),
                    ty: "uint32_t".into(),
                    offset_bytes: 0,
                    size_bytes: 4,
                }],
                ..Default::default()
            },
        );

        let ptr_ty = CType::parse("WidgetPtr*", &pk);
        assert_eq!(ptr_ty.base, "Widget");
        assert_eq!(ptr_ty.ptr_depth, 2);
        assert_eq!(ptr_ty.size_bytes(&pk, TargetAbi::Lp64), 8);
        assert_eq!(ptr_ty.size_bytes(&pk, TargetAbi::Ilp32), 4);
        assert_eq!(ptr_ty.deref().deref().size_bytes(&pk, TargetAbi::Lp64), 32);

        let mut vars = FxHashMap::default();
        vars.insert("raw".into(), "void*".into());
        vars.insert("vec".into(), "std::vector<Widget>".into());
        vars.insert("up".into(), "std::unique_ptr<Widget>".into());

        assert_eq!(
            resolve_expr_type("(Widget*)raw", &vars, &pk).as_deref(),
            Some("Widget")
        );
        assert_eq!(
            resolve_expr_type("static_cast<Widget*>(raw)", &vars, &pk).as_deref(),
            Some("Widget")
        );
        assert_eq!(
            resolve_expr_type("vec[0].val", &vars, &pk).as_deref(),
            Some("unsigned int")
        );
        assert_eq!(
            resolve_expr_type("up->val", &vars, &pk).as_deref(),
            Some("unsigned int")
        );
    }
}
