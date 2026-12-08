//! Lightweight C/C++ Type Resolver & Member-Chain Normalizer (`cpg-fuzzy`).
//! Resolves `a->b->c` member chains, function call return types, C++ `auto`,
//! typedef chains, and unsigned arithmetic types without requiring Clang.

use crate::preproc::ProjectKnowledge;
use rustc_hash::FxHashMap;

pub fn clean_type_name(ty: &str) -> String {
    ty.replace("const ", "")
        .replace("volatile ", "")
        .replace("static ", "")
        .replace("struct ", "")
        .replace("class ", "")
        .replace("union ", "")
        .replace('&', "")
        .replace('*', "")
        .trim()
        .to_string()
}

pub fn is_unsigned_type(ty: &str, knowledge: &ProjectKnowledge) -> bool {
    let resolved = knowledge.resolve_typedef(ty);
    let t = resolved.to_ascii_lowercase();
    t.contains("unsigned")
        || matches!(
            t.as_str(),
            "size_t" | "uint8_t" | "uint16_t" | "uint32_t" | "uint64_t" | "uintptr_t" | "u_int" | "ulong"
        )
}

pub fn estimate_type_size(ty: &str, knowledge: &ProjectKnowledge) -> i64 {
    let cleaned = clean_type_name(ty);
    let resolved = knowledge.resolve_typedef(&cleaned);
    if let Some(rec) = knowledge.record_layouts.get(&resolved) {
        return rec.size_bytes as i64;
    }
    match resolved.as_str() {
        "char" | "uint8_t" | "int8_t" | "unsigned char" | "signed char" | "bool" | "_Bool" => 1,
        "short" | "uint16_t" | "int16_t" | "unsigned short" => 2,
        "int" | "uint32_t" | "int32_t" | "float" | "unsigned int" | "unsigned" => 4,
        "long" | "uint64_t" | "int64_t" | "double" | "size_t" | "uintptr_t" => 8,
        _ => 1,
    }
}

/// Resolves the type of an expression such as `var`, `a->b->c`, `fn(...)`, or `(Type*)expr`.
pub fn resolve_expr_type(
    expr: &str,
    var_types: &FxHashMap<String, String>,
    knowledge: &ProjectKnowledge,
) -> Option<String> {
    let t = expr.trim();
    if t.is_empty() {
        return None;
    }
    // Function call `foo(...)`
    if let Some(lp) = t.find('(') {
        if t.ends_with(')') && !t.starts_with('(') {
            let fname = t[..lp].trim();
            if let Some(rty) = knowledge.func_return_types.get(fname) {
                return Some(knowledge.resolve_typedef(rty));
            }
        }
    }
    // Simple variable
    if let Some(vty) = var_types.get(t) {
        return Some(knowledge.resolve_typedef(vty));
    }
    // Multi-step member chain `a->b->c` or `a.b.c`
    let parts = split_member_chain(t);
    if parts.len() >= 2 {
        let mut cur_ty = var_types
            .get(parts[0])
            .map(|x| knowledge.resolve_typedef(x))?;
        for &fld in &parts[1..] {
            cur_ty = resolve_field_type(&cur_ty, fld, knowledge)?;
        }
        return Some(cur_ty);
    }
    None
}

/// Normalizes `ctx->ops->write` into `OpsType::write` using multi-step member chain resolution.
pub fn canonical_callee_name(
    raw: &str,
    var_types: &FxHashMap<String, String>,
    knowledge: &ProjectKnowledge,
) -> String {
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

fn split_member_chain(expr: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut rest = expr.trim();
    loop {
        let arrow = rest.find("->");
        let dot = rest.find('.');
        let next = match (arrow, dot) {
            (Some(a), Some(d)) => Some(if a < d { (a, 2) } else { (d, 1) }),
            (Some(a), None) => Some((a, 2)),
            (None, Some(d)) => Some((d, 1)),
            (None, None) => None,
        };
        match next {
            Some((pos, sep_len)) => {
                let seg = rest[..pos].trim().trim_matches('(').trim_matches(')');
                if !seg.is_empty() {
                    parts.push(seg);
                }
                rest = rest[pos + sep_len..].trim();
            }
            None => {
                let seg = rest.trim().trim_matches('(').trim_matches(')');
                if !seg.is_empty() {
                    parts.push(seg);
                }
                break;
            }
        }
    }
    parts
}

fn resolve_field_type(
    owner_ty: &str,
    field_name: &str,
    knowledge: &ProjectKnowledge,
) -> Option<String> {
    let mut cur_ty = owner_ty.to_string();
    for _ in 0..4 {
        let rec = knowledge.record_layouts.get(&cur_ty)?;
        if let Some(fi) = rec.fields.iter().find(|f| f.name == field_name) {
            return Some(knowledge.resolve_typedef(&fi.ty));
        }
        if let Some(ref base) = rec.base_class {
            cur_ty = knowledge.resolve_typedef(base);
        } else {
            break;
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
}
