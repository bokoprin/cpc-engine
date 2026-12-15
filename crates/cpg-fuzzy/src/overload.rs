//! C++ overload choice without a compiler: parameter types read from declarations, argument types
//! guessed from the call, and a compatibility score per candidate.
//!
//! A candidate is dropped only when an argument certainly cannot convert to its parameter (a class
//! pointer to an unrelated class pointer, a pointer to an integer, ...). Unknown types never drop a
//! candidate, so the choice degrades to "no choice" rather than to a wrong one.

use crate::preproc::ProjectKnowledge;
use crate::type_resolver::CType;

/// One declared parameter list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sig {
    /// Parameter types as written, without names and default values (`const char*`, `Widget&`).
    pub params: Vec<String>,
    /// Parameters without a default value.
    pub required: usize,
}

impl Sig {
    pub fn accepts_arity(&self, n: usize) -> bool {
        n >= self.required && n <= self.params.len()
    }
}

/// The argument type of one call argument.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArgTy {
    Unknown,
    /// `0`, `NULL`, `nullptr`: an integer and a null pointer at once.
    Null,
    Type(String),
}

/// Splits `a, b<c, d>, e(f, g)` at its top-level commas.
pub fn split_top_level(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, 0usize);
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '<' | '[' | '{' => depth += 1,
            ')' | '>' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&s[start..]);
    out
}

const TYPE_WORDS: &[&str] = &[
    "const", "volatile", "unsigned", "signed", "struct", "class", "enum", "union", "typename", "long",
    "short", "int", "char", "bool", "float", "double", "void", "wchar_t", "auto",
];

fn is_ident(s: &str) -> bool {
    let mut cs = s.chars();
    cs.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Tidies a written type: single spaces, none before `*` and `&`.
pub fn pretty_type(s: &str) -> String {
    let joined = s.split_whitespace().collect::<Vec<_>>().join(" ");
    joined.replace(" *", "*").replace(" &", "&")
}

/// The type of one written parameter (`const Widget& w = Widget()` -> `const Widget&`), and whether
/// it has a default value. `None` for an empty list's `void` or `...`.
pub fn param_type(p: &str) -> Option<(String, bool)> {
    let mut p = p.trim();
    let mut has_default = false;
    if let Some(eq) = split_top_level_eq(p) {
        p = p[..eq].trim();
        has_default = true;
    }
    if p.is_empty() || p == "void" || p == "..." {
        return None;
    }
    // `T name[N]` keeps its array as `[]`.
    let (body, array) = match p.find('[') {
        Some(lb) if !p[..lb].contains('<') || p[..lb].contains('>') => (p[..lb].trim_end(), "[]"),
        _ => (p, ""),
    };
    // A trailing identifier is the parameter name, unless it is part of the type itself.
    let end = body.trim_end();
    let name_start = end
        .char_indices()
        .rev()
        .take_while(|&(_, c)| c.is_ascii_alphanumeric() || c == '_')
        .last()
        .map(|(i, _)| i)
        .unwrap_or(end.len());
    let name = &end[name_start..];
    let before = end[..name_start].trim_end();
    let before_core = before.trim_end_matches(['*', '&', ' ']);
    let names_a_param = is_ident(name)
        && !TYPE_WORDS.contains(&name)
        && !before_core.is_empty()
        && !before_core.split_whitespace().all(|w| matches!(w, "const" | "volatile" | "struct" | "class" | "enum" | "union" | "typename"))
        && !before.ends_with("::");
    let ty = if names_a_param { before } else { end };
    let ty = pretty_type(&format!("{}{}", ty, array));
    if ty.is_empty() {
        None
    } else {
        Some((ty, has_default))
    }
}

fn split_top_level_eq(s: &str) -> Option<usize> {
    let mut depth = 0i32;
    let b = s.as_bytes();
    for (i, &c) in b.iter().enumerate() {
        match c {
            b'(' | b'<' | b'[' | b'{' => depth += 1,
            b')' | b'>' | b']' | b'}' => depth -= 1,
            b'=' if depth == 0 && b.get(i + 1) != Some(&b'=') && i > 0 && !matches!(b[i - 1], b'=' | b'!' | b'<' | b'>') => {
                return Some(i)
            }
            _ => {}
        }
    }
    None
}

/// A parameter list's signature from its written text (the part between the parentheses).
pub fn sig_from_params(params: &str) -> Sig {
    let mut out = Sig { params: Vec::new(), required: 0 };
    if params.trim().is_empty() {
        return out;
    }
    for p in split_top_level(params) {
        if let Some((ty, has_default)) = param_type(p) {
            if !has_default {
                out.required = out.params.len() + 1;
            }
            out.params.push(ty);
        }
    }
    out
}

/// A declaration line's function name and signature: `BOOL Register(AlarmID id, Sub* s);`,
/// `explicit Widget(int v) : v_(v) {`, `int get() const override;`.
pub fn parse_decl_line(line: &str) -> Option<(String, Sig)> {
    let line = line.trim();
    if line.starts_with('#') || line.starts_with("//") || line.starts_with("return") || line.starts_with("typedef") {
        return None;
    }
    let lp = line.find('(')?;
    let before = line[..lp].trim_end();
    if before.contains('=') || before.contains('(') || before.contains("operator") {
        return None;
    }
    let raw_name = before.split_whitespace().last()?;
    let name = raw_name.trim_start_matches(['*', '&']);
    let short = name.rsplit("::").next().unwrap_or(name);
    let short_core = short.strip_prefix('~').unwrap_or(short);
    if !is_ident(short_core)
        || matches!(short_core, "if" | "for" | "while" | "switch" | "return" | "sizeof" | "catch" | "decltype")
    {
        return None;
    }
    let mut depth = 0i32;
    let mut rp = None;
    for (i, ch) in line[lp..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    rp = Some(lp + i);
                    break;
                }
            }
            _ => {}
        }
    }
    let rp = rp?;
    let after = line[rp + 1..].trim_start();
    let after_ok = after.is_empty()
        || after.starts_with(';')
        || after.starts_with('{')
        || after.starts_with(':')
        || after.starts_with("const")
        || after.starts_with("override")
        || after.starts_with("final")
        || after.starts_with("noexcept")
        || after.starts_with("= 0")
        || after.starts_with("=0")
        || after.starts_with("= default")
        || after.starts_with("= delete");
    // A bare `name(args);` with no return type is a call, unless it is a constructor or destructor.
    let has_return_type = before.split_whitespace().count() >= 2;
    let is_structor = short.starts_with('~') || name.rsplit("::").nth(1).is_some_and(|c| c == short);
    if !after_ok || (!has_return_type && !is_structor && !after.starts_with('{') && !after.starts_with(':')) {
        return None;
    }
    Some((name.to_string(), sig_from_params(&line[lp + 1..rp])))
}

/// A type resolved through typedefs: its base name and pointer depth (arrays count as pointers).
fn resolve(ty: &str, k: &ProjectKnowledge) -> (String, u8) {
    let ct = CType::parse(ty, k);
    let array = ty.contains('[') as u8;
    let base = ct.base.trim().to_string();
    (base, ct.ptr_depth.saturating_add(array))
}

/// The canonical spelling of a parameter type, the same in a declaration and its definition.
pub fn canonical_type(ty: &str, k: &ProjectKnowledge) -> String {
    let (base, depth) = resolve(ty, k);
    let base = base.split_whitespace().collect::<Vec<_>>().join(" ");
    format!("{}{}", base, "*".repeat(depth as usize))
}

/// The key that names one overload: `Class::method(int,Widget*)`.
pub fn overload_key(name: &str, sig: &Sig, k: &ProjectKnowledge) -> String {
    let params: Vec<String> = sig.params.iter().map(|p| canonical_type(p, k)).collect();
    format!("{}({})", name, params.join(","))
}

pub fn is_arith(base: &str) -> bool {
    let b = base.trim();
    if b.is_empty() {
        return false;
    }
    let fixed = |s: &str| {
        let s = s.strip_prefix("std::").unwrap_or(s);
        let core = s.strip_prefix('u').unwrap_or(s);
        (core.starts_with("int") && core.ends_with("_t") && core[3..core.len() - 2].chars().all(|c| c.is_ascii_digit()))
            || matches!(s, "size_t" | "ssize_t" | "ptrdiff_t" | "intptr_t" | "uintptr_t" | "intmax_t" | "uintmax_t" | "wchar_t" | "char16_t" | "char32_t")
    };
    fixed(b)
        || b.split_whitespace().all(|w| {
            matches!(w, "unsigned" | "signed" | "int" | "long" | "short" | "char" | "bool" | "float" | "double" | "_Bool")
        })
}

fn is_float(base: &str) -> bool {
    base.contains("float") || base.contains("double")
}

/// What a candidate needs from the rest of the extractor: which names are classes, and the class
/// hierarchy.
pub trait ClassWorld {
    fn is_class(&self, name: &str) -> bool;
    /// Whether `derived` is `base` or derives from it.
    fn derives_from(&self, derived: &str, base: &str) -> bool;
}

fn short_name(s: &str) -> &str {
    s.rsplit("::").next().unwrap_or(s)
}

/// How well one argument fits one parameter: `None` when it cannot, higher when it fits better.
pub fn score(arg: &ArgTy, param: &str, k: &ProjectKnowledge, world: &dyn ClassWorld) -> Option<u32> {
    let (pb, pd) = resolve(param, k);
    let p_known = |b: &str| is_arith(b) || world.is_class(b) || b == "void";
    match arg {
        ArgTy::Unknown => Some(1),
        ArgTy::Null => {
            if pd > 0 || is_arith(&pb) {
                Some(2)
            } else if world.is_class(&pb) {
                Some(0)
            } else {
                Some(1)
            }
        }
        ArgTy::Type(a) => {
            let (ab, ad) = resolve(a, k);
            let same = ab == pb || short_name(&ab) == short_name(&pb);
            match (ad, pd) {
                (0, 0) => {
                    if is_arith(&ab) && is_arith(&pb) {
                        Some(if same { 3 } else if is_float(&ab) == is_float(&pb) { 2 } else { 1 })
                    } else if world.is_class(&ab) && world.is_class(&pb) {
                        if same {
                            Some(3)
                        } else if world.derives_from(&ab, &pb) {
                            Some(2)
                        } else {
                            None
                        }
                    } else if same && !ab.is_empty() {
                        Some(3)
                    } else if p_known(&ab) && p_known(&pb) {
                        // An arithmetic value and a class may still meet through a converting
                        // constructor or a conversion operator.
                        Some(0)
                    } else {
                        Some(1)
                    }
                }
                (a_d, p_d) if a_d > 0 && p_d > 0 => {
                    if pb == "void" && p_d == 1 {
                        Some(1)
                    } else if a_d != p_d {
                        if p_known(&ab) && p_known(&pb) {
                            None
                        } else {
                            Some(0)
                        }
                    } else if same {
                        Some(3)
                    } else if world.is_class(&ab) && world.is_class(&pb) && world.derives_from(&ab, &pb) {
                        Some(2)
                    } else if p_known(&ab) && p_known(&pb) {
                        None
                    } else {
                        Some(1)
                    }
                }
                (0, _) => {
                    // A value for a pointer parameter.
                    if is_arith(&ab) || world.is_class(&ab) {
                        None
                    } else {
                        Some(0)
                    }
                }
                _ => {
                    // A pointer for a value parameter: only `bool` or a class's converting constructor.
                    if pb == "bool" {
                        Some(1)
                    } else if is_arith(&pb) {
                        None
                    } else {
                        Some(0)
                    }
                }
            }
        }
    }
}

/// The one candidate that fits the arguments best, if exactly one does.
pub fn choose(cands: &[&Sig], args: &[ArgTy], k: &ProjectKnowledge, world: &dyn ClassWorld) -> Option<usize> {
    let mut best: Option<(u32, usize)> = None;
    let mut tied = false;
    for (i, sig) in cands.iter().enumerate() {
        if !sig.accepts_arity(args.len()) {
            continue;
        }
        let mut total = 0u32;
        let mut viable = true;
        for (a, p) in args.iter().zip(&sig.params) {
            match score(a, p, k, world) {
                Some(s) => total += s,
                None => {
                    viable = false;
                    break;
                }
            }
        }
        if !viable {
            continue;
        }
        // An exact parameter count beats one filled by default values.
        if sig.params.len() == args.len() {
            total += 1;
        }
        match best {
            Some((b, _)) if total < b => {}
            Some((b, _)) if total == b => tied = true,
            _ => {
                best = Some((total, i));
                tied = false;
            }
        }
    }
    if tied {
        None
    } else {
        best.map(|(_, i)| i)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct World;
    impl ClassWorld for World {
        fn is_class(&self, n: &str) -> bool {
            matches!(n, "Base" | "Derived" | "Other")
        }
        fn derives_from(&self, d: &str, b: &str) -> bool {
            d == b || (d == "Derived" && b == "Base")
        }
    }

    #[test]
    fn parameter_types_drop_names_and_defaults() {
        assert_eq!(param_type("const Widget& w = Widget()"), Some(("const Widget&".into(), true)));
        assert_eq!(param_type("EquipmentSubsystem* inSubsystemP"), Some(("EquipmentSubsystem*".into(), false)));
        assert_eq!(param_type("EquipmentSubsystem *inSubsystemP"), Some(("EquipmentSubsystem*".into(), false)));
        assert_eq!(param_type("unsigned int"), Some(("unsigned int".into(), false)));
        assert_eq!(param_type("AlarmID"), Some(("AlarmID".into(), false)));
        assert_eq!(param_type("char name[128]"), Some(("char[]".into(), false)));
        assert_eq!(param_type("std::map<int, int> m"), Some(("std::map<int, int>".into(), false)));
        assert_eq!(param_type("void"), None);
    }

    #[test]
    fn declaration_lines() {
        let (n, s) = parse_decl_line("    BOOL RegisterAlarm(AlarmID inAlarmID, EquipmentSubsystem* inSubsystemP);").unwrap();
        assert_eq!(n, "RegisterAlarm");
        assert_eq!(s.params, vec!["AlarmID", "EquipmentSubsystem*"]);
        let (n, s) = parse_decl_line("explicit Widget(int v) : v_(v) { init(); }").unwrap();
        assert_eq!((n.as_str(), s.params.len()), ("Widget", 1));
        assert!(parse_decl_line("    foo(1, 2);").is_none());
        assert!(parse_decl_line("    int x = f(2);").is_none());
        let (_, s) = parse_decl_line("int f(int a, int b = 2) const;").unwrap();
        assert_eq!((s.params.len(), s.required), (2, 1));
    }

    #[test]
    fn choice_follows_conversions() {
        let k = ProjectKnowledge::default();
        let int_sig = Sig { params: vec!["int".into()], required: 1 };
        let dbl_sig = Sig { params: vec!["double".into()], required: 1 };
        let cands = [&int_sig, &dbl_sig];
        assert_eq!(choose(&cands, &[ArgTy::Type("int".into())], &k, &World), Some(0));
        assert_eq!(choose(&cands, &[ArgTy::Type("double".into())], &k, &World), Some(1));
        assert_eq!(choose(&cands, &[ArgTy::Unknown], &k, &World), None);

        let base_sig = Sig { params: vec!["int".into(), "Base*".into()], required: 2 };
        let name_sig = Sig { params: vec!["int".into(), "char[]".into()], required: 2 };
        let other_sig = Sig { params: vec!["int".into(), "Other*".into()], required: 2 };
        let cands = [&base_sig, &name_sig, &other_sig];
        let args = [ArgTy::Type("int".into()), ArgTy::Type("Derived*".into())];
        assert_eq!(choose(&cands, &args, &k, &World), Some(0));
    }
}
