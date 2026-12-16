//! Joern names of CPG nodes for the exporters.
//!
//! - An expression that is lowered as a `CALL` but is not a function call (an operator, a field
//!   access, a subscript, a cast, an initializer list, `delete`) is named after its Joern operator,
//!   `<operator>.addition`, `<operator>.fieldAccess`, ..., so it never shares a name with a function
//!   or a field.
//! - A `METHOD`'s `FULL_NAME` is `name:signature`, which tells overloads and template instances apart;
//!   a `CALL` names the `METHOD` it calls in `METHOD_FULL_NAME` and `SIGNATURE`.

use cpg_core::{CsrView, EdgeLayer, MmapGraph, NodeFlags, NodeId, NodeKind, SymbolId};
use rustc_hash::FxHashMap;

/// Whether the exporters label nodes of this kind `CALL`.
#[inline]
pub(crate) fn is_call_kind(kind: u8) -> bool {
    NodeKind::flatgraph_label(kind) == "CALL"
}

fn binary_operator(op: &str) -> &'static str {
    match op {
        "+" => "<operator>.addition",
        "-" => "<operator>.subtraction",
        "*" => "<operator>.multiplication",
        "/" => "<operator>.division",
        "%" => "<operator>.modulo",
        "<<" => "<operator>.shiftLeft",
        ">>" => "<operator>.arithmeticShiftRight",
        "<" => "<operator>.lessThan",
        ">" => "<operator>.greaterThan",
        "<=" => "<operator>.lessEqualsThan",
        ">=" => "<operator>.greaterEqualsThan",
        "==" => "<operator>.equals",
        "!=" => "<operator>.notEquals",
        "&" => "<operator>.and",
        "^" => "<operator>.xor",
        "|" => "<operator>.or",
        "&&" | "and" => "<operator>.logicalAnd",
        "||" | "or" => "<operator>.logicalOr",
        "=" => "<operator>.assignment",
        "*=" => "<operator>.assignmentMultiplication",
        "/=" => "<operator>.assignmentDivision",
        "%=" => "<operator>.assignmentModulo",
        "+=" => "<operator>.assignmentPlus",
        "-=" => "<operator>.assignmentMinus",
        "<<=" => "<operator>.assignmentShiftLeft",
        ">>=" => "<operator>.assignmentArithmeticShiftRight",
        "&=" => "<operator>.assignmentAnd",
        "^=" => "<operator>.assignmentXor",
        "|=" => "<operator>.assignmentOr",
        "," => "<operator>.expressionList",
        ".*" | "->*" => "<operator>.pointerToMember",
        "<=>" => "<operator>.compare",
        _ => "<operator>.unknown",
    }
}

fn unary_operator(op: &str, postfix: bool) -> &'static str {
    match (op, postfix) {
        ("++", false) => "<operator>.preIncrement",
        ("++", true) => "<operator>.postIncrement",
        ("--", false) => "<operator>.preDecrement",
        ("--", true) => "<operator>.postDecrement",
        ("-", _) => "<operator>.minus",
        ("+", _) => "<operator>.plus",
        ("!" | "not", _) => "<operator>.logicalNot",
        ("~", _) => "<operator>.not",
        ("*", _) => "<operator>.indirection",
        ("&", _) => "<operator>.addressOf",
        _ => "<operator>.unknown",
    }
}

/// `p->f` and an implicit `this` member are indirect; `o.f` is direct. Clang spells both `p.f`, so
/// its accessed object's type decides: a pointer is accessed indirectly. Without a typed object
/// (the fuzzy front end), the spelling decides.
fn member_access(object_type: Option<&str>, access: &str) -> &'static str {
    match object_type {
        Some(ty) if is_pointer_type(ty) => "<operator>.indirectFieldAccess",
        Some(_) => "<operator>.fieldAccess",
        None => field_access(access),
    }
}

fn is_pointer_type(ty: &str) -> bool {
    let mut t = ty.trim();
    while let Some(rest) = t.strip_suffix("const").or_else(|| t.strip_suffix("volatile")).or_else(|| t.strip_suffix("restrict")) {
        t = rest.trim_end();
    }
    t.ends_with('*')
}

fn field_access(access: &str) -> &'static str {
    match (access.rfind("->"), access.rfind('.')) {
        (Some(arrow), Some(dot)) if dot > arrow => "<operator>.fieldAccess",
        (None, Some(_)) => "<operator>.fieldAccess",
        _ => "<operator>.indirectFieldAccess",
    }
}

/// The Joern operator a `CALL`-labelled node stands for, or `None` for a function call.
pub(crate) fn operator_name(graph: &MmapGraph, ast: Option<&CsrView<'_>>, nid: u32) -> Option<&'static str> {
    let i = nid as usize;
    let kind = graph.node_kinds()[i];
    let sym = graph.symbol_str(graph.node_syms()[i]);
    Some(match kind {
        k if k == NodeKind::MemberExpr.as_u8() => {
            let object = ast.and_then(|a| a.neighbors(NodeId(nid)).first().copied());
            let object_type = object
                .map(|o| graph.node_types()[o.0 as usize])
                .filter(|&t| t != SymbolId::NONE)
                .map(|t| graph.symbol_str(t))
                .filter(|t| !t.is_empty() && *t != "ANY");
            match (object, object_type) {
                // Only an implicit `this` leaves the object out.
                (None, _) if !sym.contains('.') && !sym.contains("->") => "<operator>.indirectFieldAccess",
                _ => member_access(object_type, sym),
            }
        }
        k if k == NodeKind::ArraySubscript.as_u8() => "<operator>.indirectIndexAccess",
        k if k == NodeKind::BinaryOp.as_u8() => binary_operator(sym),
        k if k == NodeKind::CastExpr.as_u8() => "<operator>.cast",
        k if k == NodeKind::InitListExpr.as_u8() => "<operator>.arrayInitializer",
        k if k == NodeKind::UnaryOp.as_u8() => {
            // `x++` starts where its operand starts; `++x` starts before it.
            let spans = graph.node_spans();
            let postfix = ast
                .and_then(|a| a.neighbors(NodeId(nid)).first())
                .is_some_and(|c| spans[c.0 as usize].start_byte == spans[i].start_byte && spans[c.0 as usize].len < spans[i].len);
            unary_operator(sym, postfix)
        }
        k if k == NodeKind::CallExpr.as_u8() && matches!(sym, "delete" | "delete[]") => "<operator>.delete",
        _ => return None,
    })
}

/// Joern names of the `METHOD`s and of the `CALL`s that call one of them.
pub(crate) struct JoernNames {
    /// METHOD node -> its signature, `ret (param, ...)`.
    signatures: FxHashMap<u32, String>,
    /// METHOD node -> `name:signature`.
    full_names: FxHashMap<u32, String>,
    /// CALL node -> the one METHOD it calls.
    call_targets: FxHashMap<u32, u32>,
}

impl JoernNames {
    pub(crate) fn compute(graph: &MmapGraph) -> Self {
        let kinds = graph.node_kinds();
        let syms = graph.node_syms();
        let types = graph.node_types();
        let flags = graph.node_flags();
        let ast = graph.edge_layer_raw(EdgeLayer::Ast.as_u32());
        let is_method = |k: u8| k == NodeKind::FunctionDecl.as_u8() || k == NodeKind::MethodDecl.as_u8();
        let type_str = |t: SymbolId| if t == SymbolId::NONE { "" } else { graph.symbol_str(t) };
        let mut signatures = FxHashMap::default();
        let mut full_names = FxHashMap::default();
        for (i, &k) in kinds.iter().enumerate() {
            if !is_method(k) {
                continue;
            }
            let ty = type_str(types[i]);
            // Clang records the function type; the fuzzy front end records the return type only.
            let sig = if ty.contains('(') {
                ty.to_string()
            } else {
                let params: Vec<&str> = ast
                    .as_ref()
                    .map(|a| {
                        a.neighbors(NodeId(i as u32))
                            .iter()
                            .filter(|c| kinds[c.0 as usize] == NodeKind::ParamDecl.as_u8())
                            .map(|c| match type_str(types[c.0 as usize]) {
                                "" => "ANY",
                                t => t,
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let suffix = if flags[i] & NodeFlags::IS_CONST != 0 { " const" } else { "" };
                format!("{} ({}){}", if ty.is_empty() { "ANY" } else { ty }, params.join(", "), suffix)
            };
            full_names.insert(i as u32, format!("{}:{}", graph.symbol_str(syms[i]), sig));
            signatures.insert(i as u32, sig);
        }
        let mut call_targets = FxHashMap::default();
        if let Some(call) = graph.edge_layer_raw(EdgeLayer::Call.as_u32()) {
            for (i, &k) in kinds.iter().enumerate() {
                if k != NodeKind::CallExpr.as_u8() {
                    continue;
                }
                // A unique method is enough. Do not allocate a Vec for every CALL
                // or enumerate more targets once ambiguity is established.
                let mut targets = call.neighbors(NodeId(i as u32)).iter()
                    .map(|t| t.0).filter(|&t| is_method(kinds[t as usize]));
                if let (Some(only), None) = (targets.next(), targets.next()) {
                    call_targets.insert(i as u32, only);
                }
            }
        }
        Self { signatures, full_names, call_targets }
    }

    pub(crate) fn method_full_name(&self, method: u32) -> Option<&str> {
        self.full_names.get(&method).map(String::as_str)
    }

    /// The signature of a METHOD, or of the METHOD a CALL calls.
    pub(crate) fn signature(&self, nid: u32) -> Option<&str> {
        let m = self.call_targets.get(&nid).copied().unwrap_or(nid);
        self.signatures.get(&m).map(String::as_str)
    }

    /// The `FULL_NAME` of the METHOD a CALL calls.
    pub(crate) fn called_full_name(&self, call: u32) -> Option<&str> {
        self.call_targets.get(&call).and_then(|m| self.method_full_name(*m))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn field_access_kinds() {
        assert_eq!(field_access("o.x"), "<operator>.fieldAccess");
        assert_eq!(field_access("p->x"), "<operator>.indirectFieldAccess");
        assert_eq!(field_access("x"), "<operator>.indirectFieldAccess");
        assert_eq!(field_access("p->o.x"), "<operator>.fieldAccess");
        assert_eq!(field_access("o.p->x"), "<operator>.indirectFieldAccess");
        assert_eq!(member_access(Some("struct Widget *"), "w.v"), "<operator>.indirectFieldAccess");
        assert_eq!(member_access(Some("Widget *const"), "w.v"), "<operator>.indirectFieldAccess");
        assert_eq!(member_access(Some("Widget"), "w.v"), "<operator>.fieldAccess");
        assert_eq!(member_access(None, "w->v"), "<operator>.indirectFieldAccess");
    }
}
