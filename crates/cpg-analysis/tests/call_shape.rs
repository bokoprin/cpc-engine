//! The Joern shape of calls in the Neo4j export, for both front ends (Clang and the fuzzy fallback):
//! - constructor and destructor calls, written or implicit, are CALL nodes linked to their definitions;
//! - a member call's object is its RECEIVER: argument 0, with the written arguments numbered from 1;
//! - operators, field accesses, subscripts and casts are `<operator>.*` CALLs with ARGUMENT edges;
//! - a METHOD's FULL_NAME carries its signature, so overloads and template instances stay apart;
//! - member calls through a type alias, or inside a guarded statement macro, reach the class's method.

mod common;

use cpg_analysis::{link_whole_program, solve_andersen_points_to, AnalysisConfig};
use cpg_builder::{merge_and_write_slab_with_extras, CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;
use cpg_core::MmapGraph;
use cpg_fuzzy::FuzzyExtractor;
use cpg_io::export_neo4j_csv_joern_parallel;
use std::collections::{BTreeMap, BTreeSet};

const SOURCE: &str = r#"
struct First { ~First() {} };
struct Last { ~Last() {} };
struct Root { ~Root() {} };
struct Pack : Root { First first; Last last; };
struct Borrow { First& ref; Last value; };
void borrowed(First& a) { Borrow b{a, {}}; }
void ordered() { Pack p; }
void extended() { const First& ref = First{}; }
struct Parent { virtual ~Parent() = default; };
struct Child : Parent { ~Child() override {} };
void dispose(Parent* p) { delete p; }
struct Ancestor { virtual ~Ancestor() {} };
struct Leaf : Ancestor { ~Leaf() override {} };
void dispose_leaf(Ancestor* p) { delete p; }
void array_leaf(Ancestor* p) { delete[] p; }
struct Implicit : Parent { Last last; };
void use_implicit() { Parent* p = new Implicit; delete p; }
void non_owner(Child& c) { const Parent& alias = c; }
void extended_child() { const Parent& ref = Child{}; }
struct Shared { ~Shared() {} };
struct Left : virtual Shared { First a; };
struct Right : virtual Shared { Last b; };
struct Diamond : Left, Right {};
void diamond() { Diamond d; }
#include "parents.hpp"
struct HeaderDiamond : HL, HR {};
void header_diamond() { HeaderDiamond d; }
struct Reading { int get() { return 1; } int get() const { return 2; } };
int read_const(const Reading& r) { return r.get(); }
int read_mutable(Reading& r) { return r.get(); }
namespace outer {
int pick(int x) { return x; }
namespace inner {
int pick(int x) { return 2*x; }
int nested(int x) { return pick(x); }
}
int enclosing(int x) { return pick(x); }
}
namespace West { struct Mark {}; int choose(Mark); }
namespace East { struct Mark {}; int choose(Mark); }
int West::choose(West::Mark) { return 1; }
int East::choose(East::Mark) { return 2; }
int associated() { West::Mark m; return choose(m); }
struct Price { virtual int rate() { return 1; } };
struct Sale : Price { int rate() override { return 2; } };
int fixed_rate(Price* p) { return p->Price::rate(); }
struct Widget {
    explicit Widget(int v) : v_(v) { init(); }
    ~Widget() { fini(); }
    void init() {}
    void fini() {}
    int get(int a, int b) const { return v_ + a + b; }
    int v_;
};
struct Gadget : Widget {
    Gadget() : Widget(1) {}
};
struct Counter {
    Counter() { tick(); }
    ~Counter() { tock(); }
    void tick() {}
    void tock() {}
};
struct Gizmo : Counter {
    Gizmo() {}
    ~Gizmo() {}
};
struct Holder { Counter c; int n; };
struct Plain { int x; };
struct Base { virtual int run(int x) { return x; } virtual ~Base() {} };
struct Impl : Base { int run(int x) override { return x * 2; } };
struct Owner {
    Widget* wp;
    int use() { return wp->get(1, 2) + this->wp->get(3, 4); }
};
int helper(int x) { return x; }
int over(int x) { return x; }
int over(double x) { return (int)x; }
template<int N> int tag() { return N; }
int tags() { return tag<1>() + tag<2>(); }
struct Token { ~Token() {} };
Token make_token() { return Token{}; }
void consume_token(const Token&) {}
void use_token() { Token t = make_token(); consume_token(Token{}); }
void choose_child() { Parent* p = new Child; delete p; }
void replace_child(Parent* other) { Parent* p = new Child; p = other; delete p; }
template <class T> T twice(T x) { return x + x; }

int on_stack() { Widget w(3); return w.v_; }
int on_heap() { Widget* p = new Widget(4); int r = p->get(5, 6); delete p; return r; }
int temporary() { return Widget(7).get(8, 9); }
int derived() { Gadget g; return g.v_; }
int trivial() { Plain p = {1}; Plain q = p; return q.x + helper(2); }
int dispatch(Base* b) { return b->run(10); }
int implicit_base() { Gizmo z; return 0; }
int implicit_member() { Holder h; h.n = 1; return h.n; }
int overloads() { return over(1) + over(2.0) + twice(3) + (int)twice(4.0); }
using WidgetAlias = Widget;
#define GUARDED_INIT(w) if ((w).v_ != 0) { (w).init(); }
int through_alias(WidgetAlias& a) { GUARDED_INIT(a); return a.get(1, 2); }
long casted_call() { return (long)helper(5); }
int operators(int a, int* q, Widget* w) { int s = a + 1; s += q[0]; s = -s; s++; ++s; return s + w->v_ + (int)2.5; }
"#;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Front {
    Clang,
    Fuzzy,
}

struct Csv {
    nodes: BTreeMap<String, Vec<String>>,
    edges: Vec<(String, String, String)>,
}

fn fields(line: &str) -> Vec<String> {
    let (mut out, mut cur, mut quoted, mut chars) = (Vec::new(), String::new(), false, line.chars().peekable());
    while let Some(c) = chars.next() {
        match c {
            '"' if quoted && chars.peek() == Some(&'"') => {
                cur.push('"');
                chars.next();
            }
            '"' => quoted = !quoted,
            ',' if !quoted => out.push(std::mem::take(&mut cur)),
            _ => cur.push(c),
        }
    }
    out.push(cur);
    out
}

fn export(front: Front, name: &str) -> Csv {
    let dir = std::env::temp_dir().join(format!("cpc-call-shape-{front:?}-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("shape.cpp");
    std::fs::write(dir.join("parents.hpp"), r#"
struct SharedHeader {
    ~SharedHeader() {}
};
struct HL : virtual SharedHeader {
};
struct HR : virtual SharedHeader {
};
"#).unwrap();
    std::fs::write(&file, SOURCE).unwrap();
    let cmd = CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec!["clang++".into(), "-std=c++17".into(), file.to_string_lossy().into_owned()],
    };
    let shard = match front {
        Front::Clang => ClangNativeExtractor::new(common::clang_bin()).extract(&cmd, 0).unwrap(),
        Front::Fuzzy => FuzzyExtractor::new(&dir, std::slice::from_ref(&cmd)).extract(&cmd, 0).unwrap(),
    };
    let shards = vec![shard];
    let points = solve_andersen_points_to(&shards);
    let linked = link_whole_program(&shards, &AnalysisConfig::default(), &points);
    let slab = dir.join("graph.cpgslab");
    merge_and_write_slab_with_extras(&shards, &linked.extra_nodes, &linked.extra_edges, &slab).unwrap();
    let graph = MmapGraph::open(&slab).unwrap();
    let neo = dir.join("neo4j");
    export_neo4j_csv_joern_parallel(&graph, &["shape.cpp".to_string()], &neo).unwrap();
    let header = std::fs::read_to_string(neo.join("nodes_header.csv")).unwrap();
    assert_eq!(fields(header.trim_end())[Csv::SIGNATURE], "SIGNATURE:string");
    assert_eq!(fields(header.trim_end())[Csv::METHOD_FULL_NAME], "METHOD_FULL_NAME:string");
    let nodes = std::fs::read_to_string(neo.join("nodes_data.csv"))
        .unwrap()
        .lines()
        .map(fields)
        .map(|f| (f[0].clone(), f))
        .collect();
    let edges = std::fs::read_to_string(neo.join("edges_data.csv"))
        .unwrap()
        .lines()
        .map(fields)
        .map(|f| (f[0].clone(), f[1].clone(), f[2].clone()))
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    Csv { nodes, edges }
}

/// A METHOD FULL_NAME without its `:signature`.
fn unsigned(full_name: &str) -> String {
    // The name ends at the first `:` that is not part of a `::`.
    let b = full_name.as_bytes();
    (0..b.len())
        .find(|&i| b[i] == b':' && b.get(i + 1) != Some(&b':') && (i == 0 || b[i - 1] != b':'))
        .map_or(full_name, |i| &full_name[..i])
        .to_string()
}

impl Csv {
    const LABEL: usize = 1;
    const NAME: usize = 2;
    const FULL_NAME: usize = 3;
    const ARGUMENT_INDEX: usize = 12;
    const IS_EXTERNAL: usize = 13;
    const SIGNATURE: usize = 15;
    const METHOD_FULL_NAME: usize = 16;

    fn method_node_of(&self, node: &str) -> Option<String> {
        let parent: BTreeMap<&str, &str> =
            self.edges.iter().filter(|e| e.2 == "AST").map(|e| (e.1.as_str(), e.0.as_str())).collect();
        let mut cur = node;
        while let Some(&p) = parent.get(cur) {
            if self.nodes[p][Self::LABEL] == "METHOD" {
                return Some(p.to_string());
            }
            cur = p;
        }
        None
    }

    fn method_of(&self, node: &str) -> String {
        self.method_node_of(node).map(|m| unsigned(&self.nodes[&m][Self::FULL_NAME])).unwrap_or_default()
    }

    /// (calling method, call FULL_NAME, called METHOD) for every CALL edge, methods without signature.
    fn calls(&self) -> BTreeSet<(String, String, String)> {
        self.edges
            .iter()
            .filter(|e| e.2 == "CALL")
            .map(|(c, m, _)| (self.method_of(c), self.nodes[c][Self::FULL_NAME].clone(), unsigned(&self.nodes[m][Self::FULL_NAME])))
            .collect()
    }

    fn call_nodes(&self, method: &str, full_name: &str) -> Vec<String> {
        self.nodes
            .values()
            .filter(|n| n[Self::LABEL] == "CALL" && n[Self::FULL_NAME] == full_name && self.method_of(&n[0]) == method)
            .map(|n| n[0].clone())
            .collect()
    }

    fn call_targets(&self, call: &str) -> Vec<String> {
        self.edges.iter().filter(|e| e.0 == call && e.2 == "CALL").map(|e| e.1.clone()).collect()
    }

    /// The (code-free) shape of a call: its receiver's NAME, and each ARGUMENT's NAME by ARGUMENT_INDEX.
    fn shape(&self, call: &str) -> (Vec<String>, BTreeMap<i32, String>) {
        let receivers = self
            .edges
            .iter()
            .filter(|e| e.0 == call && e.2 == "RECEIVER")
            .map(|e| self.nodes[&e.1][Self::NAME].clone())
            .collect();
        (receivers, self.arguments(call))
    }

    fn arguments(&self, call: &str) -> BTreeMap<i32, String> {
        self.edges
            .iter()
            .filter(|e| e.0 == call && e.2 == "ARGUMENT")
            .map(|e| (self.nodes[&e.1][Self::ARGUMENT_INDEX].parse().unwrap(), self.nodes[&e.1][Self::NAME].clone()))
            .collect()
    }
}

fn triple(a: &str, b: &str, c: &str) -> (String, String, String) {
    (a.into(), b.into(), c.into())
}

fn constructors_and_destructors(front: Front) {
    let csv = export(front, "ctor");
    let calls = csv.calls();
    for expected in [
        triple("on_stack", "Widget::Widget", "Widget::Widget"),
        triple("on_heap", "Widget::Widget", "Widget::Widget"),
        triple("on_heap", "Widget::~Widget", "Widget::~Widget"),
        triple("temporary", "Widget::Widget", "Widget::Widget"),
        // A temporary is destroyed where its full expression ends.
        triple("temporary", "Widget::~Widget", "Widget::~Widget"),
        triple("Gadget::Gadget", "Widget::Widget", "Widget::Widget"),
        triple("derived", "Gadget::Gadget", "Gadget::Gadget"),
        triple("Widget::Widget", "Widget::init", "Widget::init"),
        // A local object is destroyed where its scope ends.
        triple("on_stack", "Widget::~Widget", "Widget::~Widget"),
        // Gadget's own destructor is implicit: it runs Widget's.
        triple("derived", "Widget::~Widget", "Widget::~Widget"),
        // Base initializers and destructors that are not written still run.
        triple("Gizmo::Gizmo", "Counter::Counter", "Counter::Counter"),
        triple("Gizmo::~Gizmo", "Counter::~Counter", "Counter::~Counter"),
        triple("implicit_base", "Gizmo::Gizmo", "Gizmo::Gizmo"),
        triple("implicit_base", "Gizmo::~Gizmo", "Gizmo::~Gizmo"),
        // Holder's constructor and destructor are implicit: they run its member's.
        triple("implicit_member", "Counter::Counter", "Counter::Counter"),
        triple("implicit_member", "Counter::~Counter", "Counter::~Counter"),
    ] {
        assert!(calls.contains(&expected), "{front:?}: missing {expected:?} in {calls:#?}");
    }
    // Implicit, trivial constructors have no definition to call and stay out of the graph.
    assert!(calls.iter().all(|c| !c.1.starts_with("Plain::")), "{front:?}: {calls:#?}");
    assert!(csv.nodes.values().all(|n| !(n[Csv::LABEL] == "CALL" && n[Csv::FULL_NAME].starts_with("Plain::"))));
    // `new` constructs once and a scope destroys its object once.
    assert_eq!(csv.call_nodes("on_heap", "Widget::Widget").len(), 1, "{front:?}");
    assert_eq!(csv.call_nodes("on_stack", "Widget::~Widget").len(), 1, "{front:?}");
    assert_eq!(csv.call_nodes("on_heap", "Widget::~Widget").len(), 1, "{front:?}");
    assert_eq!(csv.call_nodes("temporary", "Widget::~Widget").len(), 1, "{front:?}");
}

#[test]
fn constructors_and_destructors_are_linked_calls() {
    constructors_and_destructors(Front::Clang);
}

#[test]
fn fuzzy_constructors_and_destructors_are_linked_calls() {
    constructors_and_destructors(Front::Fuzzy);
}

fn receivers(front: Front) {
    let csv = export(front, "receiver");
    let shape = |method: &str, callee: &str| {
        let nodes = csv.call_nodes(method, callee);
        assert_eq!(nodes.len(), 1, "{front:?}: {method} -> {callee}: {nodes:?}");
        csv.shape(&nodes[0])
    };
    let args = |pairs: &[(i32, &str)]| pairs.iter().map(|&(i, n)| (i, n.to_string())).collect::<BTreeMap<_, _>>();
    let literal_args = |call: &(Vec<String>, BTreeMap<i32, String>)| call.1.keys().copied().collect::<Vec<_>>();

    let get = shape("on_heap", "Widget::get");
    assert_eq!(get.0, vec!["p".to_string()], "{front:?}");
    assert_eq!(get.1[&0], "p", "{front:?}");
    assert_eq!(literal_args(&get), vec![0, 1, 2], "{front:?}");
    let run = shape("dispatch", "Base::run");
    assert_eq!((run.0, literal_args(&shape("dispatch", "Base::run"))), (vec!["b".to_string()], vec![0, 1]), "{front:?}");
    // Free functions and implicit `this` have no receiver: arguments still start at 1.
    assert_eq!(literal_args(&shape("trivial", "helper")), vec![1], "{front:?}");
    assert!(shape("trivial", "helper").0.is_empty(), "{front:?}");
    assert_eq!(shape("Widget::Widget", "Widget::init"), (vec![], args(&[])), "{front:?}");
    // Constructor arguments start at 1 as well.
    assert_eq!(literal_args(&shape("on_stack", "Widget::Widget")), vec![1], "{front:?}");
    // A member call through a field resolves to the field's class.
    let calls = csv.calls();
    assert!(calls.contains(&triple("Owner::use", "Widget::get", "Widget::get")), "{front:?}: {calls:#?}");
    let through_field = csv.call_nodes("Owner::use", "Widget::get");
    assert_eq!(through_field.len(), 2, "{front:?}");
    let objects: BTreeSet<String> = through_field.iter().flat_map(|c| csv.shape(c).0).collect();
    // The implicit `this->wp` is the same field access as the written one.
    assert_eq!(objects, BTreeSet::from(["<operator>.indirectFieldAccess".to_string()]), "{front:?}");
}

#[test]
fn member_call_object_is_receiver_and_argument_zero() {
    receivers(Front::Clang);
}

#[test]
fn fuzzy_member_call_object_is_receiver_and_argument_zero() {
    receivers(Front::Fuzzy);
}

fn operators(front: Front) {
    let csv = export(front, "operators");
    let ops: BTreeMap<String, Vec<String>> = csv
        .nodes
        .values()
        .filter(|n| n[Csv::LABEL] == "CALL" && csv.method_of(&n[0]) == "operators")
        .fold(BTreeMap::new(), |mut m, n| {
            m.entry(n[Csv::NAME].clone()).or_default().push(n[0].clone());
            m
        });
    for name in [
        "<operator>.addition",
        "<operator>.assignmentPlus",
        "<operator>.assignment",
        "<operator>.indirectIndexAccess",
        "<operator>.minus",
        "<operator>.postIncrement",
        "<operator>.preIncrement",
        "<operator>.indirectFieldAccess",
        "<operator>.cast",
    ] {
        assert!(ops.contains_key(name), "{front:?}: no {name} in {:?}", ops.keys());
    }
    for (name, nodes) in &ops {
        for n in nodes {
            assert_eq!(&csv.nodes[n][Csv::FULL_NAME], name, "{front:?}");
            assert_eq!(&csv.nodes[n][Csv::METHOD_FULL_NAME], name, "{front:?}");
        }
    }
    // `a + 1`: both operands are arguments, numbered from 1.
    assert!(
        ops["<operator>.addition"].iter().any(|n| {
            let a = csv.arguments(n);
            a.keys().copied().collect::<Vec<_>>() == vec![1, 2] && a[&1] == "a"
        }),
        "{front:?}"
    );
    // `q[0]` and `w->v_`: the indexed or accessed object is argument 1.
    assert!(ops["<operator>.indirectIndexAccess"].iter().any(|n| csv.arguments(n).get(&1).map(String::as_str) == Some("q")));
    assert!(ops["<operator>.indirectFieldAccess"].iter().any(|n| csv.arguments(n).get(&1).map(String::as_str) == Some("w")));
    // `w.v_` is a direct field access of `w`.
    assert!(csv.nodes.values().any(|n| {
        n[Csv::NAME] == "<operator>.fieldAccess"
            && csv.method_of(&n[0]) == "on_stack"
            && csv.arguments(&n[0]).get(&1).map(String::as_str) == Some("w")
    }), "{front:?}");
    // A cast of a call is a cast like any other: the call is its argument.
    let casts: Vec<&Vec<String>> = csv
        .nodes
        .values()
        .filter(|n| n[Csv::NAME] == "<operator>.cast" && csv.method_of(&n[0]) == "casted_call")
        .collect();
    assert_eq!(casts.len(), 1, "{front:?}");
    assert!(csv.arguments(&casts[0][0]).values().any(|a| a == "helper"), "{front:?}: {:?}", csv.arguments(&casts[0][0]));
    // No CALL is named after a field or left without a name.
    for n in csv.nodes.values().filter(|n| n[Csv::LABEL] == "CALL") {
        assert!(!n[Csv::NAME].is_empty() && n[Csv::NAME] != "v_" && n[Csv::NAME] != "x", "{front:?}: {n:?}");
    }
}

#[test]
fn operators_are_named_calls_with_arguments() {
    operators(Front::Clang);
}

#[test]
fn fuzzy_operators_are_named_calls_with_arguments() {
    operators(Front::Fuzzy);
}

fn signatures(front: Front) {
    let csv = export(front, "signatures");
    // Every defined METHOD has its own FULL_NAME, `name:signature`.
    let defined: Vec<&Vec<String>> =
        csv.nodes.values().filter(|n| n[Csv::LABEL] == "METHOD" && n[Csv::IS_EXTERNAL] == "false").collect();
    let names: BTreeSet<&str> = defined.iter().map(|n| n[Csv::FULL_NAME].as_str()).collect();
    assert_eq!(names.len(), defined.len(), "{front:?}: {:#?}", defined.iter().map(|n| &n[Csv::FULL_NAME]).collect::<Vec<_>>());
    for n in &defined {
        assert_eq!(n[Csv::FULL_NAME], format!("{}:{}", unsigned(&n[Csv::FULL_NAME]), n[Csv::SIGNATURE]), "{front:?}");
    }
    let target_of = |callee: &str, nth: usize| {
        let mut nodes = csv.call_nodes("overloads", callee);
        nodes.sort_by_key(|n| csv.nodes[n][Csv::ORDER_OFFSET].parse::<i64>().unwrap());
        let call = &nodes[nth];
        let targets = csv.call_targets(call);
        assert_eq!(targets.len(), 1, "{front:?}: {callee}#{nth}");
        let m = &csv.nodes[&targets[0]];
        // The call names the METHOD it calls.
        assert_eq!(csv.nodes[call][Csv::METHOD_FULL_NAME], m[Csv::FULL_NAME], "{front:?}");
        assert_eq!(csv.nodes[call][Csv::SIGNATURE], m[Csv::SIGNATURE], "{front:?}");
        m[Csv::FULL_NAME].clone()
    };
    assert_eq!(target_of("over", 0), "over:int (int)", "{front:?}");
    assert_eq!(target_of("over", 1), "over:int (double)", "{front:?}");
    match front {
        // Clang instantiates the template for each argument type.
        Front::Clang => {
            assert_eq!(target_of("twice", 0), "twice<int>:int (int)");
            assert_eq!(target_of("twice", 1), "twice<double>:double (double)");
        }
        Front::Fuzzy => {
            assert_eq!(target_of("twice", 0), "twice:T (T)");
            assert_eq!(target_of("twice", 1), "twice:T (T)");
        }
    }
}

impl Csv {
    const ORDER_OFFSET: usize = 9;
}

#[test]
fn method_full_names_carry_signatures() {
    signatures(Front::Clang);
}

#[test]
fn fuzzy_method_full_names_carry_signatures() {
    signatures(Front::Fuzzy);
}

fn aliases_and_statement_macros(front: Front) {
    let calls = export(front, "alias").calls();
    for expected in [
        triple("through_alias", "Widget::get", "Widget::get"),
        triple("through_alias", "Widget::init", "Widget::init"),
    ] {
        assert!(calls.contains(&expected), "{front:?}: missing {expected:?} in {calls:#?}");
    }
}

#[test]
fn member_calls_through_aliases_and_statement_macros_are_linked() {
    aliases_and_statement_macros(Front::Clang);
}

#[test]
fn fuzzy_member_calls_through_aliases_and_statement_macros_are_linked() {
    aliases_and_statement_macros(Front::Fuzzy);
}

#[test]
fn clang_destruction_follows_cpp_lifetime_and_order() {
    let g = export(Front::Clang, "lifetime");
    let chain = ["Last::~Last", "First::~First", "Root::~Root"].map(|name| {
        let nodes = g.call_nodes("ordered", name);
        assert_eq!(nodes.len(), 1, "{name}");
        nodes[0].clone()
    });
    for pair in chain.windows(2) {
        assert!(g.edges.contains(&(pair[0].clone(), pair[1].clone(), "CFG".into())));
    }
}

fn virtual_destruction(front: Front) {
    let g = export(front, "virtual-dtor");
    assert!(g.call_nodes("borrowed", "First::~First").is_empty());
    assert_eq!(g.call_nodes("borrowed", "Last::~Last").len(), 1);
    assert_eq!(g.call_nodes("extended", "First::~First").len(), 1);
    assert_eq!(g.call_nodes("extended_child", "Child::~Child").len(), 1);
    assert!(g.call_nodes("non_owner", "Child::~Child").is_empty());
    assert!(g.call_nodes("non_owner", "Parent::~Parent").is_empty());
    assert_eq!(g.call_nodes("header_diamond", "SharedHeader::~SharedHeader").len(), 1);
    assert_eq!(g.call_nodes("diamond", "Shared::~Shared").len(), 1);
    assert_eq!(g.call_nodes("Implicit::~Implicit", "Last::~Last").len(), 1);
    assert!(g.edges.iter().any(|(a, b, k)| {
        k == "INDIRECT_CALL" && g.method_of(a) == "use_implicit"
            && unsigned(&g.nodes[b][Csv::FULL_NAME]) == "Implicit::~Implicit"
    }));
    let overrides = |caller: &str, target: &str| {
        g.edges.iter().any(|(a, b, kind)| {
            kind == "INDIRECT_CALL" && g.method_of(a) == caller && unsigned(&g.nodes[b][Csv::FULL_NAME]) == target
        })
    };
    assert!(overrides("dispose", "Child::~Child"));
    assert!(overrides("dispose_leaf", "Leaf::~Leaf"));
    assert!(g.calls().contains(&triple("Leaf::~Leaf", "Ancestor::~Ancestor", "Ancestor::~Ancestor")));
    assert!(!overrides("Leaf::~Leaf", "Leaf::~Leaf"));
    assert!(!overrides("array_leaf", "Leaf::~Leaf"));
    assert!(g.calls().contains(&triple("array_leaf", "Ancestor::~Ancestor", "Ancestor::~Ancestor")));
}

#[test]
fn clang_virtual_delete_and_fixed_base_destruction() {
    virtual_destruction(Front::Clang);
}

#[test]
fn fuzzy_virtual_delete_and_fixed_base_destruction() {
    virtual_destruction(Front::Fuzzy);
}

#[test]
fn clang_distinguishes_template_values_and_elided_temporaries() {
    let g = export(Front::Clang, "value-identity");
    let names: BTreeSet<_> = g.call_nodes("tags", "tag").into_iter()
        .map(|id| g.nodes[&id][Csv::METHOD_FULL_NAME].clone()).collect();
    assert_eq!(names, BTreeSet::from(["tag<1>:int (void)".into(), "tag<2>:int (void)".into()]));
    assert!(g.call_nodes("make_token", "Token::~Token").is_empty());
    assert_eq!(g.call_nodes("use_token", "Token::~Token").len(), 2);
    let targets = |caller: &str| -> BTreeSet<String> {
        g.edges.iter().filter(|(a, _, kind)| kind == "INDIRECT_CALL" && g.method_of(a) == caller)
            .map(|(_, b, _)| unsigned(&g.nodes[b][Csv::FULL_NAME])).collect()
    };
    assert_eq!(targets("choose_child"), BTreeSet::from(["Child::~Child".into()]));
    assert!(targets("replace_child").contains("Implicit::~Implicit"));
}

#[test]
fn fuzzy_qualified_calls_and_unique_associated_namespace() {
    let g = export(Front::Fuzzy, "qualification");
    let targets = |caller: &str| -> BTreeSet<_> {
        g.edges.iter().filter(|(a, _, k)| (k == "CALL" || k == "INDIRECT_CALL")
            && g.method_of(a) == caller)
            .map(|(_, b, _)| unsigned(&g.nodes[b][Csv::FULL_NAME])).collect()
    };
    assert_eq!(targets("fixed_rate"), BTreeSet::from(["Price::rate".to_string()]));
    let offsets = |caller: &str| -> BTreeSet<_> {
        g.edges.iter().filter(|(a, _, k)| k == "CALL" && g.method_of(a) == caller)
            .map(|(_, b, _)| g.nodes[b][Csv::ORDER_OFFSET].parse::<usize>().unwrap()).collect()
    };
    assert_eq!(offsets("read_const"), BTreeSet::from([SOURCE.find("int get() const").unwrap()]));
    assert_eq!(offsets("read_mutable"), BTreeSet::from([SOURCE.find("int get() {").unwrap()]));
    assert_eq!(targets("outer::inner::nested"), BTreeSet::from(["outer::inner::pick".to_string()]));
    assert_eq!(targets("outer::enclosing"), BTreeSet::from(["outer::pick".to_string()]));
    assert_eq!(targets("associated"), BTreeSet::from(["West::choose".to_string()]));
}
