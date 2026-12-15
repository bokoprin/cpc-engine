//! Constructor and destructor calls are CALL nodes linked to their definitions, and a member call's
//! object is its RECEIVER: argument 0, with the written arguments numbered from 1 as Joern does.

mod common;

use cpg_analysis::{link_whole_program, solve_andersen_points_to, AnalysisConfig};
use cpg_builder::{merge_and_write_slab_with_extras, CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;
use cpg_core::MmapGraph;
use cpg_io::export_neo4j_csv_joern_parallel;
use std::collections::{BTreeMap, BTreeSet};

const SOURCE: &str = r#"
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
struct Plain { int x; };
struct Base { virtual int run(int x) { return x; } virtual ~Base() {} };
struct Impl : Base { int run(int x) override { return x * 2; } };
int helper(int x) { return x; }

int on_stack() { Widget w(3); return w.v_; }
int on_heap() { Widget* p = new Widget(4); int r = p->get(5, 6); delete p; return r; }
int temporary() { return Widget(7).get(8, 9); }
int derived() { Gadget g; return g.v_; }
int trivial() { Plain p = {1}; Plain q = p; return q.x + helper(2); }
int dispatch(Base* b) { return b->run(10); }
"#;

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

fn export(name: &str) -> Csv {
    let dir = std::env::temp_dir().join(format!("cpc-call-shape-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("shape.cpp");
    std::fs::write(&file, SOURCE).unwrap();
    let cmd = CompileCommand {
        directory: dir.clone(),
        file: file.clone(),
        arguments: vec!["clang++".into(), "-std=c++17".into(), file.to_string_lossy().into_owned()],
    };
    let shards = vec![ClangNativeExtractor::new(common::clang_bin()).extract(&cmd, 0).unwrap()];
    let points = solve_andersen_points_to(&shards);
    let linked = link_whole_program(&shards, &AnalysisConfig::default(), &points);
    let slab = dir.join("graph.cpgslab");
    merge_and_write_slab_with_extras(&shards, &linked.extra_nodes, &linked.extra_edges, &slab).unwrap();
    let graph = MmapGraph::open(&slab).unwrap();
    let neo = dir.join("neo4j");
    export_neo4j_csv_joern_parallel(&graph, &["shape.cpp".to_string()], &neo).unwrap();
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

impl Csv {
    const LABEL: usize = 1;
    const NAME: usize = 2;
    const FULL_NAME: usize = 3;
    const ARGUMENT_INDEX: usize = 12;

    fn method_of(&self, node: &str) -> String {
        let parent: BTreeMap<&str, &str> =
            self.edges.iter().filter(|e| e.2 == "AST").map(|e| (e.1.as_str(), e.0.as_str())).collect();
        let mut cur = node;
        while let Some(&p) = parent.get(cur) {
            if self.nodes[p][Self::LABEL] == "METHOD" {
                return self.nodes[p][Self::FULL_NAME].clone();
            }
            cur = p;
        }
        String::new()
    }

    /// (calling method, call FULL_NAME, called METHOD FULL_NAME) for every CALL edge.
    fn calls(&self) -> BTreeSet<(String, String, String)> {
        self.edges
            .iter()
            .filter(|e| e.2 == "CALL")
            .map(|(c, m, _)| (self.method_of(c), self.nodes[c][Self::FULL_NAME].clone(), self.nodes[m][Self::FULL_NAME].clone()))
            .collect()
    }

    fn call_nodes(&self, method: &str, full_name: &str) -> Vec<String> {
        self.nodes
            .values()
            .filter(|n| n[Self::LABEL] == "CALL" && n[Self::FULL_NAME] == full_name && self.method_of(&n[0]) == method)
            .map(|n| n[0].clone())
            .collect()
    }

    /// The (code-free) shape of a call: its receiver's NAME, and each ARGUMENT's NAME by ARGUMENT_INDEX.
    fn shape(&self, call: &str) -> (Vec<String>, BTreeMap<i32, String>) {
        let receivers = self
            .edges
            .iter()
            .filter(|e| e.0 == call && e.2 == "RECEIVER")
            .map(|e| self.nodes[&e.1][Self::NAME].clone())
            .collect();
        let arguments = self
            .edges
            .iter()
            .filter(|e| e.0 == call && e.2 == "ARGUMENT")
            .map(|e| (self.nodes[&e.1][Self::ARGUMENT_INDEX].parse().unwrap(), self.nodes[&e.1][Self::NAME].clone()))
            .collect();
        (receivers, arguments)
    }
}

fn triple(a: &str, b: &str, c: &str) -> (String, String, String) {
    (a.into(), b.into(), c.into())
}

#[test]
fn constructors_and_destructors_are_linked_calls() {
    let csv = export("ctor");
    let calls = csv.calls();
    for expected in [
        triple("on_stack", "Widget::Widget", "Widget::Widget"),
        triple("on_heap", "Widget::Widget", "Widget::Widget"),
        triple("on_heap", "Widget::~Widget", "Widget::~Widget"),
        triple("temporary", "Widget::Widget", "Widget::Widget"),
        triple("Gadget::Gadget", "Widget::Widget", "Widget::Widget"),
        triple("derived", "Gadget::Gadget", "Gadget::Gadget"),
        triple("Widget::Widget", "Widget::init", "Widget::init"),
    ] {
        assert!(calls.contains(&expected), "missing {expected:?} in {calls:#?}");
    }
    // Implicit, trivial constructors have no definition to call and stay out of the graph.
    assert!(calls.iter().all(|c| !c.1.starts_with("Plain::")), "{calls:#?}");
    assert!(csv.nodes.values().all(|n| !(n[Csv::LABEL] == "CALL" && n[Csv::FULL_NAME].starts_with("Plain::"))));
    // `new` constructs once: no duplicate CALL from the allocation and its initializer.
    assert_eq!(csv.call_nodes("on_heap", "Widget::Widget").len(), 1);
}

#[test]
fn member_call_object_is_receiver_and_argument_zero() {
    let csv = export("receiver");
    let shape = |method: &str, callee: &str| {
        let nodes = csv.call_nodes(method, callee);
        assert_eq!(nodes.len(), 1, "{method} -> {callee}: {nodes:?}");
        csv.shape(&nodes[0])
    };
    let args = |pairs: &[(i32, &str)]| pairs.iter().map(|&(i, n)| (i, n.to_string())).collect::<BTreeMap<_, _>>();

    assert_eq!(shape("on_heap", "Widget::get"), (vec!["p".to_string()], args(&[(0, "p"), (1, ""), (2, "")])));
    assert_eq!(shape("dispatch", "Base::run"), (vec!["b".to_string()], args(&[(0, "b"), (1, "")])));
    // Free functions and implicit `this` have no receiver: arguments still start at 1.
    assert_eq!(shape("trivial", "helper"), (vec![], args(&[(1, "")])));
    assert_eq!(shape("Widget::Widget", "Widget::init"), (vec![], args(&[])));
    // Constructor arguments start at 1 as well.
    assert_eq!(shape("on_stack", "Widget::Widget").1, args(&[(1, "")]));
}
