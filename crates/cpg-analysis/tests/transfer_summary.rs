mod common;
use cpg_analysis::compute_function_summaries;
use cpg_builder::{CompileCommand, TuExtractor};
use cpg_clang::ClangNativeExtractor;

#[test]
fn cross_unit_value_and_output_positions() {
    let sources = [
        "int fixed(void) { return 7; }
         unsigned char narrow(void) { return 256; }
         int varying(int flag) { if (flag) return 7; return 0; }
         void fill(int *dst, int *src) { *dst = *src; }
         void copies(int *src, int *dst) { int *q = dst; int *r = q; *r = *src; }
         void shadow(int *p) { int local; { int *p = &local; *p = 1; } }
         void local(int *p) { int **q = &p; *q = 0; }
         int combine(int a, int b) { return a + b; }",
        "int fixed(void); int varying(int); void fill(int *, int *); int combine(int,int);
         int relay(void) { return fixed(); }
         int conditional(int x) { if (x) return fixed(); return 0; }
         int forward(int x) { return varying(x); }
         void reverse(int *input, int *output) { fill(output, input); }
         int sample(void) { return combine(1, 0) + combine(2, 3); }",
    ];
    let s = summarize(&sources, "baseline");
    for name in ["fixed", "relay"] {
        assert!(s.returns_nonzero.contains(name), "{name}");
    }
    for name in ["narrow", "varying", "conditional", "forward"] {
        assert!(!s.returns_nonzero.contains(name), "{name}");
    }
    assert_eq!(s.nonzero_params["combine"], [0].into_iter().collect());
    assert!(!s.written_params.contains_key("shadow"));
    assert!(!s.written_params.contains_key("local"));
    assert_eq!(s.written_params["copies"], [1].into_iter().collect());
    assert_eq!(s.written_params["fill"], [0].into_iter().collect());
    assert_eq!(s.written_params["reverse"], [1].into_iter().collect());
}

fn summarize(sources: &[&str], case: &str) -> cpg_analysis::FunctionSummaries {
    let extractor = ClangNativeExtractor::new(common::clang_bin());
    let mut shards = Vec::new();
    for (idx, source) in sources.iter().copied().enumerate() {
        let directory = std::env::temp_dir();
        let file = directory.join(format!(
            "cpc-transfer-{case}-{}-{idx}.c",
            std::process::id()
        ));
        std::fs::write(&file, source).unwrap();
        let cmd = CompileCommand {
            directory,
            file: file.clone(),
            arguments: vec![
                "clang".into(),
                "-std=c11".into(),
                file.to_string_lossy().into_owned(),
            ],
        };
        let shard = extractor.extract(&cmd, idx);
        std::fs::remove_file(file).unwrap();
        shards.push(shard.unwrap());
    }
    compute_function_summaries(&shards)
}

#[test]
fn transfer_matrix_across_translation_units() {
    use std::fmt::Write;
    let mut defs = String::new();
    let mut callers = String::new();
    for i in 1..=100 {
        let (dst, src) = if i % 2 == 0 { ("a", "b") } else { ("b", "a") };
        let mut chain = dst.to_owned();
        let mut aliases = String::new();
        for j in 0..=(i % 4) {
            write!(aliases, "int *p{j} = {chain}; ").unwrap();
            chain = format!("p{j}");
        }
        writeln!(
            defs,
            "
            int n{i}(void) {{ return {i}; }}
            int m{i}(int v) {{ if (v) return {i}; return 0; }}
            int add{i}(int a,int b) {{ return a+b; }}
            void set{i}(int *a,int *b) {{ {aliases} *{chain} = *{src}; }}"
        )
        .unwrap();
        let args = if i % 2 == 0 {
            format!("{i},0")
        } else {
            format!("0,{i}")
        };
        writeln!(
            callers,
            "
            int n{i}(void); int m{i}(int); int add{i}(int,int); void set{i}(int*,int*);
            int always{i}(void) {{ return n{i}(); }}
            int sometimes{i}(int v) {{ return m{i}(v); }}
            int test{i}(void) {{ return add{i}({args}) + add{i}({i},{i}); }}
            void swap{i}(int *x,int *y) {{ set{i}(y,x); }}"
        )
        .unwrap();
    }
    let s = summarize(&[&defs, &callers], "matrix");
    for i in 1..=100 {
        let dst = i % 2;
        for (name, expected) in [("set", dst), ("swap", 1 - dst)] {
            assert_eq!(
                s.written_params[&format!("{name}{i}")],
                [expected].into_iter().collect()
            );
        }
        assert_eq!(
            s.nonzero_params[&format!("add{i}")],
            [dst].into_iter().collect()
        );
        assert!(s.returns_nonzero.contains(&format!("always{i}")));
        assert!(!s.returns_nonzero.contains(&format!("sometimes{i}")));
    }
}
