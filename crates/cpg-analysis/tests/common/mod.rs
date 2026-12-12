use std::path::PathBuf;

/// Use the same extractor selected by the benchmark or CI, including out-of-tree builds.
pub fn clang_bin() -> PathBuf {
    let file = std::env::var_os("CPG_CLANG_EXTRACT")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../tools/cpg-clang-extract/cpg-clang-extract")
        });
    file.canonicalize().unwrap_or_else(|e| {
        panic!(
            "Clang extractor {} unavailable ({e}). Build tools/cpg-clang-extract/build.sh or set CPG_CLANG_EXTRACT",
            file.display()
        )
    })
}
