# CPG-Engine v0.2 (High-Speed C/C++ General-Purpose Static Analyzer + Joern v4 FlatGraph)

Rust + Native C++ Clang LibTooling static analysis engine designed to surpass Joern in C/C++ precision, embedded/async semantics, speed, and memory efficiency, while outputting **100% Joern v4 spec-compliant FlatGraph (`.fg`)** files.

## Architecture

- `tools/cpg-clang-extract`: Native C++17 Clang LibTooling direct binary `TUSHARD2` extractor (zero JSON overhead; extracts AST, CFG, CDG, Call, Def-Use, `InitBinding` for function pointer / Ops / STM tables, `CallSiteMeta` with `EvaluateAsInt` constants, `SwitchCaseMeta`, `GlobalAccessMeta`, and C++ `vtable` overrides).
- `crates/cpg-core`: 64B-aligned SoA + 9-layer CSR zero-copy `MmapGraph`, runtime-dispatched **AVX-512BW / AVX2** SIMD column scans, parallel `AtomicBitSet` BFS, parallel Reverse-CSR, and multi-layer forward/backward slicing.
- `crates/cpg-builder`: Lock-free per-TU `TuShardBuilder`, Direct-to-`MmapMut` single-pass parallel merger, `compile_commands.json` parser, and persistent BLAKE3 `.tushard` disk cache (`IncrementalRunner`).
- `crates/cpg-analysis`: Whole-program cross-TU linker & TOML-configurable rule engine:
  - Cross-TU Direct Calls & Interprocedural DataFlow
  - Function Pointer Tables, Ops Structs, Dynamic Assignments, Callback Registration & C++ `vtable` -> `EdgeLayer::IndirectCall` & `PointsTo`
  - 1D/2D STM (State Transition Matrix) extraction (`State`, `Event`, `StmTransition` nodes + `EdgeLayer::StateTransition` + Dead-State detection)
  - Message Send/Receive & Async Event Bus linking (`MsgChannel` hubs + `EdgeLayer::MsgFlow` across `send`/`recv`/`switch`/callbacks/STM)
  - Multi-layer Taint reachability, Shared Global Concurrency detector, and Impact Analysis
- `crates/cpg-io`: **Joern v4 FlatGraph (`.fg`)** parallel Zstd exporter & full round-trip verifier (`verify_flatgraph_v4`), parallel `pwrite` NDJSON / DuckDB-ready TSV / SARIF 2.1.0, and Mermaid / Graphviz DOT visualizers.
- `crates/cpg-cli`: End-to-end project analyzer CLI.
- `examples/embedded_ecu`: Multi-TU C verification project combining STM tables (with dead state), function pointer tables, Ops structs, RTOS `send_msg`/`recv_msg`/`post_event`, and shared globals.

## Analysis quality

[Commercial benchmark and acceptance criteria](scripts/benchmark/README.md) cover pinned regressions, labelled graph probes, optional held-out builds and cache consistency. Use `--accuracy fast|precise|exhaustive` to select the worklist limits. The CLI defaults to `precise`. Inspect `analysis-quality.json` for coverage and cutoffs.

```bash
bash scripts/benchmark/run.sh --suite commercial --out "$(mktemp -d)/quality"
```

## Build & Run

```bash
# 1. Build native C++ Clang LibTooling extractor (requires libclang-dev / llvm-dev)
bash tools/cpg-clang-extract/build.sh

# 2. Build Rust workspace with native SIMD (AVX2 / AVX-512BW)
RUSTFLAGS="-C target-cpu=native" cargo build --release --workspace

# 3. Run on any C/C++ project (uses compile_commands.json if present)
target/release/cpg-cli examples/embedded_ecu --out ./out --impact action_emergency_stop

# 4. Run synthetic 10M-node speed benchmark
target/release/cpg-bench --nodes 10000000 --tus 100
```
