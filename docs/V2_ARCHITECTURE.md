# CPC-Engine V2 Architecture

CPC-Engine V2 is a high-speed, compiler-grade static analyzer for ISO C and C++ built in Rust on top of `clang::CFG::buildCFG` and a unified 3-address SSA IR.

## Pipeline Overview

1. **Clang Native Extraction (`tools/cpg-clang-extract`)**
   - Lowers each Translation Unit (TU) into a compact `TuShard` containing AST/CFG/SSA IR (`SsaOp`), symbol tables, and type/unsigned/noreturn metadata.
   - Automatically discovers `compile_commands.json` (or accepts `--compile-commands <path>`) for exact macro/include/compiler-flag parity.
2. **Whole-Program Linking & Points-To (`cpg-analysis`)**
   - Resolves cross-TU calls with TU-scoped internal linkage (`fn@tu<k>` for `static` functions) and multi-binary `main()` isolation.
   - Computes Andersen inclusion-based points-to sets, Mod/Ref summaries, interprocedural heap ownership (`frees_arg`), and whole-program co-inductive GFP invariants.
3. **V2 Reduced-Product Abstract Interpretation (`crates/cpg-analysis/src/v2_ai.rs`)**
   - **Numerical Interval + NonZero Disjunctive Product**: `[lo, hi]` with `nonzero` exclusion and unsigned/signed transfer functions.
   - **Lightweight Relational Domains**: Difference-bound constraints (`a - b <= c`), Octagon sum lower bounds (`a + b >= c`) with Relational Join Synthesis, and Cousot & Cousot Delayed Widening + 1-pass Narrowing.
   - **Field-Sensitive Symbolic Heap & Trace Partitioning**: Tracks `PtrNullness`, `HeapState` (`Live`/`Freed`/`MaybeFreed`), pointer aliasing, buffer allocation capacity (`ptr_alloc_size`), dominating dereference expressions (`nonnull_exprs`), and Correlated Guard-Pointer Join Synthesis (`flag_implies`).
   - **1-CFA Context-Sensitive Verification**: Re-evaluates `MayBug` callees under concrete caller abstract arguments.
4. **Delayed Z3 SMT Refutation (`crates/cpg-analysis/src/smt_refuter.rs`)**
   - Lazily invoked **only** when V2 AI emits `MayBug` on a division/modulo site (`MustSafe` and `MustBug` incur zero SMT overhead).
   - Emits a `QF_NIA` SMT-LIB2 query combining the exact SSA backward slice with sound abstract invariants (`var_bounds`, `diffs`, `sum_lb`), solved via `z3` with a 50ms timeout and memoized query cache.
   - Soundness: upgrades `MayBug -> MustSafe` **only** on strict `unsat`.
5. **Interprocedural Taint & Happens-Before MHP Concurrency**
   - SVFG/IFDS taint analysis paired with V2 SSA IR bounds checking and buffer-allocation-size matching.
   - Happens-Before May-Happen-in-Parallel (MHP) data-race detection with lockset intersection and multi-binary entrypoint isolation.

## CLI Usage

```bash
cpg-cli <target_dir> \
  --out <output_dir> \
  --profile bug-only \
  --exclude-tests \
  [--compile-commands <path/to/compile_commands.json>] \
  [--smt | --no-smt]
```

- `--compile-commands <path>`: Use an explicit compilation database (also auto-discovered in `<target_dir>`, `<target_dir>/build`, or parent directory).
- `--smt` / `--no-smt`: Enable or disable delayed Z3 `QF_NIA` SMT refutation (auto-enabled when `z3` is in `PATH`).
- Output: SARIF 2.1.0 (`<output_dir>/findings.sarif`) ready for GitHub Code Scanning.
