# CPC accuracy regression suite

These are development regressions. A pass never certifies general commercial accuracy.
Use Linux or WSL with Python 3.12+, Clang/LLVM 18, libclang-18-dev, libclang-cpp18,
LLVM development files, g++, Rust, Cargo, Z3 and curl. Run from the checkout root.
Keep each run in a new directory. Use a Linux filesystem for source and builds.

~~~bash
work=$(mktemp -d)
bash scripts/accuracy/run.sh --suite smoke --out "$work/smoke"
bash scripts/accuracy/run.sh --suite all --out "$work/all"
~~~

The wrapper runs the scoring tests, builds the CLI, extractor and separate Clang oracle,
then invokes run.py. Exit 0 requires all selected checks. Exit 1 and a completed
summary.json with status FAIL report a failed gate. Missing or RUNNING summaries
mean execution did not finish. Inspect each INCOMPLETE row before reading the score.
Use a fresh output path even when reusing built binaries.

~~~bash
bin="$PWD/target/accuracy"
python3 scripts/accuracy/run.py --cli target/release/cpg-cli \
  --extractor "$bin/cpg-clang-extract" --oracle "$bin/oracle" \
  --suite probes --out "$work/probes"
python3 scripts/accuracy/pack.py "$work/all" "$work/evidence.zip"
~~~

- smoke: offline missing-header rejection and cache checks, including old magic,
  macro and include changes. No OSS downloads.
- probes: smoke plus same-name internal functions under both compilation orders
  with cold and warm caches, and callback replacement and reset.
- fixed: three pinned projects, 14 expected dispatch sites, 12 positive/negative
  division pairs, name invariance and Fuzzy floors. The historical score uses the
  default profile. Passing also requires the bug-only checks.
- diag: 90 synthetic pairs from 17 patterns, each replayed after an actual rename.
  Compare exact rule, file, line and confidence. Score use-after-free and double
  free separately. These repeated variants are not a fresh holdout.
- oss: ten C and ten C++ projects previously used for development. Each has a pinned
  commit and archive digest in targets.json. xxHash includes its six CLI files and
  library source. miniz uses a static visibility header. Small C++ drivers cover
  only the instantiated code. Snappy compares candidate sets with previously
  observed implementation lines for the pinned version.
- all: all checks, including zlib's level-zero exclusion at deflate.c:1185.

Use --cache DIR to share source archives (default ~/.cache/cpc-corpus), and --offline
to require cached archives. Archives are SHA-256 verified before extraction.
A digest change requires investigation, never silently refresh the pin.
The strict extractor environment CPG_STRICT_CLANG=1 rejects partial ASTs and
synthetic missing headers, and isolates its cache. The CLI may still report a
Fuzzy fallback. The harness checks both counts and denominators before scoring.

The oracle visits named direct calls from translation-unit source files to project
definitions. It excludes virtual calls, function pointers and external definitions.
Keys use project-relative filenames and byte offsets. Internal symbols include the
translation unit. Conflicting definitions, failed oracle runs, missing TUs and empty
reference call sets cannot pass. Compare sets of (site, target), not edge counts.
The graph CSV data files do not have header rows. Unscorable means null. The
zero-filled comparison is only for continuity with the original report.
Macro averages weight each project equally. Refer to summary.json, per-project
graph/differences.json, graph/cli.log and diagnostics/observations.json.
The ZIP contains selected measurement outputs, not the implementation patch.

Header definitions include lambda call operators with explicit bodies, including
default member initializers. Lambda identities include their canonical source
position to distinguish multiple same-signature expressions inside templates.
The wrappers check independent line labels with check_lambdas.py. Each scored
graph has header-differences.json alongside the direct-call differences.
Re-score earlier graphs with the same oracle before attributing a gain to the
engine. A new extractor invalidates cached translation units (metadata v7).
