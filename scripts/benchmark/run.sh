#!/usr/bin/env bash
set -euo pipefail
base="$(cd "$(dirname "$0")/../.." && pwd)"
export PYTHONDONTWRITEBYTECODE=1
export LLVM_CONFIG="${LLVM_CONFIG:-llvm-config-18}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$base/target}"
dir="$CARGO_TARGET_DIR/commercial"
if [[ "${1:-}" == --help || "${1:-}" == --freeze ]]; then
    exec python3 "$base/scripts/benchmark/main.py" "$@"
fi
mkdir -p "$dir"
(
    cd "$base"
    python3 -m unittest discover -s scripts/accuracy -p 'test_*.py'
    python3 -m unittest discover -s scripts/benchmark -p 'test_*.py'
    cargo build --locked --release -p cpg-cli
    bash tools/cpg-clang-extract/build.sh "$dir/extract"
    bash scripts/accuracy/build-oracle.sh "$dir/oracle"
    bash scripts/benchmark/build-oracle.sh "$dir/reference"
    python3 scripts/accuracy/check_lambdas.py "$CARGO_TARGET_DIR/release/cpg-cli" "$dir/extract" "$dir/oracle"
)
exec python3 "$base/scripts/benchmark/main.py" \
  --cli "$CARGO_TARGET_DIR/release/cpg-cli" --extractor "$dir/extract" \
  --oracle "$dir/oracle" --reference "$dir/reference" "$@"
