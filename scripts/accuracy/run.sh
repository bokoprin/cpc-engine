#!/usr/bin/env bash
# Linux / WSL. Keep measurement output outside the checkout and refuse reuse.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"
export PYTHONDONTWRITEBYTECODE=1
export LLVM_CONFIG="${LLVM_CONFIG:-llvm-config-18}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$root/target}"
bin="$CARGO_TARGET_DIR/accuracy"
mkdir -p "$bin"
python3 -m unittest discover -s scripts/accuracy -p 'test_*.py'
cargo build --locked --release -p cpg-cli
bash tools/cpg-clang-extract/build.sh "$bin/cpg-clang-extract"
bash scripts/accuracy/build-oracle.sh "$bin/oracle"
python3 scripts/accuracy/check_lambdas.py "$CARGO_TARGET_DIR/release/cpg-cli" "$bin/cpg-clang-extract" "$bin/oracle"
exec python3 scripts/accuracy/run.py \
    --cli "$CARGO_TARGET_DIR/release/cpg-cli" \
    --extractor "$bin/cpg-clang-extract" --oracle "$bin/oracle" "$@"
