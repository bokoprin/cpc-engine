#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$ROOT_DIR/target}"
export CARGO_INCREMENTAL="${CARGO_INCREMENTAL:-0}"
export RUSTFLAGS="${RUSTFLAGS:--C debuginfo=0}"

echo "[1/3] Running CPC-Engine V2 full workspace test suite..."
cargo test --workspace --no-fail-fast

echo "[2/3] Building release cpg-cli..."
cargo build --release -p cpg-cli

if [[ "${1:-}" == "--bench" ]]; then
    OSS_DIR="${2:-$ROOT_DIR/../oss}"
    CPG_BIN="$CARGO_TARGET_DIR/release/cpg-cli"
    export CPG_CLANG_EXTRACT="${CPG_CLANG_EXTRACT:-$ROOT_DIR/tools/cpg-clang-extract/cpg-clang-extract}"
    OUT_DIR="$(mktemp -d /tmp/cpc_v2_bench.XXXXXX)"
    trap 'rm -rf "$OUT_DIR"' EXIT

    echo "[3/3] Benchmarking OSS targets in $OSS_DIR..."
    for target in spdlog/src fmt/src leveldb curl/lib nginx/src redis/src yaml-cpp/src pugixml/src mbedtls/library libuv/src re2/re2; do
        if [[ -d "$OSS_DIR/$target" ]]; then
            rm -rf "$OUT_DIR"/*
            t0=$(date +%s%3N)
            "$CPG_BIN" "$OSS_DIR/$target" --out "$OUT_DIR" --profile bug-only --exclude-tests >/dev/null 2>&1 || true
            t1=$(date +%s%3N)
            ms=$((t1 - t0))
            cnt=$(python3 -c "import json,sys; d=json.load(open('$OUT_DIR/findings.sarif')); print(len(d['runs'][0]['results']))" 2>/dev/null || echo "ERR")
            printf "  %-18s : %4s findings (%d.%03ds)\n" "$target" "$cnt" $((ms/1000)) $((ms%1000))
        fi
    done
else
    echo "[3/3] Done. Pass '--bench [oss_dir]' to run the OSS benchmark suite."
fi
