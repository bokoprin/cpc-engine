#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_BIN="${1:-$SCRIPT_DIR/cpg-clang-extract}"

if [ -z "${LLVM_CONFIG:-}" ]; then
  for cand in llvm-config-19 llvm-config-18 llvm-config-17 llvm-config-16 llvm-config-15 llvm-config-14 llvm-config; do
    if command -v "$cand" >/dev/null 2>&1; then
      LLVM_CONFIG="$cand"
      break
    fi
  done
fi

if [ -z "${LLVM_CONFIG:-}" ]; then
  echo "Error: llvm-config not found (set LLVM_CONFIG or install libllvm/llvm-dev)" >&2
  exit 1
fi

LLVM_INC=$("$LLVM_CONFIG" --includedir)
LLVM_LIB=$("$LLVM_CONFIG" --libdir)
CLANG_SO=$(ls "$LLVM_LIB"/libclang-cpp.so* 2>/dev/null | head -n 1 || true)
LLVM_SO=$(ls "$LLVM_LIB"/libLLVM*.so* 2>/dev/null | head -n 1 || true)

if [ -z "$CLANG_SO" ] || [ -z "$LLVM_SO" ]; then
  echo "Error: libclang-cpp.so or libLLVM.so not found in $LLVM_LIB" >&2
  exit 1
fi

g++ -O3 -std=c++17 -fno-exceptions -I"$LLVM_INC" \
  "$SCRIPT_DIR/main.cpp" \
  "$CLANG_SO" "$LLVM_SO" -Wl,-rpath,"$LLVM_LIB" \
  -o "$OUT_BIN"
echo "Built $OUT_BIN (using $LLVM_CONFIG)"
