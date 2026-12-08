#!/usr/bin/env bash
set -euo pipefail
LLVM_INC=$(llvm-config-14 --includedir 2>/dev/null || llvm-config --includedir)
LLVM_LIB=$(llvm-config-14 --libdir 2>/dev/null || llvm-config --libdir)
CLANG_SO=$(ls "$LLVM_LIB"/libclang-cpp.so* | head -n 1)
LLVM_SO=$(ls "$LLVM_LIB"/libLLVM-*.so* | head -n 1)

g++ -O3 -std=c++17 -fno-exceptions -I"$LLVM_INC" \
  "$(dirname "$0")/main.cpp" \
  "$CLANG_SO" "$LLVM_SO" -Wl,-rpath,"$LLVM_LIB" \
  -o "$(dirname "$0")/cpg-clang-extract"
echo "Built $(dirname "$0")/cpg-clang-extract"
