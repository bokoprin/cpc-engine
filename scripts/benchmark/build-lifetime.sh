#!/usr/bin/env bash
set -euo pipefail
out="$(realpath -m "$1")"
cd "$(dirname "$0")"
llvm="${LLVM_CONFIG:-llvm-config-18}"
lib="$("$llvm" --libdir)"
clang_lib=("$lib"/libclang-cpp.so*)
clang++ -std=c++17 -I"$("$llvm" --includedir)" lifetime_oracle.cpp "${clang_lib[0]}" \
    -L"$lib" -Wl,-rpath,"$lib" $("$llvm" --libs) -o "$out"
