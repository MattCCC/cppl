#!/usr/bin/env bash
# Verify all contracts and run the projection separately with Clang.
set -euo pipefail
mkdir -p "$3"
run=$(mktemp -d "$3/floating_comparisons.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$1" "-std=$standard" -ffp-contract=off "$2/floating_comparisons.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +12$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    "$run/program"
    "$4" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
