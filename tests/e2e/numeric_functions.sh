#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-003, STDOBL-043, ARITH-010
# The numeric functions of the standard library in verified bodies and their
# contracts: every contract and everything each call owes is proven with nothing
# unresolved in each language mode, each claim names the library models it rests
# on, and the program and its erasure print what was proven. The refused
# counterparts are driven by `negative/numeric_functions.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/numeric-functions.XXXXXX")
expected='0.00 1.50 1.50 2.50
1 0 7
2.00 0.00 0.25
1 1 1'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/numeric_functions.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +10$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    for model in isnan isfinite abs max clamp; do
        grep -q "rests on the std::$model model" "$run/report"
    done
    test "$("$run/program")" = "$expected"
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'numeric library functions and constants proven from their models in every language mode'
