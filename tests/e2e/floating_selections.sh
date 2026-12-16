#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-003, EXPR-015, COVERAGE-012
# Floating values selected by a condition: each path's own return, `?:` in a
# declaration, an update, a call, a return, a loop, a condition and a contract.
# Every contract and every defined operation is proven with nothing unresolved
# in each language mode, and the program and its erasure print what was proven.
# The refused counterparts are driven by `negative/floating_selections.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-selections.XXXXXX")
expected='1.00 2.00 1.00 2.00
1.00 0.50 1.00 0.75 1.00 0.00
0.75 1.00 1.50 1 6
0.75 1.00 0 1 2.00'
for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/floating_selections.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +10$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    grep -Fq 'return b ? 1.0 : 2.0;' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'floating values a condition selects proven on the path that evaluates each, in every language mode'
