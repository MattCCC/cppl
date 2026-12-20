#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-002, FLOAT-003
# Comparisons of floating values no literal bounds, decided by the orders in
# scope, paths whose floating conditions contradict each other, and unary `-`
# of any value. Every contract and every defined operation is proven with
# nothing unresolved in each language mode, and the program and its erasure
# print what was proven. The refused counterparts are driven by
# `negative/floating_orders.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-orders.XXXXXX")
expected='-1.50 2.50
0 0 1 1
1 2 0 0'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/floating_orders.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +8$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'floating comparisons decided by the orders in scope, and unary minus of any value, in every language mode'
