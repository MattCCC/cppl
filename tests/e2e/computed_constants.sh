#!/usr/bin/env bash
# SPEC: ARITH-006, ARITH-007, ARITH-008, FLOAT-003, CONSTRUCT-108
# Constants of static storage initialized by arithmetic with no `constexpr`,
# read in a body and in a clause. Every contract, and every condition an
# initializer owes, is proven with nothing unresolved in each language mode, and
# the program and its erasure print what was proven. The refused counterparts
# are driven by `negative/refused_twins.sh` and `negative/global_constants.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/computed-constants.XXXXXX")
expected='3 268435455 -2147483648 1024
38 8 b 1.75
8 6 1 3'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/computed_constants.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +11$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'constants initialized by arithmetic read as the values their initializers compute, in every language mode'
