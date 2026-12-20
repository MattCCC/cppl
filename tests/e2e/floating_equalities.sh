#!/usr/bin/env bash
# SPEC: EQ-001, EQ-006, EQ-007, FLOAT-001, FLOAT-002
# Formal equality of floating values, in contracts, through a call and in a law.
# Every claim is proven with nothing unresolved in each language mode, and the
# program and its erasure print what was proven. The refused counterparts are
# driven by `negative/floating_equalities.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-equalities.XXXXXX")
expected='-0.0 1 1.5 2.5
1.25 1 1 132'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/floating_equalities.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +6$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'formal equality of floating values stated, proven and used, in every language mode'
