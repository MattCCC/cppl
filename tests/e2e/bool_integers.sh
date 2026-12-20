#!/usr/bin/env bash
# SPEC: EXPR-007, EXPR-018, ARITH-013
# A `bool` used as an integer, which C++ promotes or converts to 0 or 1: a
# comparison written in place, a local holding one, a negated one, two added
# or subtracted, a local a branch sets, a parameter, verified calls' results,
# a loop adding a comparison each iteration, and compound assignments on one,
# computed at the promoted type and converted back. Every contract is proven with
# nothing unresolved and nothing trusted in each language mode, and the
# program and its erasure print what was proven. The refused counterparts are
# driven by `negative/bool_integers.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bool-integers.XXXXXX")
expected='7 8 7 8 0 1 0
1 2 2 1 1 -1 1 2
7 8 7 8 5 1 4
1 0 1 0 1 1
1 0 0 1 0'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/bool_integers.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +23$' "$run/report"
    grep -Eq '^Loop invariants proven: +4$' "$run/report"
    grep -Eq '^Loop measures proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    # The conversions are the program's own.
    grep -Fq 'return (x != 0u) + 7u;' "$run/runtime.cpp"
    grep -Fq 'return !big + 1u;' "$run/runtime.cpp"
    grep -Fq 'return nonzero(x) * 5u;' "$run/runtime.cpp"
    grep -Fq 'f |= x;' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'bools used as integers proven to be 1 where they hold and 0 where they fail in every language mode'
