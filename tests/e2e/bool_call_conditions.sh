#!/usr/bin/env bash
# SPEC: EXPR-007, 12.7, 12.8, LOOP-001
# A verified call of `bool` result tested by a condition: `if`, `else if`, `!`,
# `&&`, `||`, the conditional operator, a condition variable, a local holding
# the result, and the conditions of `while`, `do` and `for` loops. Each branch
# supposes exactly the callee's postcondition of the result it tests, on the
# routes where C++ evaluates the call, and owes the callee's precondition
# there. Every contract is proven with nothing unresolved and nothing trusted
# in each language mode, and the program and its erasure print what was
# proven. The refused counterparts are driven by
# `negative/bool_call_conditions.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bool-call-conditions.XXXXXX")
expected='0 1 1 0 1 2 1 0 1 0 1 0 4 9 1 10 10 6
10'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/bool_call_conditions.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +20$' "$run/report"
    grep -Eq '^Call preconditions proven: +1$' "$run/report"
    grep -Eq '^Loop invariants proven: +10$' "$run/report"
    grep -Eq '^Loop measures proven: +4$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    # The conditions are the program's own.
    grep -Fq 'if (bool b = positive(x))' "$run/runtime.cpp"
    grep -Fq 'while (!at_least(i, 10u));' "$run/runtime.cpp"
    grep -Fq 'for (unsigned i = 0u; below(i, n); i = i + 1u)' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'branches on verified calls of bool result proven from the callees postconditions in every language mode'
