#!/usr/bin/env bash
# Checked arithmetic builtins, verified and run (SPEC.md 29.8, ARITH-015,
# ARITH-016, ARITH-017).
#
# Every function in fixtures/overflow_builtins.cpp proves a contract over what
# `__builtin_add_overflow`, `__builtin_sub_overflow` or `__builtin_mul_overflow`
# stores and returns, one step inside the claim its twin in
# fixtures/negative/overflow_builtins_claims.cpp makes. The program then runs
# and checks the values its functions compute; the erased program, compiled by
# Clang alone, runs the same. Verification adds no check: every builtin call
# reaches the runtime program exactly as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/overflow-builtins.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/overflow_builtins.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-015, ARITH-016, ARITH-017
    expect '^Function contracts proven: +23$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    # The builtins are the program's own, unchanged, and nothing checks them.
    for written in 'return __builtin_add_overflow(a, b, &sum);' 'return !__builtin_add_overflow(left, right, &sum);' \
        'if (b == 0 || __builtin_mul_overflow(a, b, &product)) {' '__builtin_sub_overflow(a, b, &difference);' \
        'if (__builtin_add_overflow(running, step, &running)) {'; do
        if ! grep -Fq -e "$written" "$run/runtime.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'checked arithmetic builtins verified, with the runtime program unchanged'
