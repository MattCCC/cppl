#!/usr/bin/env bash
# Bounds of bitwise operators of two unknowns and of shifts by an unknown count,
# verified and run (SPEC.md ARITH-005, 29.4, Annex T.4, T.5).
#
# Every function in fixtures/bit_bounds.cpp proves a bound of `x & y`, `x | y`,
# `x ^ y` or a shift by an unknown count from lemmas the kernel checks, one
# step inside the claim its twin in fixtures/negative/bit_bounds_claims.cpp
# makes. The program then runs and checks the values its functions compute; the
# erased program, compiled by Clang alone, runs the same. Verification adds no
# check: every operator reaches the runtime program exactly as written.
set -euo pipefail
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
root=$(mktemp -d "$WORK/bit-bounds.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

check_standard() {
    local standard="$1" run="$root/$1" written
    mkdir -p "$run"
    "$CPPL" "-std=$standard" "$FIXTURES/bit_bounds.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-005, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037, EXPR-018, COVERAGE-015
    expect '^Function contracts proven: +20$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003, CONSTRUCT-033, CONSTRUCT-034
    # The operators are the program's own, unchanged, and nothing checks them.
    for written in 'return x & y;' 'return x | y;' 'return x ^ y;' 'z &= y;' 'return x >> k;' 'return x << k;' \
        'y >>= k;' 'return (x << i) << j;' 'return value << count;' 'a &= b;' 'a |= b;' 'a ^= b;'; do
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
}

cases_begin "$root/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run check_standard "$standard"
done
cases_end
echo 'bounds of bitwise operators and of shifts by an unknown count verified, with the runtime program unchanged'
