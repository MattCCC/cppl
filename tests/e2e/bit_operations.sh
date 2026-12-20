#!/usr/bin/env bash
# Shifts and bitwise operators, verified and run (SPEC.md ARITH-005, 29.4,
# Annex T.4, T.5).
#
# Every function in fixtures/bit_operations.cpp proves what each of its shifts
# owes, one step inside the boundary its twin in fixtures/negative/bits_*.cpp
# crosses. The program then runs and checks the values its contracts state; the
# erased program, compiled by Clang alone, runs the same. Verification adds no
# check: every operator reaches the runtime program exactly as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-operations.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/bit_operations.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-005, DEFINEDBEHAVIOR-004, DEFINEDBEHAVIOR-005, EXPR-018, COVERAGE-015
    expect '^Function contracts proven: +18$'
    # From C++20 a signed shift owes its count alone: the conditions
    # `scaled`, `halved` and `doubled` owe of their operand earlier are not.
    if [ "$standard" = c++17 ]; then
        expect '^Defined operations proven: +21$'
    else
        expect '^Defined operations proven: +16$'
    fi
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003, CONSTRUCT-033, CONSTRUCT-034
    # The operators are the program's own, unchanged, and nothing checks them.
    for written in 'return x << 3;' 'return x >> 4;' 'return x << k;' 'return x & 0xFFu;' 'return ~x;' \
        'return x | y;' 'return x ^ y;' 'y |= 4u;' 'y ^= 1u;' 'y &= 0xFFu;' 'y <<= 1;' 'y >>= 2;' \
        '++y;' 'y--;' 'const short held = y++;' 'return --y;'; do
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
echo 'shifts and bitwise operators verified, with the runtime program unchanged'
