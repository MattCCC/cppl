#!/usr/bin/env bash
# Shifts and bitwise operators at their edges, verified and run (SPEC.md
# ARITH-005, ARITH-009, ARITH-010, 29.4, Annex T.4, T.5).
#
# Every function in fixtures/bit_operations_adversarial.cpp proves what each of
# its shifts owes at an edge: a 64-bit count of 62 or 63, a narrow, short or
# unsigned count, a count bounded by `&&`, `||` or `?:` before the shift is
# evaluated, a shift in a clause, a refinement or an invariant, `~` at the
# extremes, promoted operands and negative masks. Each is one step inside the
# boundary its twin in fixtures/negative/bits_adv_*.cpp crosses. The program
# then runs and checks the values; the erased program, compiled by Clang alone,
# runs the same.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-operations-adversarial.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/bit_operations_adversarial.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-005, ARITH-009, ARITH-010, DEFINEDBEHAVIOR-004, DEFINEDBEHAVIOR-005
    expect '^Function contracts proven: +26$'
    # From C++20 a signed shift owes only its count, so nine operand and
    # result bounds C++17 owes are not owed (ARITH-014).
    if [ "$standard" = c++17 ]; then
        expect '^Defined operations proven: +29$'
    else
        expect '^Defined operations proven: +20$'
    fi
    expect '^Loop invariants proven: +6$'
    expect '^Loop measures proven: +2$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003, CONSTRUCT-021, CONSTRUCT-033, CONSTRUCT-034, CONSTRUCT-035
    # The operators are the program's own, unchanged, and nothing checks them.
    for written in 'return x << 63;' 'return x >> 63;' 'return k >= 0 && k < 32 ? x >> k : 0u;' \
        'if (k >= 0 && k < 32 && (x << k) > 0u) {' 'if (k < 0 || k >= 32 || (x >> k) == 0u) {' \
        'return (x >> 3) << 3;' 'return c << 24;' 'return s >> 1;' 'return -1 & 0xFF;' 'return ~x;' \
        'y <<= 1;' 'y >>= 1;'; do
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
echo 'shifts and bitwise operators verified at their edges, with the runtime program unchanged'
