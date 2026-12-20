#!/usr/bin/env bash
# SPEC: ARITH-005, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037, DEFINEDBEHAVIOR-004
# What bounds of bitwise operators and of shifts by an unknown count cannot let
# through: `x & y` may equal `x`, `x + y` wraps where `x | y` does not, `x ^ y`
# may equal `x | y`, a negative operand's sign bit may be cleared, a count of 0
# shifts nothing and a left shift reduces past the greatest value. Each claim is
# refused with the counterexample that falsifies it, in every mode. The accepted
# counterpart is `fixtures/bit_bounds.cpp`, driven by `e2e/bit_bounds.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-bounds.XXXXXX")

refuse() {
    local name="$1" standard="$2"
    shift 2
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

for standard in c++17 c++20 c++23 c++26; do
    refuse bit_bounds_claims "$standard" \
        "bit_bounds_claims.cpp:11:12: error [proof-failure]: verified function 'strictly_common' does not satisfy its contract" \
        "bit_bounds_claims.cpp:11:12: note: counterexample: the goal is false when x = 0, y = 0" \
        "bit_bounds_claims.cpp:18:12: error [proof-failure]: verified function 'unbounded_join' does not satisfy its contract" \
        "bit_bounds_claims.cpp:18:12: note: counterexample: the goal is false when x = 1, y = 4294967295" \
        "bit_bounds_claims.cpp:25:12: error [proof-failure]: verified function 'strictly_differing' does not satisfy its contract" \
        "bit_bounds_claims.cpp:25:12: note: counterexample: the goal is false when x = 0, y = 0" \
        "bit_bounds_claims.cpp:32:12: error [proof-failure]: verified function 'negative_common' does not satisfy its contract" \
        "bit_bounds_claims.cpp:32:12: note: counterexample: the goal is false when x = -1, y = 0" \
        "bit_bounds_claims.cpp:40:12: error [kernel-rejection]: return path 'unhalved path 1' does not satisfy its contract" \
        "bit_bounds_claims.cpp:40:12: note: counterexample: the goal is false when x = 1, k = 0" \
        "bit_bounds_claims.cpp:48:12: error [kernel-rejection]: return path 'wrapped path 1' does not satisfy its contract" \
        "bit_bounds_claims.cpp:48:12: note: counterexample: the goal is false when x = 2, k = 31" \
        "bit_bounds_claims.cpp:56:12: error [kernel-rejection]: an operation in verified function 'successive_past' is not shown to have defined behavior: invalid shift count" \
        "bit_bounds_claims.cpp:56:12: note: counterexample: the goal is false when x = 0, k = 63" \
        "bit_bounds_claims.cpp:63:12: error [kernel-rejection]: return path 'wrong_total path 1' does not satisfy its contract" \
        "bit_bounds_claims.cpp:63:12: note: counterexample: the goal is false when x = 1, i = 0, j = 0" \
        "bit_bounds_claims.cpp:70:12: error [proof-failure]: verified function 'wrong_mask' does not satisfy its contract" \
        "bit_bounds_claims.cpp:70:12: note: counterexample: the goal is false when a = 1, b = 1"
done
echo 'bounds of bitwise operators and of shifts refused where a claim goes one step past them'
