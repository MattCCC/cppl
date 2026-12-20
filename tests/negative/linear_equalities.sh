#!/usr/bin/env bash
# SPEC: EQ-010, CASE-015, EXPR-012, EXPR-013
# What substituting equalities cannot let through: three equalities fix `a` as
# 4 times `d`, not one more, over unsigned or signed unknowns, and a path on
# which only two of them hold leaves `4u * d - a` free to wrap. Each claim is
# refused with the counterexample that falsifies it, in every mode. The
# accepted counterpart is `fixtures/linear_equalities.cpp`, driven by
# `e2e/linear_equalities.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/linear-equalities.XXXXXX")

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
    refuse linear_equalities_claims "$standard" \
        "linear_equalities_claims.cpp:12:12: error [proof-failure]: verified function 'scaled_past' does not satisfy its contract" \
        "linear_equalities_claims.cpp:12:12: note: counterexample: the goal is false when a = 0, b = 0, c = 0, d = 0" \
        "linear_equalities_claims.cpp:20:12: error [proof-failure]: verified function 'signed_scaled_past' does not satisfy its contract" \
        "linear_equalities_claims.cpp:20:12: note: counterexample: the goal is false when a = 0, b = 0, c = 0, d = 0" \
        "linear_equalities_claims.cpp:28:16: error [proof-failure]: return path 'checked_two path 1' does not satisfy its contract" \
        "linear_equalities_claims.cpp:28:16: note: counterexample: the goal is false when a = 1, b = 2, c = 3, d = 0" \
        "linear_equalities_claims.cpp:38:12: error [proof-failure]: verified function 'even_multiplier' does not satisfy its contract" \
        "linear_equalities_claims.cpp:38:12: note: counterexample: the goal is false when x =" \
        "linear_equalities_claims.cpp:45:12: error [proof-failure]: verified function 'wrong_offset' does not satisfy its contract" \
        "linear_equalities_claims.cpp:51:12: error [proof-failure]: verified function 'no_carry_guard' does not satisfy its contract" \
        "linear_equalities_claims.cpp:51:12: note: counterexample: the goal is false when x = 1, y = 4294967295" \
        "linear_equalities_claims.cpp:57:12: error [proof-failure]: verified function 'no_borrow_guard' does not satisfy its contract" \
        "linear_equalities_claims.cpp:57:12: note: counterexample: the goal is false when x = 0, y = 1" \
        "linear_equalities_claims.cpp:65:12: error [proof-failure]: verified function 'upper_edge_included' does not satisfy its contract" \
        "linear_equalities_claims.cpp:65:12: note: counterexample: the goal is false when x = 2147483648, y = 0, end = 1" \
        "linear_equalities_claims.cpp:71:12: error [proof-failure]: verified function 'promoted_as_byte' does not satisfy its contract" \
        "linear_equalities_claims.cpp:71:12: note: counterexample: the goal is false when x = -1, y = 0"
done
echo 'claims one step past what several equalities establish refused, each with its counterexample'
