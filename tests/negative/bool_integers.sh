#!/usr/bin/env bash
# SPEC: EXPR-007, EXPR-018, ARITH-013
# What a `bool` used as an integer cannot let through: it is 1 where it holds
# and 0 where it fails, and nothing else, so a claim with the values swapped,
# one value on every route, or a count that misses a comparison is refused,
# whether the bool is a comparison written in place, a local holding one, a
# negated one or a verified call's result. The accepted counterpart is
# `fixtures/bool_integers.cpp`, driven by `e2e/bool_integers.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bool-integers.XXXXXX")

refuse() {
    local name="$1" standard="$2"
    shift 2
    local status=0
    "$CPPL" "-std=$standard" -Wno-increment-bool --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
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
    refuse bool_integer_claims "$standard" \
        "bool_integer_claims.cpp:18:12: error [proof-failure]: verified function 'swapped' does not satisfy its contract" \
        "bool_integer_claims.cpp:24:12: error [proof-failure]: verified function 'always' does not satisfy its contract" \
        "bool_integer_claims.cpp:32:12: error [proof-failure]: verified function 'converted' does not satisfy its contract" \
        "bool_integer_claims.cpp:40:12: error [kernel-rejection]: return path 'missed path 1' does not satisfy its contract" \
        "bool_integer_claims.cpp:47:12: error [proof-failure]: verified function 'negated' does not satisfy its contract" \
        "bool_integer_claims.cpp:53:12: error [proof-failure]: verified function 'called' does not satisfy its contract" \
        "bool_integer_claims.cpp:64:12: error [proof-failure]: verified function 'kept' does not satisfy its contract" \
        "bool_integer_claims.cpp:72:12: error [kernel-rejection]: return path 'carried path 1' does not satisfy its contract" \
        "bool_integer_claims.cpp:80:12: error [proof-failure]: verified function 'unchanged' does not satisfy its contract"
    # `++` on a `bool` is no C++ since C++17, and `--` never was: an option
    # that silences the error does not give either a meaning.
    refuse bool_increment "$standard" \
        "requires an integral promotion whose computation type is not modeled"
done
echo 'bools used as integers refused where a claim gives them another value'
