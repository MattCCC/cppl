#!/usr/bin/env bash
# A subscript whose index a call computes that writes what it is handed
# (C++17 [expr.sub], SPEC.md EXPR-002, CONSTRUCT-055): the call is a step of
# its own after the object, and the element read, written or updated is the
# one at the value it returned, owing its bound there; what it wrote of a
# struct it is handed holds what its contract states. Every function of
# `fixtures/indexed_calls.cpp` is proven with nothing unresolved, in each
# language mode from C++17, and the program prints what the contracts state.
# The refused twins are driven by `negative/indexed_calls.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/indexed-calls.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/indexed_calls_$standard"
    report="$run/indexed_calls_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/indexed_calls.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: EXPR-002, CONSTRUCT-055, CONSTRUCT-056
    grep -Eq "^Function contracts proven: +10$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="4 5 2 1 2 1 3 1"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
