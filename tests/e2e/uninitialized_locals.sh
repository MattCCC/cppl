#!/usr/bin/env bash
# Locals declared without an initializer (SPEC.md DEFINEDBEHAVIOR-010,
# STORAGE-004), scalars, structs and arrays. Each read is proven to follow an
# assignment on every path that evaluates it -- through branches,
# short-circuiting, correlated conditions, loops and variable indices -- sees
# the value its path wrote, and the program runs as C++ runs it.
# The refused counterparts are driven by `negative/uninitialized_locals.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/uninitialized-locals.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/uninitialized_locals_$standard"
    report="$run/uninitialized_locals_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/uninitialized_locals.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: DEFINEDBEHAVIOR-010
    grep -Eq "^Function contracts proven: +11$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    output=$("$binary")
    if [ "$output" != "2 5 1 7 1 8 6 3 5 11 9" ]; then
        echo "expected the verified program to print '2 5 1 7 1 8 6 3 5 11 9', got '$output'" >&2
        exit 1
    fi

    # Structs and arrays: each member and element is tracked on its own, and a
    # variable index owes the element it selects.
    binary="$run/uninitialized_aggregates_$standard"
    report="$run/uninitialized_aggregates_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/uninitialized_aggregates.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: DEFINEDBEHAVIOR-010, STORAGE-004
    grep -Eq "^Function contracts proven: +13$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    output=$("$binary")
    if [ "$output" != "1 2 4 4 5 5 0 6 8 8 9 11 11" ]; then
        echo "expected the verified program to print '1 2 4 4 5 5 0 6 8 8 9 11 11', got '$output'" >&2
        exit 1
    fi
done
