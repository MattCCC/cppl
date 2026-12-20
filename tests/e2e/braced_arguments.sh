#!/usr/bin/env bash
# A braced list passed for a parameter taken by value or by const reference
# (C++ [dcl.init.list], [over.ics.list]) is the object the parameter is
# initialized with: positional, partial, designated, nested and `T{...}`
# lists, an element whose call or increment writes what a later element
# reads, and a list in a loop condition. Every function of
# `fixtures/braced_arguments.cpp` is proven with nothing unresolved, in each
# language mode, and the program prints what the contracts state. The
# refused twins are driven by `negative/braced_arguments.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/braced-arguments.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/braced_arguments_$standard"
    report="$run/braced_arguments_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/braced_arguments.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: VERIFIED-022, REFINEOBL-002, EXPR-002
    grep -Eq "^Function contracts proven: +18$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="8 5 11 13 9 5 9 6 5 8 9 3"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
