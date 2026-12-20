#!/usr/bin/env bash
# A braced list returned, assigned or naming its members (C++ [dcl.init.list],
# [dcl.init.aggr]) is the value it initializes: every function of
# `fixtures/braced_values.cpp` is proven with nothing unresolved, in each
# language mode, and the program prints what the contracts state. The refused
# twins are driven by `negative/braced_values.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/braced.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/braced_$standard"
    report="$run/braced_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/braced_values.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: VERIFIED-022, REFINEOBL-002
    grep -Eq "^Function contracts proven: +19$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="3 4 4 5 5 0 3 7 10 15 7 8 23 25 13 8 9 2 29 15 17 0 0 17 3 4 7"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
