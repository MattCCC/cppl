#!/usr/bin/env bash
# SPEC: CONSTRUCT-044, COVERAGE-017
# A three-way comparison (C++ [expr.spaceship]): the result of a built-in `<=>`
# on integers, `bool` values and enumerations, tested against literal 0 by a
# comparison operator, with the 0 on either side, or by `std::is_lt` and its
# kin, is the comparison of its operands as Clang converted them. Every
# contract is proven with nothing unresolved in each language mode that has
# `<=>`, and the program runs as C++ runs it.
# The refused counterparts are driven by `negative/three_way.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/three-way.XXXXXX")

for standard in c++20 c++23 c++26; do
    binary="$run/three_way_$standard"
    report="$run/three_way_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/three_way.cpp" -o "$binary" --cppl-trust-report > "$report"

    grep -Eq "^Function contracts proven: +17$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="0 1 2 1 1 0 1 1 1 1 1 0 110001 010110 9"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
