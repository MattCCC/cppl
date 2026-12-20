#!/usr/bin/env bash
# A `while` or `for` condition that declares a variable (C++ [stmt.while],
# [stmt.for]): every function of `fixtures/loop_variables.cpp` is proven, with
# its measure, and nothing unresolved, in each language mode, and the program
# prints what the contracts state. The refused twins are driven by
# `negative/loop_variables.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/loop-variables.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/loops_$standard"
    report="$run/loops_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/loop_variables.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: LOOP-001, LOOP-006
    grep -Eq "^Function contracts proven: +4$" "$report"
    grep -Eq "^Loop measures proven: +4$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="0 8 9 0 0"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
