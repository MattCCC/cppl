#!/usr/bin/env bash
# Side effects inside an expression (SPEC.md EXPR-002, EXPR-020,
# COVERAGE-019): assignments, compound assignments, `++` and `--` whose value
# is read, and the comma operator, each lowered as a write of its own in an
# order C++ sequences. Every contract is proven with nothing unresolved, in
# each language mode, and the program runs as C++ runs it.
# The refused counterparts are driven by `negative/nested_effects.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nested-effects.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/nested_effects_$standard"
    report="$run/nested_effects_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/nested_effects.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: EXPR-002, EXPR-020, COVERAGE-019
    grep -Eq "^Function contracts proven: +30$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="1 2 3 7 10 9 44 4 7 2 3 1 9 4 4 5 6 7 5 14 9 13 9 1 2 5 11 1 5 1 8"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
