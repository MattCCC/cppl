#!/usr/bin/env bash
# `goto` (SPEC.md C.11, COVERAGE-040, EDGECASE-089): a jump to a later label in
# a statement list that encloses it, out of loops and switches. Every contract
# is proven with nothing unresolved, in each language mode, and the program
# runs as C++ runs it. The refused counterparts are driven by
# `negative/goto_statements.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/goto.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/goto_$standard"
    report="$run/goto_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/goto.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: COVERAGE-040, EDGECASE-089
    grep -Eq "^Function contracts proven: +6$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="4 10 0 0 1 4 5 5 62 2 1"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
