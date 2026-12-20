#!/usr/bin/env bash
# SPEC: ARITH-006, EDGECASE-043
# Subscripts and default member initializers decided to be constants, proven with
# nothing unresolved in each language mode; the program prints what was proven.
# The refused counterpart is driven by `negative/refused_twins.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/constant-indices.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/constant_indices.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
    grep -Eq '^Function contracts proven: +3$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    test "$("$run/program")" = '7 6 6'
done
echo 'subscripts decided to be constants select one element, in every language mode'
