#!/usr/bin/env bash
# What cases over ranges, and over premises `&&` and `||` connect, cannot let
# through (SPEC.md VERIFIED-008, CASE-015).
#
# `ranged_cases_claims` holds the twins of `fixtures/ranged_cases.cpp` (driven by
# `e2e/ranged_cases.sh`): ranges with a gap nothing is stated of, a bound below
# the last range's value, a premise of which only one outcome is stated, and a
# bound below the greater of two products the cases state.
# Each is refused where its claim fails, in each standard, and nothing else is.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/ranged_cases.XXXXXX")" && pwd)
name=ranged_cases_claims

for standard in c++17 c++20 c++23 c++26; do
    status=0
    (cd "$FIXTURES" && "$CPPL" "-std=$standard" --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?
    if [ "$status" -ne 1 ]; then
        echo "$name ended with status $status in $standard, not a refusal" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name in $standard" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    for refused in \
        "$name.cpp:21:12: error \[[a-z-]*\]: verified function 'named_band_with_gap' does not satisfy its contract" \
        "$name.cpp:41:12: error \[[a-z-]*\]: verified function 'three_bands' does not satisfy its contract" \
        "$name.cpp:57:12: error \[[a-z-]*\]: verified function 'bounded_share_inside' does not satisfy its contract" \
        "$name.cpp:76:12: error \[[a-z-]*\]: return path 'scaled_share_below path 1' does not satisfy its contract"; do
        if ! grep -q -- "$refused" "$run/$name.log"; then
            echo "$name did not fail in $standard for the stated reason: $refused" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne 4 ]; then
        echo "$name was refused in $standard for more reasons than its cases state" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
done
echo 'claims past what cases over ranges and connected premises state are refused in every standard'
