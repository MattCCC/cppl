#!/usr/bin/env bash
# SPEC: ARITH-005, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037
# Ranges of bitwise operators one step past what they compute are refused at
# their functions, and nothing is described as proven: a bound that is no power
# of two less one, one operand left unbounded, and an operand of three taken for
# a bound it is not. The accepted counterpart is `fixtures/bit_ranges.cpp`,
# driven by `e2e/bit_ranges.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-ranges.XXXXXX")
log="$run/ranges.log"
fail() {
    echo "$1" >&2
    cat "$log" >&2
    exit 1
}
for standard in c++17 c++20 c++23 c++26; do
    if "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/negative/twins/bit_ranges.cpp" -o "$run/program" \
        > "$log" 2>&1; then
        fail "bit_ranges.cpp was accepted in $standard"
    fi
    [ ! -e "$run/program" ] || fail "a program was produced in $standard"
    ! grep -qE 'PROVEN|C\+\+L Trust Report' "$log" || fail "something was described as proven in $standard"
    for name in narrower one_bounded no_power signs strictly_shared by_one_operand; do
        grep -Eq "error \[(kernel-rejection|proof-failure)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" \
            "$log" || fail "'$name' was not refused for its false claim in $standard"
    done
done
echo 'ranges of bitwise operators refused one step past what they compute'
