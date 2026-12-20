#!/usr/bin/env bash
# Every refused twin must fail on its own obligation.
set -euo pipefail
mkdir -p "$3"
run=$(mktemp -d "$3/floating_comparisons.XXXXXX")
log="$run/errors"
fail() {
    echo "$1" >&2
    cat "$log" >&2
    exit 1
}
for standard in c++17 c++20 c++23 c++26; do
    if "$1" "-std=$standard" -ffp-contract=off --cppl-trust-report "$2/negative/floating_comparisons.cpp" \
        -o "$run/program" > "$log" 2>&1; then
        fail "false claim accepted in $standard"
    fi
    [ ! -e "$run/program" ] || fail "a program was produced in $standard"
    ! grep -qE 'PROVEN|C\+\+L Trust Report' "$log" || fail "success reported in $standard"
    for name in unchecked missing_left missing_right failed_order unequal too_strict disjunctive_strict; do
        grep -Eq "error \[(kernel-rejection|proof-failure)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" \
            "$log" || fail "missing contract failure for $name in $standard"
    done
done
