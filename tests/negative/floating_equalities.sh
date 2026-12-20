#!/usr/bin/env bash
# SPEC: EQ-001, EQ-008, FLOAT-002
# Claims that confuse the formal equality of floating values with C++'s `==` are
# refused at their functions, and nothing is described as proven. The accepted
# counterpart is `fixtures/floating_equalities.cpp`, driven by
# `e2e/floating_equalities.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-equalities.XXXXXX")
log="$run/equalities.log"
fail() {
    echo "$1" >&2
    cat "$log" >&2
    exit 1
}
for standard in c++17 c++20 c++23 c++26; do
    if "$CPPL" "-std=$standard" -ffp-contract=off --cppl-trust-report \
        "$FIXTURES/negative/twins/floating_equalities.cpp" -o "$run/program" > "$log" 2>&1; then
        fail "floating_equalities.cpp was accepted in $standard"
    fi
    [ ! -e "$run/program" ] || fail "a program was produced in $standard"
    ! grep -qE 'PROVEN|C\+\+L Trust Report' "$log" || fail "something was described as proven in $standard"
    for name in replaced reflexive unordered overscaled; do
        grep -Eq "error \[(kernel-rejection|proof-failure)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" \
            "$log" || fail "'$name' was not refused for its false claim in $standard"
    done
    ! grep -qE "'kept( path [0-9]+)?' does not satisfy" "$log" || fail "'kept' was refused in $standard"
done
echo 'formal equality of floating values kept apart from their C++ comparison'
