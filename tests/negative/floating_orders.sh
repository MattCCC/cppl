#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-002
# Claims that read an order from a failed comparison, a strict order from one
# that is not, or an order between values no premise orders are refused at
# their functions, and nothing is described as proven. The accepted counterpart
# is `fixtures/floating_orders.cpp`, driven by `e2e/floating_orders.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-orders.XXXXXX")
log="$run/orders.log"
fail() {
    echo "$1" >&2
    cat "$log" >&2
    exit 1
}
for standard in c++17 c++20 c++23 c++26; do
    if "$CPPL" "-std=$standard" -ffp-contract=off --cppl-trust-report "$FIXTURES/negative/floating_orders.cpp" \
        -o "$run/program" > "$log" 2>&1; then
        fail "floating_orders.cpp was accepted in $standard"
    fi
    [ ! -e "$run/program" ] || fail "a program was produced in $standard"
    ! grep -qE 'PROVEN|C\+\+L Trust Report' "$log" || fail "something was described as proven in $standard"
    for name in lifted itself strict apart flipped unrelated; do
        grep -Eq "error \[(kernel-rejection|proof-failure)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" \
            "$log" || fail "'$name' was not refused for its false claim in $standard"
    done
done
echo 'orders no comparison in scope establishes refused, a NaN among the values that falsify them'
