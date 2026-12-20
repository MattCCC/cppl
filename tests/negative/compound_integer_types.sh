#!/usr/bin/env bash
# SPEC: ARITH-013, ARITH-008, DECLCOVER-011
# Claims an update computed at its promoted or common type does not meet.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/compound-integers.XXXXXX")
refuse() {
    local name="$1" standard="$2" log="$run/$1.$2.log" status=0 diagnostic
    shift 2
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/$name" ] || grep -qE 'PROVEN|C\+\+L Trust Report|\[internal\]' "$log"; then
        echo "$name was not refused in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$log"; then
            echo "$name did not fail in $standard for the stated reason: $diagnostic" >&2
            cat "$log" >&2
            exit 1
        fi
    done
}
undefined() {
    echo "an operation in verified function '$1' is not shown to have defined behavior: $2"
}
for standard in c++17 c++20 c++23 c++26; do
    refuse compound_integer_signedness "$standard" "return path 'wrong_signed_division path 1' does not satisfy its contract"
    refuse compound_integer_narrowing "$standard" "$(undefined wrong_narrowing 'unrepresentable conversion')"
    refuse compound_integer_claims "$standard" \
        "$(undefined wider_operand 'unrepresentable conversion')" \
        "return path 'unit_update path 1' does not satisfy its contract" \
        "verified function 'point_update' does not satisfy its contract" \
        "return path 'enumerator_update path 1' does not satisfy its contract" \
        "$(undefined tick 'unrepresentable bit-field store')" \
        "$(undefined lower 'unrepresentable bit-field store')" \
        "return path 'remaining path 1' does not satisfy its contract" \
        "return path 'full path 1' does not satisfy its contract" \
        "$(undefined total 'unrepresentable bit-field store')" \
        "return path 'before_tick path 1' does not satisfy its contract" \
        "$(undefined shifted 'invalid shift count')" \
        "return path 'masked path 1' does not satisfy its contract" \
        "return path 'kept path 1' does not satisfy its contract" \
        "call-site precondition for 'too_wide -> scale_small' is not proven" \
        "$(undefined no_room 'unrepresentable conversion')" \
        "return path 'reversed_dividends path 1' does not satisfy its contract"
done
echo 'false claims about promoted updates refused in every language mode'
