#!/usr/bin/env bash
# SPEC: CONSTRUCT-112, CONSTRUCT-122, DECLCOVER-011, ARITH-008, ARITH-013
# What a name bound to a bit-field cannot let through (C++ [dcl.struct.bind],
# [class.bit]): a store through it of a value its width cannot hold, unsigned
# or signed; a claim past its width; a claim that a store through a copy's name
# reaches the original, or that one through a reference's name reaches another
# member. Refused by name: a name bound to a bit-field the model does not
# cover, one declared with a refinement or one wider than its type, and an
# increment or a compound assignment through a name bound to a narrow
# bit-field, computed in the type the width promotes it to. The accepted
# counterpart is `fixtures/bit_field_bindings.cpp`, driven by
# `e2e/bit_field_bindings.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-field-bindings.XXXXXX")

refuse() {
    local name="$1" standard="$2"
    shift 2
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

body() {
    echo "error [unsupported-semantics]: verified function '$1' has a body this implementation cannot state as a value: $2"
}
store() {
    echo "error [kernel-rejection]: an operation in verified function '$1' is not shown to have defined behavior: unrepresentable bit-field store: 'x' of type '$2' is not shown to be a value of the $3 bit-field it is stored into"
}
updating() {
    echo "updating the bit-field '$1' of type 'unsigned int : 4' computes in the type its width promotes it to and stores the result back, which is not modeled; assign it instead (SPEC.md ARITH-013, DECLCOVER-011)"
}

for standard in c++17 c++20 c++23; do
    refuse bit_field_bindings_claims "$standard" \
        "bit_field_bindings_claims.cpp:24:5: $(store too_wide 'unsigned int' 'unsigned 4-bit')" \
        "bit_field_bindings_claims.cpp:34:5: $(store signed_too_wide int 'signed 5-bit')" \
        "bit_field_bindings_claims.cpp:42:12: error [proof-failure]: verified function 'below_fifteen' does not satisfy its contract" \
        "bit_field_bindings_claims.cpp:52:17: error [kernel-rejection]: return path 'copy_reaches path 1' does not satisfy its contract" \
        "bit_field_bindings_claims.cpp:61:2: error [kernel-rejection]: return path 'neighbour path 1' does not satisfy its contract"
    refuse bit_field_bindings_unmodeled "$standard" \
        "bit_field_bindings_unmodeled.cpp:23:19: $(body level_of "structured binding '[level]' is not modeled: bit-field 'level' is declared with the refinement 'Small', whose predicate is stated of its declared type rather than of its width (SPEC.md DECLCOVER-011)")" \
        "bit_field_bindings_unmodeled.cpp:30:19: $(body code_of "structured binding '[code]' is not modeled: bit-field 'code' is 9 bits wide, wider than its type 'unsigned char' of 8 bits, whose extra bits are padding (SPEC.md DECLCOVER-011)")" \
        "bit_field_bindings_unmodeled.cpp:37:19: $(body incremented "$(updating '[low, high].high')")" \
        "bit_field_bindings_unmodeled.cpp:46:19: $(body added "$(updating bits.low)")"
done
echo 'names bound to bit-fields refused where a store does not fit, a claim does not hold, or the bit-field is not modeled'
