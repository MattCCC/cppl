#!/usr/bin/env bash
# What a bit-field cannot let through (SPEC.md DECLCOVER-011, CONSTRUCT-122).
#
# A bit-field holds the values of its width and promotes by it. A claim past its
# width, or one that reads it at its declared type, is refused by the kernel; a
# store of a value it cannot hold, which C++ leaves the implementation to
# choose, is refused as an obligation that does not hold; and a write to one
# bit-field leaves the one beside it as it was. What this implementation does
# not model is refused by name: a bit-field wider than its type, a refined one,
# one of a union, one with a default member initializer, and an update computed
# in the promoted type. Clang refuses taking a bit-field's address and binding a
# non-const reference to one. The accepted programs, an unnamed bit-field among
# them, are in `fixtures/bit_fields.cpp`, driven by `e2e/bit_fields.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-fields.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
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
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# A claim past a bit-field's width, read by value or through a pointer, or one by
# its declared type's promotion, is refused by the kernel; a store of a value the
# bit-field cannot hold, as 9 into three bits or an enumerator of 2 into one,
# owes that it fits, written or initialized, signed or unsigned; and a write to
# one bit-field does not reach the one beside it.
# SPEC: CONSTRUCT-122, DECLCOVER-011, ARITH-008
refuse bit_field_wrong_claims \
    "bit_field_wrong_claims.cpp:16:18: error [proof-failure]: verified function 'count_of' does not satisfy its contract" \
    "bit_field_wrong_claims.cpp:22:18: error [proof-failure]: verified function 'delta_of' does not satisfy its contract" \
    "bit_field_wrong_claims.cpp:28:12: error [kernel-rejection]: return path 'below path 1' does not satisfy its contract" \
    "bit_field_wrong_claims.cpp:35:5: error [kernel-rejection]: an operation in verified function 'nine' is not shown to have defined behavior: unrepresentable bit-field store: '9' of type 'unsigned int' is not shown to be a value of the unsigned 3-bit bit-field it is stored into" \
    "bit_field_wrong_claims.cpp:42:5: error [kernel-rejection]: an operation in verified function 'set_count' is not shown to have defined behavior: unrepresentable bit-field store: 'value#3' of type 'unsigned int' is not shown to be a value of the unsigned 3-bit bit-field it is stored into" \
    "bit_field_wrong_claims.cpp:49:5: error [kernel-rejection]: an operation in verified function 'set_delta' is not shown to have defined behavior: unrepresentable bit-field store: 'value#3' of type 'int' is not shown to be a value of the signed 4-bit bit-field it is stored into" \
    "bit_field_wrong_claims.cpp:55:11: error [kernel-rejection]: an operation in verified function 'initialized' is not shown to have defined behavior: unrepresentable bit-field store: '9' of type 'unsigned int' is not shown to be a value of the unsigned 3-bit bit-field it is stored into" \
    "bit_field_wrong_claims.cpp:63:2: error [kernel-rejection]: return path 'neighbour path 1' does not satisfy its contract" \
    "bit_field_wrong_claims.cpp:69:19: error [kernel-rejection]: return path 'pointed_count path 1' does not satisfy its contract" \
    "bit_field_wrong_claims.cpp:82:5: error [kernel-rejection]: an operation in verified function 'halted' is not shown to have defined behavior: unrepresentable bit-field store: '2' of type 'Mode' is not shown to be a value of the unsigned 1-bit bit-field it is stored into"

# A bit-field wider than its type keeps padding bits no value of the type
# holds, whatever the type, `bool` included.
# SPEC: CONSTRUCT-122, DECLCOVER-011
refuse bit_field_wider \
    "bit_field_wider.cpp:16:19: error [unsupported-semantics]: verified function 'code_of' has a body this implementation cannot state as a value: bit-field 'code' is 9 bits wide, wider than its type 'unsigned char' of 8 bits, whose extra bits are padding (SPEC.md DECLCOVER-011)" \
    "bit_field_wider.cpp:22:15: error [unsupported-semantics]: verified function 'set_of' has a body this implementation cannot state as a value: bit-field 'set' is 2 bits wide, wider than its type 'bool', which holds one bit (SPEC.md DECLCOVER-011)"

# A refinement's predicate is stated of the declared type, not of the width the
# bit-field holds, through the implicit object or through a value of the class.
# SPEC: CONSTRUCT-122, DECLCOVER-011, REFINE-060
refuse bit_field_refined \
    "bit_field_refined.cpp:12:23: error [unsupported-semantics]: verified function 'Gauge::read_level' has a body this implementation cannot state as a value: bit-field 'level' is declared with the refinement 'Small', whose predicate is stated of its declared type rather than of its width (SPEC.md DECLCOVER-011)" \
    "bit_field_refined.cpp:19:19: error [unsupported-semantics]: verified function 'level_of' has a body this implementation cannot state as a value: bit-field 'level' is declared with the refinement 'Small', whose predicate is stated of its declared type rather than of its width (SPEC.md DECLCOVER-011)"

# A bit-field of a union shares its storage with every other member, in a named
# union and in a struct's anonymous one.
# SPEC: CONSTRUCT-122, DECLCOVER-011, MEM-007
refuse bit_field_union \
    "bit_field_union.cpp:19:19: error [unsupported-semantics]: verified function 'low_of' has a body this implementation cannot state as a value: bit-field 'low' is a member of a union, whose members share one storage (SPEC.md DECLCOVER-011)" \
    "bit_field_union.cpp:25:19: error [unsupported-semantics]: verified function 'small_of' has a body this implementation cannot state as a value: bit-field 'small' is a member of a union, whose members share one storage (SPEC.md DECLCOVER-011)"

# libclang shows a bit-field's width where its default member initializer
# would be, so the initializer is refused rather than read: the width, 3, is
# not the 5 C++ stores, whether the object is value- or default-initialized.
# SPEC: CONSTRUCT-122, DECLCOVER-011, EDGECASE-061
refuse bit_field_default_initializer \
    "bit_field_default_initializer.cpp:12:19: error [unsupported-semantics]: verified function 'width_read' has a body this implementation cannot state as a value: local 'value' of type 'Defaulted' leaves out 'value.count', a bit-field whose default member initializer this implementation cannot read, which is not modeled (SPEC.md DECLCOVER-011)" \
    "bit_field_default_initializer.cpp:19:19: error [unsupported-semantics]: verified function 'default_initialized' has a body this implementation cannot state as a value: local 'value' of type 'Defaulted' is default-initialized, and leaves 'value.count', a bit-field whose default member initializer this implementation cannot read, which is not modeled (SPEC.md DECLCOVER-011)"

# An increment or a compound assignment computes in the type the bit-field's
# width promotes it to, which may be `int`, and stores the result back.
# SPEC: CONSTRUCT-122, DECLCOVER-011, ARITH-013
refuse bit_field_update \
    "bit_field_update.cpp:11:15: error [unsupported-semantics]: verified function 'tick' has a body this implementation cannot state as a value: updating the bit-field 'counter.ticks' of type 'unsigned int : 4' computes in the type its width promotes it to and stores the result back, which is not modeled; assign it instead (SPEC.md ARITH-013, DECLCOVER-011)" \
    "bit_field_update.cpp:18:15: error [unsupported-semantics]: verified function 'lap' has a body this implementation cannot state as a value: updating the bit-field 'counter.laps' of type 'unsigned int : 4' computes in the type its width promotes it to and stores the result back, which is not modeled; assign it instead (SPEC.md ARITH-013, DECLCOVER-011)"

# A bit-field has no address, and a non-const reference cannot bind to one:
# C++ refuses both, and Clang reports them before anything is verified.
# SPEC: CONSTRUCT-122, DECLCOVER-011
refuse bit_field_address \
    "bit_field_address.cpp:15:33: error [cpp-semantic]: address of bit-field requested" \
    "bit_field_address.cpp:23:15: error [cpp-semantic]: non-const reference cannot bind to bit-field 'count'"

echo "bit-field negatives refused for the stated reasons"
