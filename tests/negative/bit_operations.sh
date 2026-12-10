#!/usr/bin/env bash
# What shifts and bitwise operators cannot let through (SPEC.md ARITH-005,
# 29.4, Annex T.4, T.5).
#
# Every shift owes a count in range, and a signed one a nonnegative operand and,
# shifting left, a result its type holds, on the path that evaluates it. Each
# program here is one step past that boundary, or claims what C++ does not
# compute, and must be refused for that reason. Its accepted twin is in
# `fixtures/bit_operations.cpp`, driven by `e2e/bit_operations.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-operations.XXXXXX")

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

defined() {
    echo "an operation in verified function '$1' is not shown to have defined behavior: $2"
}

count() {
    echo "invalid shift count: the count '$1' of '$2' is not shown to be at least 0 and less than 32, the width of 'unsigned int'"
}

# SPEC: ARITH-005, DEFINEDBEHAVIOR-004, ARITH-012
# A count not known to be below the width, one that may be negative, and one
# equal to the width. Each diagnostic names the operation, the count, the
# width and the rule.
refuse bits_count_unbounded \
    "bits_count_unbounded.cpp:7:12: error [kernel-rejection]: $(defined shifted_by "$(count k 'x << k')")" \
    "DEFINEDBEHAVIOR-004"
refuse bits_count_negative \
    "bits_count_negative.cpp:7:12: error [kernel-rejection]: $(defined shifted_by "$(count k 'x << k')")"
refuse bits_count_width \
    "bits_count_width.cpp:6:12: error [kernel-rejection]: $(defined times_eight "$(count 32 'x << 32')")"

# SPEC: DEFINEDBEHAVIOR-005, ARITH-008
# A signed operand that may be negative, shifted either way, and a signed
# result the type may not hold.
refuse bits_negative_left \
    "bits_negative_left.cpp:7:12: error [kernel-rejection]: $(defined scaled \
        "negative shift operand: 'x' of 'x << 2' on the signed type 'int' is not shown to be nonnegative")" \
    "DEFINEDBEHAVIOR-005"
refuse bits_negative_right \
    "bits_negative_right.cpp:6:12: error [kernel-rejection]: $(defined halved \
        "negative shift operand: 'x' of 'x >> 1' on the signed type 'int' is not shown to be nonnegative")"
refuse bits_overflow_left \
    "bits_overflow_left.cpp:7:12: error [kernel-rejection]: $(defined scaled \
        "signed left shift overflow: 'x << 2' on the signed type 'int' is not shown to stay within 'int'")"

# SPEC: EXPR-018, DEFINEDBEHAVIOR-004
# A compound shift owes its count like the shift it is.
refuse bits_update_count \
    "bits_update_count.cpp:7:5: error [kernel-rejection]: $(defined updated "invalid shift count: the count 'k'")"

# SPEC: ARITH-005, CONSTRUCT-021, CONSTRUCT-035, CONSTRUCT-036
# Claims C++ does not compute: the value each operator denotes is exact, so a
# wrong one is refused, never approximated into truth.
refuse bits_wrong_shift "bits_wrong_shift.cpp:6:12: error [kernel-rejection]: return path 'times_eight path 1' does not satisfy its contract"
refuse bits_wrong_mask "bits_wrong_mask.cpp:6:12: error [proof-failure]: verified function 'low_byte' does not satisfy its contract"
refuse bits_wrong_complement \
    "bits_wrong_complement.cpp:6:12: error [proof-failure]: verified function 'inverted' does not satisfy its contract"
refuse bits_wrong_or "bits_wrong_or.cpp:6:12: error [proof-failure]: verified function 'with_flags' does not satisfy its contract"

echo 'shifts and bitwise operators refused at every boundary'
