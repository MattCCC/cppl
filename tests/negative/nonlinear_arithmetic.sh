#!/usr/bin/env bash
# What products of unknowns, squares and division cannot let through (SPEC.md
# 29; KERNEL.md 12).
#
# Each program here claims one step past what its factors' ranges give, or
# multiplies past its type, and must be refused for that reason: the lemmas the
# automation proves bound a product by its factors' ranges and no further. The
# accepted twins are in `fixtures/nonlinear_arithmetic.cpp`, driven by
# `e2e/nonlinear_arithmetic.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nonlinear-arithmetic.XXXXXX")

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

# SPEC: ARITH-003
# The bound one past the greatest product.
refuse nonlinear_false_bound \
    "nonlinear_false_bound.cpp:8:12: error [proof-failure]: verified function 'product_bounded_too_tightly' does not satisfy its contract"

# SPEC: ARITH-006, DEFINEDBEHAVIOR-001
# A product the ranges let leave `int`.
refuse nonlinear_overflowing_product \
    "nonlinear_overflowing_product.cpp:9:12: error [kernel-rejection]: an operation in verified function 'signed_product_too_wide' is not shown to have defined behavior: signed overflow: 'x * y' on the signed type 'int' is not shown to stay within 'int'" \
    "C++ leaves a signed multiplication undefined"

# SPEC: ARITH-003, ARITH-006, ARITH-007
# A wrapped product, a square at zero, a factor that may be negative, a factor
# that may be zero, a product of ones, a truncated quotient, and a remainder by
# the largest divisor.
refuse nonlinear_false_claims \
    "error [proof-failure]: verified function 'wrapped_product' does not satisfy its contract" \
    "nonlinear_false_claims.cpp:18:12: error [kernel-rejection]: return path 'square_above_zero path 1' does not satisfy its contract" \
    "verified function 'scaled_by_any_sign' does not satisfy its contract" \
    "verified function 'product_from_zero' does not satisfy its contract" \
    "return path 'product_at_least_sum path 1' does not satisfy its contract" \
    "verified function 'halved_exactly' does not satisfy its contract" \
    "verified function 'bucket_below_nine' does not satisfy its contract"
