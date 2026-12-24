#!/usr/bin/env bash
# What bounds through a quotient by an unknown divisor, and a table an
# invariant states, cannot let through (RFC 0033; KERNEL.md 11, 12).
#
# Each program here is one change from an accepted twin in
# `fixtures/quotient_bounds.cpp`, driven by `e2e/quotient_bounds.sh`, and must be
# refused for that change: the integer lemma table's rows hold only under their
# premises, and a table states only the values it names.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/quotient-bounds.XXXXXX")

# The messages below spell std::int64_t as Linux does. On macOS it is `long long`.
int64='long'
if [ "$(uname -s)" = Darwin ]; then int64='long long'; fi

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
        diagnostic=${diagnostic//"'long'"/"'$int64'"}
        diagnostic=${diagnostic//"(long)"/"($int64)"}
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# SPEC: ARITH-006, DEFINEDBEHAVIOR-001
# A guard one short: `x - 1 > INT64_MAX / y` lets `x` be the quotient plus one.
refuse quotient_off_by_one_guard \
    "quotient_off_by_one_guard.cpp:19:15: error [kernel-rejection]: an operation in verified function 'product_fits_off_by_one' is not shown to have defined behavior: signed overflow: 'x#0 * y#1' on the signed type 'long' is not shown to stay within 'long'" \
    "quotient_off_by_one_guard.cpp:19:15: note: counterexample: the goal is false when x = 2, y = 9223372036854775807, product = 0"

# SPEC: ARITH-007
# A divisor the guard lets be zero.
refuse quotient_missing_nonzero \
    "quotient_missing_nonzero.cpp:14:13: error [kernel-rejection]: an operation in verified function 'product_fits_zero_divisor' is not shown to have defined behavior: division by zero: the divisor 'y#1' of '9223372036854775807 / y#1' ('long') is not shown to be nonzero" \
    "quotient_missing_nonzero.cpp:14:13: note: counterexample: the goal is false when x = 1, y = 0, product = 0"

# SPEC: ARITH-006, DEFINEDBEHAVIOR-001
# The guard of the other sign: a bound below the least quotient says nothing of
# a positive product.
refuse quotient_wrong_sign \
    "quotient_wrong_sign.cpp:20:15: error [kernel-rejection]: an operation in verified function 'product_fits_wrong_sign' is not shown to have defined behavior: signed overflow: 'x#0 * y#1' on the signed type 'long' is not shown to stay within 'long'" \
    "quotient_wrong_sign.cpp:20:15: note: counterexample: the goal is false when x = 2, y = 9223372036854775807, product = 0"

# SPEC: ARITH-006, ARITH-007
# Neither row 0 nor row 1 applies where the dividend may be the least value
# and the divisor -1.
refuse quotient_least_over_minus_one \
    "quotient_least_over_minus_one.cpp:15:12: error [kernel-rejection]: an operation in verified function 'truncated_multiple_of_any' is not shown to have defined behavior: signed division overflow: 'value / divisor' on the signed type 'long' is not shown to avoid the least value of 'long' divided by -1" \
    "quotient_least_over_minus_one.cpp:15:12: error [kernel-rejection]: an operation in verified function 'truncated_multiple_of_any' is not shown to have defined behavior: signed overflow: '(value / divisor) * divisor' on the signed type 'long' is not shown to stay within 'long'" \
    "quotient_least_over_minus_one.cpp:15:12: note: counterexample: the goal is false when value = -9223372036854775808, divisor = -1"

# SPEC: ARITH-006, DEFINEDBEHAVIOR-001
# A divisor past half of int64 lets the doubled remainder leave it.
refuse quotient_rounding_wide_divisor \
    "quotient_rounding_wide_divisor.cpp:16:34: error [kernel-rejection]: an operation in verified function 'round_half_away_wide' is not shown to have defined behavior: signed overflow: '(long)2 * (value % divisor)' on the signed type 'long' is not shown to stay within 'long'" \
    "quotient_rounding_wide_divisor.cpp:16:34: note: counterexample: the goal is false when value = 9223372036854775806, divisor = 9223372036854775807"

# SPEC: ARITH-006, DEFINEDBEHAVIOR-001
# Rounding that starts one short of half the divisor steps from zero where the
# divisor is 1 and the quotient may be the least value.
refuse quotient_rounding_early \
    "quotient_rounding_early.cpp:23:24: error [kernel-rejection]: an operation in verified function 'round_half_away_early' is not shown to have defined behavior: signed overflow: 'truncated#0 - (long)1' on the signed type 'long' is not shown to stay within 'long'" \
    "quotient_rounding_early.cpp:23:24: note: counterexample: the goal is false when value = -9223372036854775808, divisor = 1"

# SPEC: ARITH-006, DEFINEDBEHAVIOR-001
# A divisor of 1 leaves the quotient the least value, and one less leaves int64.
refuse quotient_unhalved_divisor \
    "quotient_unhalved_divisor.cpp:15:12: error [kernel-rejection]: an operation in verified function 'quotient_minus_one_any' is not shown to have defined behavior: signed overflow: '(value / divisor) - (long)1' on the signed type 'long' is not shown to stay within 'long'" \
    "quotient_unhalved_divisor.cpp:15:12: note: counterexample: the goal is false when value = -9223372036854775808, divisor = 1"

# SPEC: ARITH-007
# A divisor of 4 leaves less than a third of the dividend.
refuse quotient_wide_share \
    "quotient_wide_share.cpp:10:12: error [kernel-rejection]: return path 'shared_among_more path 1' does not satisfy its contract"

# SPEC: ARITH-006, DEFINEDBEHAVIOR-001
# A part past its whole scales the share past int64.
refuse quotient_past_divisor \
    "quotient_past_divisor.cpp:11:12: error [kernel-rejection]: an operation in verified function 'part_past_share' is not shown to have defined behavior: signed overflow: '(value / whole) * part' on the signed type 'long' is not shown to stay within 'long'"

# SPEC: ARITH-007
# The order of two quotients of one dividend is not the order of their divisors.
refuse quotient_reversed_shares \
    "quotient_reversed_shares.cpp:10:12: error [kernel-rejection]: return path 'shared_among_fewer path 1' does not satisfy its contract"

# SPEC: ARITH-006, DEFINEDBEHAVIOR-001
# A divisor of 1 leaves the greatest value, whichever case its sign takes.
refuse quotient_any_sign_unhalved \
    "quotient_any_sign_unhalved.cpp:11:12: error [kernel-rejection]: an operation in verified function 'quotient_and_one_any' is not shown to have defined behavior: signed overflow: '(value / divisor) + (long)1' on the signed type 'long' is not shown to stay within 'long'"

# SPEC: ARITH-006, LOOP-001
# A table one row past int64: 10^18 * 10 does not fit.
refuse power_of_ten_past_int64 \
    "power_of_ten_past_int64.cpp:40:17: error [kernel-rejection]: an operation in verified function 'power_of_ten_too_far' is not shown to have defined behavior: signed overflow: 'power#2 * (long)10' on the signed type 'long' is not shown to stay within 'long'"

# SPEC: LOOP-001
# A row the step does not reach: 100 * 10 is not 1001.
refuse power_of_ten_wrong_row \
    "power_of_ten_wrong_row.cpp:17:5: error [kernel-rejection]: loop invariant 'power_of_ten_misstated loop at line 17 invariant 1' is not preserved by an iteration"
