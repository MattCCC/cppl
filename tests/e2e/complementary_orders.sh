#!/usr/bin/env bash
# A comparison of two integers and the comparison stating the same order are
# one proposition in conversion (SPEC.md PROOF-020): `!(a >= b)` is `a < b`.
# Each conversion is linear-arithmetic evidence the kernel and the independent
# checker read; another order, other operands, another type and a
# floating-point comparison are refused.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/complementary-orders.XXXXXX")

# SPEC: PROOF-020, EQ-004, PROOF-012
for standard in c++17 c++20 c++23 c++26; do
    binary="$run/orders_$standard"
    report="$run/orders_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/complementary_orders.cpp" -o "$binary" --cppl-trust-report > "$report"

    grep -Eq "^Laws proven: +1$" "$report"
    grep -Eq "^Proof declarations proven: +9$" "$report"
    grep -Eq "^Laws trusted: +0$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Assumption-free claims: +10$" "$report"

    output=$("$binary")
    if [ "$output" != "orders" ]; then
        echo "expected the verified program to print orders, got '$output'" >&2
        exit 1
    fi
done

# The independent checker accepts every conversion certificate.
"$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/complementary_orders.cpp" "--cppl-emit-evidence=$run/orders.ev" > /dev/null
"$RECHECK" "$run/orders.ev" > "$run/recheck"
grep -Fq "10 proven assumption-free" "$run/recheck"
grep -Fq "0 rejected of 10 obligations" "$run/recheck"

# SPEC: PROOF-020
expect_refused() {
    local log=$1
    local message=$2
    if ! grep -Fq -- "$message" "$log"; then
        echo "expected: $message" >&2
        cat "$log" >&2
        exit 1
    fi
}

if "$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/negative/complementary_orders.cpp" > "$run/refused.log" 2>&1; then
    echo "a weaker order, other operands, another order or another type was accepted" >&2
    exit 1
fi
for refusal in "8:5: error [proof-failure]: 'below' does not prove what proof 'weaker' claims" \
    "15:5: error [proof-failure]: 'below' does not prove what proof 'other_operand' claims" \
    "22:5: error [proof-failure]: 'below' does not prove what proof 'not_the_complement' claims" \
    "29:5: error [proof-failure]: 'below' does not prove what proof 'other_type' claims"; do
    expect_refused "$run/refused.log" "complementary_orders.cpp:$refusal"
done

# NaN makes `!(f < 1.0)` true and `f >= 1.0` false. Contraction is off so that
# the comparison, not a fused operation, is what the program states.
if "$CPPL" -std=c++20 -ffp-contract=off -fsyntax-only "$FIXTURES/negative/complementary_floating_orders.cpp" > "$run/floating.log" 2>&1; then
    echo "a floating-point comparison was read as its complement" >&2
    exit 1
fi
expect_refused "$run/floating.log" \
    "complementary_floating_orders.cpp:9:5: error [proof-failure]: 'above' does not prove what proof 'floating' claims"
