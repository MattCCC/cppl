#!/usr/bin/env bash
# SPEC: ARITH-003, ARITH-006, DEFINEDBEHAVIOR-001
#
# Products of bounded unknowns, attacked (SPEC.md ARITH-003, ARITH-006;
# KERNEL.md 12). `fixtures/negative/nonlinear_adv_overflow.cpp` multiplies
# operands C++ promotes to `int` from 16-bit bit-fields, `char16_t`,
# `unsigned short`, an enumeration of fixed type `unsigned short`, 17-bit and
# 31-bit bit-fields, the corners INT_MIN * -1 and LLONG_MIN * -1, squares one
# past `int` and `long long`, `unsigned` widened to `long long`, and products
# widened or narrowed only after they overflow: each is refused as an
# operation not shown to have defined behavior.
# `fixtures/negative/nonlinear_adv_claims.cpp` claims one step past what the
# ranges give -- unsigned wraps of two, three and four factors and of an order,
# `int` and `long` converted to unsigned before they multiply, exact
# McCormick corners, a square at zero, a refinement, a bit-field, an
# enumeration's fixed type and a stale bound as factor bounds -- and each claim
# is refused. Neither writes a program or is described as proven. The true
# claims are proven and run by `e2e/nonlinear_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nonlinear-adversarial.XXXXXX")

# refuse <fixture> <standard> <diagnostic>...: refused with each diagnostic,
# writing no program and claiming nothing proven.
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

# overflow <line:column> <function> <product> <type>: the product is not shown
# to stay within its signed type.
overflow() {
    echo "nonlinear_adv_overflow.cpp:$1: error [kernel-rejection]: an operation in verified function '$2' is not shown to have defined behavior: signed overflow: '$3' on the signed type '$4' is not shown to stay within '$4'"
}

# unsatisfied <line:column> <function>: the contract is refused.
unsatisfied() {
    echo "nonlinear_adv_claims.cpp:$1: error [proof-failure]: verified function '$2' does not satisfy its contract"
}

# path <line:column> <function>: the function's only return path is refused.
path() {
    echo "nonlinear_adv_claims.cpp:$1: error [kernel-rejection]: return path '$2 path 1' does not satisfy its contract"
}

promoted='(int)a * (int)b'
for standard in c++17 c++20; do
    # SPEC: ARITH-006, DEFINEDBEHAVIOR-001, CONSTRUCT-044
    # Promotion to `int` and the corners of signed ranges overflow.
    refuse nonlinear_adv_overflow "$standard" \
        "$(overflow 25:12 bit_product '(int)(unsigned int)project<0>(b) * (int)(unsigned int)project<1>(b)' int)" \
        "$(overflow 31:12 char16_product "$promoted" int)" \
        "$(overflow 37:12 mixed_product "$promoted" int)" \
        "$(overflow 43:12 short_product "$promoted" int)" \
        "$(overflow 49:12 enum_product "$promoted" int)" \
        "$(overflow 55:12 signed_bits '(int)project<2>(b) * (int)project<2>(b)' int)" \
        "$(overflow 61:12 wide_bits '(int)(unsigned int)project<3>(b) * (int)(unsigned int)project<3>(b)' int)" \
        "$(overflow 67:30 stored_short '(int)s * (int)s' int)" \
        "$(overflow 75:12 min_times_minus_one 'a * b' int)" \
        "$(overflow 82:12 ll_min_times 'a * b' 'long long')" \
        "$(overflow 89:12 square_edge 'a * a' int)" \
        "$(overflow 96:12 wide_square 'a * a' 'long long')" \
        "$(overflow 102:12 widened_unsigned '(long long)u * (long long)v' 'long long')" \
        "$(overflow 108:35 narrowed_late 'a * b' int)"

    # SPEC: ARITH-003, ARITH-006
    # Each claim is one step past what the ranges and the types give.
    refuse nonlinear_adv_claims "$standard" \
        "$(unsatisfied 27:12 wraps64)" \
        "$(unsatisfied 34:12 wraps32)" \
        "$(unsatisfied 41:12 triple_wrap)" \
        "$(unsatisfied 50:12 quadruple)" \
        "$(unsatisfied 57:12 kept_order)" \
        "$(unsatisfied 64:12 kept_order64)" \
        "$(unsatisfied 71:12 wide_wrap)" \
        "$(unsatisfied 78:12 mixed)" \
        "$(unsatisfied 85:35 mixed_widened)" \
        "$(unsatisfied 92:12 long_mixed)" \
        "$(path 98:12 small_mixed_tight)" \
        "$(path 105:12 corners_tight)" \
        "$(path 112:12 mc_cormick_wrong)" \
        "$(path 119:12 square_negative)" \
        "$(path 125:12 short_square)" \
        "$(unsatisfied 132:12 order_wrong)" \
        "$(unsatisfied 138:12 small_product)" \
        "$(unsatisfied 144:12 refined_product)" \
        "$(unsatisfied 150:12 bit_bounded)" \
        "$(unsatisfied 156:12 full_bits)" \
        "$(unsatisfied 162:34 enum_small)" \
        "$(unsatisfied 171:12 stale_bound)"
done

echo 'products past their ranges or their types are refused'
