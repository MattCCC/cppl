#!/usr/bin/env bash
# SPEC: STDMODEL-003, STDMODEL-004, STDMODEL-005, STDOBL-024, STDOBL-025,
# STDOBL-026, STDOBL-043, STDOBL-044, STORAGE-010, FLOAT-003
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/standard_library.XXXXXX")

refuse() {
    if "$CPPL" -std=c++23 -ffp-contract=off -c "$@" -o "$run/refused.o" > "$run/report" 2>&1 ||
        [ -e "$run/refused.o" ]; then
        echo "accepted $*" >&2
        exit 1
    fi
}

diagnostic() {
    grep -Fq -- "$1" "$run/report" || { echo "missing $1" >&2; cat "$run/report" >&2; exit 1; }
}

false_result() {
    local name
    for name in "$@"; do
        diagnostic "error [kernel-rejection]: return path '$name path 1' does not satisfy its contract"
    done
}

refuse "$FIXTURES/negative/integer_transfers.cpp"
false_result not_new not_old not_first not_second possible_alias
for name in uninitialized_swap uninitialized_exchange assumed_old; do
    diagnostic "an operation in verified function '$name' is not shown to have defined behavior: read of an uninitialized local"
done
diagnostic "'other::swap'"
diagnostic "'std::exchange' requires two nonvolatile arguments of the same integer type"
for line in 54 60; do
    diagnostic "integer_transfers.cpp:$line:5: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'"
done

refuse "$FIXTURES/negative/library_predicates.cpp"
false_result signed_wrap byte_overflow zero_bit byte_width nan_order

refuse "$FIXTURES/negative/bit_permutations.cpp"
false_result wrong_direction reversed_bits
diagnostic "call-site precondition for 'too_large -> std::bit_ceil' is not proven"
diagnostic "call-site precondition for 'promoted_byte -> std::bit_ceil' is not proven"
diagnostic "'std::bit_ceil' requires a representable result"

refuse "$FIXTURES/negative/integer_gcd.cpp"
false_result common_but_smaller
for name in first_minimum second_minimum; do
    diagnostic "call-site precondition for '$name -> std::gcd' is not proven"
done
diagnostic "'std::gcd' needs constant operands or a zero second operand"
diagnostic "'std::gcd' requires checked remainders"
diagnostic "error [unsupported-semantics]: verified function 'namesake'"

sum_comparisons() {
    refuse "$@" "$FIXTURES/negative/sum_comparisons.cpp"
    false_result nan_equal distinct_zeros ignored_error same_tag
    diagnostic "call-site precondition for 'eager_fallback -> std::optional::value' is not proven"
}
sum_comparisons
sum_comparisons -stdlib=libc++

refuse "$FIXTURES/negative/array_algorithms.cpp"
false_result stale_count longer_prefix
for name in mixed_range short_range custom_order; do
    diagnostic "error [unsupported-semantics]: verified function '$name'"
done
diagnostic 'std::equal requires at least as many elements in its second range'

refuse "$FIXTURES/negative/owner_transfers.cpp"
for name in moved_from after_reset after_expiry after_release cast_consumed; do
    diagnostic "error [unsupported-semantics]: verified function '$name'"
done
test "$(grep -c 'requires a live owned object' "$run/report")" = 5
diagnostic "error [proof-failure]: verified function 'stale_owner' does not satisfy its contract"

refuse "$FIXTURES/negative/owner_inputs.cpp"
diagnostic "owners::true_asks_first"
diagnostic "requires 'readable(p)'"
diagnostic "requires 'readable(b)'"
for name in missing_test wrong_arm different; do
    diagnostic "an operation in verified function '$name' is not shown to have defined behavior: the unique_ptr is not shown to own an object"
done
diagnostic "return path 'invented_value path 1' does not satisfy its contract"
diagnostic "bool(p) = 1"
diagnostic "*p (when present) = 1"
for name in after_reset clobber read_after_transfer unchecked_transfer; do
    diagnostic "error [unsupported-semantics]: verified function '$name'"
done
for name in write_access counted test_in_clause; do
    diagnostic "precondition of verified function '$name' is not modeled by this implementation: a unique_ptr parameter"
done

# The macros come from the verified unit, including changes after an include.
configuration() {
    printf '%s\n' '#include <bit>' "#undef $1" "#define $1 $2" \
        'verified bool one() ensures (result) { return std::has_single_bit(1u); }' > "$run/config.cpp"
    refuse -stdlib=libc++ "$run/config.cpp"
    diagnostic "$3"
}
configuration _LIBCPP_ABI_VERSION 2 'stable ABI, version 1'
configuration _LIBCPP_VERSION 990000 'headers define _LIBCPP_VERSION 990000'
configuration _GLIBCXX_RELEASE 15 'do not identify libc++ unambiguously'
