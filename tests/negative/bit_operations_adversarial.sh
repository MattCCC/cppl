#!/usr/bin/env bash
# What shifts and bitwise operators cannot let through at their edges (SPEC.md
# ARITH-005, ARITH-009, ARITH-010, ARITH-011, 29.4, Annex T.4, T.5).
#
# Each program is one step past a boundary its accepted twin in
# `fixtures/bit_operations_adversarial.cpp` stays inside, driven by
# `e2e/bit_operations_adversarial.sh`, and must be refused for that reason.
#
# Which signed shifts are defined depends on the language mode the driver
# compiles in (ARITH-008, ARITH-014, DEFINEDBEHAVIOR-005). The cases are
# grouped by it:
#
#   every mode     a count out of range, a guard that does not reach the
#                  shift, a false claim: refused whatever the mode;
#   before C++20   a shift undefined in C++17: refused at -std=c++17;
#   from C++20     a shift C++20 defines and C++17 does not: refused at
#                  -std=c++17 for that reason, and admitted at -std=c++20,
#                  the same program, so the mode is shown to decide it.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-operations-adversarial.XXXXXX")

# admit <name> <standard>: the program is proven with nothing unresolved.
admit() {
    local name="$1"
    local standard="$2"
    local log="$run/$name.$standard.admitted.log"
    if ! "$CPPL" "-std=$standard" -c --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name.o" > "$log" 2>&1; then
        echo "$name was refused at $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    if ! grep -Eq '^Unresolved obligations: +0$' "$log"; then
        echo "$name left an obligation unresolved at $standard" >&2
        cat "$log" >&2
        exit 1
    fi
}

# refuse <name> <standard> <diagnostic>...
refuse() {
    local name="$1"
    local standard="$2"
    shift 2
    local log="$run/$name.$standard.log"
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted at $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name at $standard" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
        echo "$name was described as proven at $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF -e "$diagnostic" "$log"; then
            echo "$name did not fail at $standard for the stated reason: $diagnostic" >&2
            cat "$log" >&2
            exit 1
        fi
    done
}

defined() {
    echo "an operation in verified function '$1' is not shown to have defined behavior: $2"
}

count() {
    echo "invalid shift count: the count '$1' of '$2' is not shown to be at least 0 and less than ${3:-32}, the width of '${4:-unsigned int}'"
}

overflow() {
    echo "signed left shift overflow: '$1' on the signed type '$2' is not shown to stay within '$2'"
}

negative() {
    echo "negative shift operand: '$1' of '$2' on the signed type 'int' is not shown to be nonnegative"
}

unavailable() {
    echo "error [unsupported-semantics]: verified function '$1' cannot be stated to the formal core: '$2' is not available to the formal core as a definition"
}

# ---- every mode -------------------------------------------------------------

# SPEC: ARITH-005, DEFINEDBEHAVIOR-004, ARITH-012
# The count of a 64-bit shift is owed below 64, and a count of a narrow, an
# unsigned or a short type owes the bounds its own type leaves open.
refuse bits_adv_top_width c++20 \
    "bits_adv_top_width.cpp:6:12: error [kernel-rejection]: $(defined past_top "$(count 64 'x << 64' 64 'unsigned long long')")"
refuse bits_adv_narrow_count c++20 \
    "bits_adv_narrow_count.cpp:6:12: error [kernel-rejection]: $(defined by_narrow "$(count '(int)k' 'x << (int)k')")"
refuse bits_adv_unsigned_count c++20 \
    "bits_adv_unsigned_count.cpp:7:12: error [kernel-rejection]: $(defined by_unsigned "$(count k 'x >> k')")"
refuse bits_adv_short_count c++20 \
    "bits_adv_short_count.cpp:7:12: error [kernel-rejection]: $(defined by_short "$(count '(int)k' 'x << (int)k')")"

# SPEC: ARITH-009, BOUNDARYEX-001
# The count is owed where the shift is evaluated: before the guards that
# follow it in `&&`, under a `||` that bounds it on one side only, and on the
# arm of `?:` the out-of-range count selects.
refuse bits_adv_guard_order c++20 \
    "bits_adv_guard_order.cpp:7:10: error [kernel-rejection]: $(defined guarded "$(count k 'x << k')")"
refuse bits_adv_guard_or c++20 \
    "bits_adv_guard_or.cpp:7:19: error [kernel-rejection]: $(defined guarded_or "$(count k 'x >> k')")"
refuse bits_adv_choice_swapped c++20 \
    "bits_adv_choice_swapped.cpp:6:36: error [kernel-rejection]: $(defined guarded_choice "$(count k 'x >> k')")"

# SPEC: ARITH-010, SPECEXPR-002
# A clause and an invariant that shift hold only where the shift is defined.
refuse bits_adv_clause_count c++20 \
    "bits_adv_clause_count.cpp:7:12: error [proof-failure]: verified function 'in_clause' does not satisfy its contract"
refuse bits_adv_invariant_count c++20 \
    "bits_adv_invariant_count.cpp:9:31: error [kernel-rejection]: loop invariant 'scan loop at line 8 invariant 2' does not hold on entry"

# SPEC: ARITH-011
# A pure body that shifts by its parameter is defined only under a condition
# on it, so it is no total definition.
refuse bits_adv_pure_count c++20 \
    "bits_adv_pure_count.cpp:9:24: $(unavailable through shifted_by)" \
    "its body evaluates an operation C++ defines only under a condition ($(count k 'x << k'))"

# SPEC: ARITH-005, CONSTRUCT-021, CONSTRUCT-033, CONSTRUCT-034, CONSTRUCT-035, EXPR-018
# Claims C++ does not compute: bits shifted out are gone, the top bit is not
# always clear, a mask of a negative value is not its remainder, a wider mask
# is not a low byte, the complement of -1 is not negative, and a doubled value
# below 256 can pass it.
refuse bits_adv_nested_wrap c++20 \
    "bits_adv_nested_wrap.cpp:7:12: error [kernel-rejection]: return path 'round_trip path 1' does not satisfy its contract"
refuse bits_adv_top_of c++20 \
    "bits_adv_top_of.cpp:6:12: error [kernel-rejection]: return path 'top_of path 1' does not satisfy its contract"
refuse bits_adv_negative_mask c++20 \
    "bits_adv_negative_mask.cpp:7:12: error [proof-failure]: verified function 'low_byte' does not satisfy its contract"
refuse bits_adv_refined_mask c++20 \
    "bits_adv_refined_mask.cpp:6:12: error [proof-failure]: verified function 'low_refined' does not satisfy its contract"
refuse bits_adv_not_signed c++20 \
    "bits_adv_not_signed.cpp:7:12: error [proof-failure]: verified function 'inverted' does not satisfy its contract"
refuse bits_adv_loop_doubles c++20 \
    "bits_adv_loop_doubles.cpp:7:5: error [kernel-rejection]: loop invariant 'loop_doubles loop at line 7 invariant 1' is not preserved by an iteration"

# SPEC: ARITH-013, EXPR-018
# A compound shift of a promoted type is converted back to that type, which a
# value with its top bit set does not survive.
refuse bits_adv_promoted_update c++20 \
    "bits_adv_promoted_update.cpp:8:12: error [kernel-rejection]: return path 'doubled path 1' does not satisfy its contract"
# So is `++` or `--` of one, which wraps an unsigned type and owes a signed
# one its range.
for standard in c++17 c++20; do
    refuse bits_adv_promoted_increment "$standard" \
        "bits_adv_promoted_increment.cpp:8:12: error [kernel-rejection]: return path 'next path 1' does not satisfy its contract"
    refuse bits_adv_promoted_decrement "$standard" \
        "bits_adv_promoted_decrement.cpp:7:12: error [kernel-rejection]: return path 'previous path 1' does not satisfy its contract"
    refuse bits_adv_promoted_postfix "$standard" \
        "bits_adv_promoted_postfix.cpp:8:12: error [kernel-rejection]: return path 'before path 1' does not satisfy its contract"
    refuse bits_adv_promoted_range "$standard" \
        "bits_adv_promoted_range.cpp:7:5: error [kernel-rejection]: an operation in verified function 'raised' is not shown to have defined behavior: unrepresentable conversion"
done

# SPEC: ARITH-013, ARITH-014
# The promoted type is `int` as the compiled target has it.
raised="bits_adv_promoted_int_width.cpp:7:5: error [kernel-rejection]: an operation in verified function 'raised' is not shown to have defined behavior"
for selected in "avr|signed overflow" "x86_64-linux-gnu|unrepresentable conversion"; do
    log="$run/int_width.${selected%%|*}.log"
    if "$CPPL" -std=c++20 "--target=${selected%%|*}" -c "$FIXTURES/bits_adv_promoted_int_width.cpp" \
        -o "$run/int_width.o" > "$log" 2>&1; then
        echo "an update past 'short' was accepted for ${selected%%|*}" >&2
        exit 1
    fi
    if ! grep -qF "$raised: ${selected#*|}" "$log"; then
        echo "an update past 'short' was not refused for ${selected%%|*} by: ${selected#*|}" >&2
        cat "$log" >&2
        exit 1
    fi
done

# ---- before C++20 -----------------------------------------------------------

# SPEC: DEFINEDBEHAVIOR-005, ARITH-008
# Undefined in C++17: a signed result past even the unsigned type, and a
# negative value shifted left, the promoted `short` included and -1, the
# operand just below the bound.
refuse bits_adv_signed_wide c++17 \
    "bits_adv_signed_wide.cpp:8:12: error [kernel-rejection]: $(defined past_wide "$(overflow 'x << 62' 'long long')")"
refuse bits_adv_char_high c++17 \
    "bits_adv_char_high.cpp:7:12: error [kernel-rejection]: $(defined char_high "$(overflow '(int)c << 25' int)")"
refuse bits_adv_short_left c++17 \
    "bits_adv_short_left.cpp:7:12: error [kernel-rejection]: $(defined short_doubled "$(negative '(int)s' '(int)s << 1')")"
refuse bits_adv_minus_one_left c++17 \
    "bits_adv_minus_one_left.cpp:8:12: error [kernel-rejection]: $(defined doubled "$(negative x 'x << 1')")"

# ---- from C++20 --------------------------------------------------------------

# SPEC: DEFINEDBEHAVIOR-005, ARITH-008, ARITH-014
# C++20 defines each of these: the reduced value of `1 << 63` and of
# `255 << 24`, and the arithmetic right shift of a negative value. Before
# C++20 each is undefined or implementation-defined, which the verifier owes
# as it owes a conversion (ARITH-008), so C++17 refuses them.
refuse bits_adv_signed_top c++17 \
    "bits_adv_signed_top.cpp:8:12: error [kernel-rejection]: $(defined to_top "$(overflow 'x << 63' 'long long')")"
refuse bits_adv_char_promoted c++17 \
    "bits_adv_char_promoted.cpp:8:12: error [kernel-rejection]: $(defined char_top "$(overflow '(int)c << 24' int)")"
refuse bits_adv_short_right c++17 \
    "bits_adv_short_right.cpp:7:12: error [kernel-rejection]: $(defined short_halved "$(negative '(int)s' '(int)s >> 1')")"
for standard in c++20 c++23 c++26; do
    admit bits_adv_signed_top "$standard"
    admit bits_adv_char_promoted "$standard"
    admit bits_adv_short_right "$standard"
done

# SPEC: ARITH-011
# `x << 3` on `unsigned` is defined unconditionally, which ARITH-011 permits
# as a pure body. A pure body is refused today for any operation that owes a
# condition at all, `x / 2u` included; admitting it is a change made here.
refuse bits_adv_pure_constant c++20 \
    "bits_adv_pure_constant.cpp:11:24: $(unavailable via_pure_shift times_eight_of)" \
    "its body evaluates an operation C++ defines only under a condition ($(count 3 'x << 3'))"

echo 'shifts and bitwise operators refused at every edge'
