#!/usr/bin/env bash
# What a braced list returned, assigned or naming its members cannot let
# through (C++ [dcl.init.list], [dcl.init.aggr]): a claim about members it
# initializes in another order, a member it leaves out, an element read before
# a later one's effect, a refined member's predicate not owed where the value
# enters it, a bit-field not owed that it holds the value stored into it, and a
# designator C++ does not have. The accepted twin is
# `fixtures/braced_values.cpp`, driven by `e2e/braced_values.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/braced.XXXXXX")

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

body() {
    echo "error [unsupported-semantics]: verified function '$1' has a body this implementation cannot state as a value: $2"
}
path() {
    echo "return path '$1 path 1' does not satisfy its contract"
}
store() {
    echo "braced_bit_field.cpp:$1: error [kernel-rejection]: an operation in verified function"
}
contract() {
    echo "error [proof-failure]: verified function '$1' does not satisfy its contract"
}
refined="braced_refined.cpp:17:13: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'"
assigned="braced_refined.cpp:25:10: error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'"
order="is initialized by a list naming its members out of their declaration order, or one twice, which C++ does not have"

for standard in c++17 c++20; do
    # SPEC: VERIFIED-022
    # A returned list's members are the ones it initializes, in order.
    refuse braced_returned "$standard" "$(path returned_swapped)" "$(path returned_left_out)"
    # SPEC: REFINEOBL-002
    # A refined member owes its predicate where a returned or assigned list's
    # value enters it.
    refuse braced_refined "$standard" "$refined" "$assigned"
    # SPEC: VERIFIED-022, EXPR-002
    # An assigned list is formed whole, element by element, before the
    # assignment writes a member.
    refuse braced_assigned "$standard" "$(contract swapped_late)" "$(contract read_late)"
    # A list naming its members leaves the others at zero and evaluates its
    # elements in order.
    refuse braced_designated "$standard" "$(contract gap_filled)" "$(path named_late)"
    # A designator C++ does not have is refused by name.
    refuse braced_designators "$standard" \
        "$(body reordered "'return value' of type 'Pair' $order")" \
        "$(body twice "'return value' of type 'Pair' $order")" \
        "$(body nested "'return value' of type 'Quad' is initialized by a list with a designator that names an element or a member of a member, which C++ does not have")" \
        "$(body mixed "'return value' of type 'Pair' is initialized by a list mixing named and positional elements, which C++ does not have")" \
        "$(body indexed "local 'a' of type 'unsigned int[2]' is initialized by a list naming elements of an array, which C++ does not have")"
    # A scalar's list is its zero or its one element.
    refuse braced_scalar "$standard" "$(contract zeroed)" "$(contract element)" "$(contract left_out)"
    # SPEC: ARITH-008, DECLCOVER-011
    # A bit-field a list initializes, returned, assigned or named, owes that
    # it holds the value.
    refuse braced_bit_field "$standard" "$(store 10:5)" "$(store 18:5)" "$(store 26:10)"
done

echo 'braced lists returned, assigned or naming their members that claim another value, owe no refinement, or name members C++ does not let them name are refused'
