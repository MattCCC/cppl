#!/usr/bin/env bash
# SPEC: CONSTRUCT-112, COVERAGE-009
# What a structured binding cannot let through (C++ [dcl.struct.bind]): a
# claim that a write through a name of a copy reaches the original, or one
# through a name of a reference does not, or that a name is another member or
# element than the one its position selects. A nested member named through
# a reference keeps the original place and its initialization state. A store through a
# name bound to a bit-field owes that its width holds the value (the rest of
# that in `negative/bit_field_bindings.sh`). The accepted twin is
# `fixtures/structured_bindings.cpp`, driven by `e2e/structured_bindings.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/structured-bindings.XXXXXX")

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
refused() {
    echo "structured binding '$1' is not modeled: $2"
}

printf '%s\n' 'struct Point { unsigned x; unsigned y; };
struct Line { Point from; Point to; };
verified unsigned wrong_endpoint(Line l) ensures (result == l.from.x) {
    const auto& [from, to] = l;
    const auto& [x, y] = to;
    return x;
}
verified unsigned stale(Line l) ensures (result == l.from.x) {
    auto& [from, to] = l;
    auto& [x, y] = from;
    x = 5u;
    return l.from.x;
}
verified unsigned unassigned() ensures (true) {
    Line l;
    auto& [from, to] = l;
    auto& [x, y] = from;
    l.to.y = 1u;
    return y;
}' > "$run/parts.cpp"

for standard in c++17 c++20 c++23 c++26; do
    FIXTURES="$run" refuse parts "$standard" \
        "error [proof-failure]: verified function 'wrong_endpoint' does not satisfy its contract" \
        "error [proof-failure]: verified function 'stale' does not satisfy its contract" \
        "error [kernel-rejection]: an operation in verified function 'unassigned' is not shown to have defined behavior: read of an uninitialized local: 'l.from.y'"
    # A name is the member or element its position selects, of the copy or of
    # the original: a claim about any other storage is false.
    refuse structured_bindings_copy_reaches "$standard" "error [proof-failure]: verified function 'copy_kept' does not satisfy its contract"
    refuse structured_bindings_alias_kept "$standard" "error [proof-failure]: verified function 'alias_written' does not satisfy its contract"
    refuse structured_bindings_order "$standard" "error [proof-failure]: verified function 'second_of' does not satisfy its contract"
    refuse structured_bindings_element_order "$standard" "error [proof-failure]: verified function 'second_element' does not satisfy its contract"
    # A name bound to a bit-field of the copy designates that bit-field, and a
    # store through it owes that the width holds the value.
    refuse structured_bindings_bit_field "$standard" "structured_bindings_bit_field.cpp:16:5: error [kernel-rejection]: an operation in verified function 'low_bits' is not shown to have defined behavior: unrepresentable bit-field store: 'x' of type 'unsigned int' is not shown to be a value of the unsigned 4-bit bit-field it is stored into"
    # An object a verified constructor builds holds what its postcondition
    # states, and no more.
    refuse structured_bindings_constructed "$standard" "error [kernel-rejection]: return path 'made_sum path 1' does not satisfy its contract"

    # Only a class of the program's own, a built-in array, a pair, a tuple or a
    # std::array is modeled. A record member of a by-value decomposition
    # would need separate storage for the copy.
    refuse structured_bindings_library_class "$standard" "$(body first_of "$(refused '[a, b]' "a class a library declares may be decomposed through its tuple-like interface, whose 'get' is not modeled")")"
    refuse structured_bindings_tuple_size "$standard" "$(body first_name "$(refused '[d, e]' "this program specializes 'std::tuple_size', so a class may be decomposed through its tuple-like interface, whose 'get' is not modeled")")"
    refuse structured_bindings_base "$standard" "$(body inherited "$(refused '[a]' 'a class with a base is not decomposed')")"
    refuse structured_bindings_nested_object "$standard" "$(body tail_of "structured binding 'inner' names a member or element this implementation does not track as one modeled value, such as an object of its own or one in storage it does not track, so the binding is not modeled")"
    refuse structured_bindings_static "$standard" "$(body kept "$(refused '[a, b]' 'it does not have automatic storage')")"
    refuse structured_bindings_pointer "$standard" "$(body through "$(refused '[a, b]' 'a reference is decomposed only where it names a local or a member or element of one this body tracks')")"
    refuse structured_bindings_range_for "$standard" "$(body firsts 'a range-based for whose loop variable is a structured binding is not modeled')"

    # A read of a name beside a side effect C++ does not order against it, or
    # orders only indeterminately, is refused, since the name is not a
    # variable the ordering walk keys.
    unordered="structured binding 'c' is named in an expression with a side effect inside it, which this implementation does not order against a read or write of the name; write the side effect as a statement of its own (SPEC.md EXPR-002)"
    refuse structured_bindings_unsequenced "$standard" "$(body sum "$unordered")"
    refuse structured_bindings_call_unordered "$standard" "$(body sum "$unordered")"
done
