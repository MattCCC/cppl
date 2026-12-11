#!/usr/bin/env bash
# What a side effect inside an expression cannot let through (SPEC.md
# EXPR-002, EXPR-015, EXPR-020): a write C++ does not sequence with another
# access to the same storage, which is undefined behavior or an order the
# program does not fix; an effect C++ evaluates only on some paths; a result
# used as an object; a write through a pointer; and every obligation the
# effect owes where it stands. The accepted twin is
# `fixtures/nested_effects.cpp`, driven by `e2e/nested_effects.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nested-effects.XXXXXX")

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
unsequenced="a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)"
conditional="a side effect in an operand C++ evaluates only on some paths, the right operand of '&&' or '||' or an arm of '?:', is not modeled; write it as a statement of its own (SPEC.md EXPR-015)"

# SPEC: EXPR-002
# A write and another access to the same storage that C++ does not sequence:
# a read beside an increment, two writes, an alias through a reference, two
# arguments, a read beside a comma, and a member beside a reference parameter
# that may name it. C++17 sequences an assignment's right operand before its
# left, so `a[i] = i++` and `x = x++` are defined from C++17 and undefined in
# C++14, where they are refused; from C++17 a claim that reads the operands in
# another order is false.
for standard in c++14 c++17 c++20; do
    refuse effect_unsequenced_read "$standard" "$(body read_beside "$unsequenced")"
done
refuse effect_unsequenced_index c++14 "$(body index_beside "$unsequenced")"
refuse effect_self_assignment c++14 "$(body self_assigned "$unsequenced")"
for standard in c++17 c++20; do
    refuse effect_ordered_index "$standard" "return path 'left_first path 1' does not satisfy its contract"
    refuse effect_ordered_value "$standard" "return path 'value_after path 1' does not satisfy its contract"
    refuse effect_ordered_self "$standard" "error [proof-failure]: verified function 'incremented_self' does not satisfy its contract"
    refuse effect_unsequenced_index "$standard" "return path 'index_beside path 1' does not satisfy its contract"
    refuse effect_self_assignment "$standard" "error [proof-failure]: verified function 'self_assigned' does not satisfy its contract"
done
# A condition variable holds the value its initializer yields, read after the
# initializer's effect.
for standard in c++14 c++17 c++20; do
    refuse effect_switch_variable "$standard" "return path 'switch_after path 1' does not satisfy its contract" \
        "return path 'switch_after path 2' does not satisfy its contract"
    refuse effect_if_variable "$standard" "return path 'if_after path 1' does not satisfy its contract"
done
refuse effect_two_writes c++20 "$(body written_twice "$unsequenced")"
refuse effect_reference_alias c++20 "$(body through_alias "$unsequenced")"
refuse effect_loop_unsequenced c++20 "$(body unsequenced_condition "$unsequenced")"

# SPEC: EDGECASE-039
# Arguments are unsequenced with each other, so no proof may rest on one order.
refuse effect_argument_alias c++20 "$(body arguments "$unsequenced")"

# SPEC: EDGECASE-040, EDGECASE-041
# A braced list evaluates its elements in order: a claim that the second reads
# `x` before the first's increment, or that the first reads it after the
# second's, is false. What one element holds is not ordered by the list, a
# parenthesized aggregate initialization is not taken to order its elements,
# an object element before a later effect is not read where it stands, and a
# list built from its elements where it stands, not from the values read
# before the later effect, is refused.
refuse effect_braced_list c++20 "error [proof-failure]: verified function 'listed' does not satisfy its contract"
refuse effect_list_before c++20 "error [proof-failure]: verified function 'listed_after' does not satisfy its contract"
refuse effect_list_unsequenced c++20 "$(body within "$unsequenced")"
refuse effect_paren_list c++20 "$(body parenthesized "$unsequenced")"
refuse effect_list_object c++20 "$(body held "an element of a braced list evaluated before a later element's side effect, of a type other than an integer, 'bool' or an enumeration, is not modeled")"
refuse effect_list_returned c++20 "return path 'made path 1' does not satisfy its contract"
refuse effect_comma_beside c++20 "$(body beside_comma "$unsequenced")"
# A call in a comma's operand writes what it is handed where the call
# returns, unsequenced with a read beside the comma; so is a call beside
# another that may reach what it writes, and a call that may write through a
# view storage no argument names.
refuse effect_comma_call c++20 "$(body comma_then_read "$unsequenced")" "$(body discard_then_read "$unsequenced")" \
    "$(body read_then_discard "$unsequenced")" \
    "$(body reach_alias "a side effect inside this expression writes storage that a call, a pointer, a view or a reference in the same expression may also reach, in an order C++ does not fix; write it as a statement of its own (SPEC.md EXPR-002)")" \
    "$(body through_view "a call inside this expression may write, through a pointer, a view or unsafe code, storage no argument of it names, while the expression evaluates something else unsequenced with that call; write the call as a statement of its own (SPEC.md EXPR-002)")"
refuse effect_member_alias c++20 "$(body Counter::reset_beside "$unsequenced")"

# A write of storage a call in the same expression may reach, here a
# container's element beside its own subscript.
refuse effect_call_reaches c++20 "$(body element_beside_call "a side effect inside this expression writes storage that a call, a pointer, a view or a reference in the same expression may also reach, in an order C++ does not fix; write it as a statement of its own (SPEC.md EXPR-002)")"

# A `do` loop's condition, evaluated where each iteration ends, and a
# `switch`'s, evaluated once before any comparison, are held to the same rule.
refuse effect_do_unsequenced c++20 "$(body do_unsequenced "$unsequenced")"
refuse effect_switch_unsequenced c++20 "$(body switch_unsequenced "$unsequenced")"

# SPEC: EXPR-015
# An effect evaluated only where `&&` or `?:` selects it.
refuse effect_short_circuit c++20 "$(body short_circuit "$conditional")"
refuse effect_conditional_arm c++20 "$(body arm "$conditional")"

# SPEC: EXPR-002
# The result used as an object, and a write through a pointer.
refuse effect_object_use c++20 "$(body reassigned "the result of an assignment or an increment inside an expression is used as an object, not read as a value, which is not modeled; write it as a statement of its own")"
refuse effect_through_pointer c++20 "$(body through_pointer "a side effect inside an expression that writes through a pointer is not modeled; write it as a statement of its own")"

# SPEC: EXPR-020
# The values the effects yield: `x++` the value before, a comma its right
# operand after the left's effects. A contract claiming otherwise is false.
refuse effect_wrong_postfix c++20 "error [proof-failure]: verified function 'claims_after' does not satisfy its contract"
refuse effect_wrong_comma c++20 "error [proof-failure]: verified function 'claims_before' does not satisfy its contract"
refuse effect_loop_wrong c++20 "return path 'counts_one_more path 1' does not satisfy its contract"
refuse effect_do_condition c++20 "return path 'do_condition path 1' does not satisfy its contract"
refuse effect_switch_wrong c++20 "return path 'compares_after path 1' does not satisfy its contract"

# SPEC: EXPR-002, DEFINEDBEHAVIOR-010
# What the effect owes where it stands: no overflow, an assigned operand, and
# an index in bounds.
refuse effect_overflow c++20 "error [kernel-rejection]: an operation in verified function 'incremented' is not shown to have defined behavior: signed overflow: 'x#0 + 1' on the signed type 'int' is not shown to stay within 'int'"
refuse effect_uninitialized c++20 "error [kernel-rejection]: an operation in verified function 'unassigned_increment' is not shown to have defined behavior: read of an uninitialized local: 'x', declared without an initializer"
refuse effect_element_bound c++20 "error [kernel-rejection]: law 'unbounded element index' is not proven"

echo 'side effects inside expressions that C++ does not sequence, or whose claims are false, are refused'
