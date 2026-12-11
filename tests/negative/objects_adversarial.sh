#!/usr/bin/env bash
# SPEC: CONTRACT-011, CONTRACT-012, CLASS-005, CLASS-015, REFINEOBL-002, REFINE-055, CONSTRUCT-044
#
# Objects, attacked (SPEC.md CLASS-005, REFINEOBL-002, CONTRACT-011,
# CLASS-015, CONSTRUCT-044). Each program in `fixtures/negative/objects_adv_*`
# claims what holds only if a destructor were skipped at an exit of its block
# or run at an exit of an inner loop or switch, if a write by some route --
# a const initializer, a call, an unsafe pointer, a returned assignment, a
# reference binding, a member reference, an init-statement, an increment, a
# conversion, a call operator, a subscript, a constructor -- left an object
# whose type refines the whole unowed, if a refined record's default member
# initializers or a designated list escaped its refinement, if mem-initializers
# ran in the order written or a bit-field held more than its width, if a base
# handed beside a write could not be that write's storage, or if a three-way
# comparison converted narrow operands to unsigned. Each is refused with its
# exact diagnostics, writes no program and is never described as proven; a
# local a backward `goto` destroys and a call that may throw while a
# destructor is pending are refused by name. The true claims of the same
# constructions are proven and run by `e2e/objects_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objects-adversarial.XXXXXX")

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

# destroyed <fixture> <line:column> <function>: the destructor run at that
# local's exit is not shown to be handed what its precondition needs.
destroyed() {
    echo "$1.cpp:$2: error [kernel-rejection]: call-site precondition for '$3 -> Lock::~Lock' is not proven"
}

# owed <fixture> <line:column> <type>: the refinement is not shown of the value
# the initialization or update at that position leaves.
owed() {
    echo "$1.cpp:$2: error [kernel-rejection]: this value is not shown to satisfy refinement type '$3'"
}

# stored <fixture> <line:column> <function>: a bit-field store not shown to fit.
stored() {
    echo "$1.cpp:$2: error [kernel-rejection]: an operation in verified function '$3' is not shown to have defined behavior: unrepresentable bit-field store"
}

for standard in c++17 c++20; do
    # SPEC: CONTRACT-012, CLASS-005, STMT-008
    # A destructor runs at every exit of its block -- a `break` out of a block
    # nested in a loop body, the end of a switch body holding the declaration
    # without braces of its own, a do-while's `continue`, a `return` from a
    # switch inside a loop -- and an inner loop's `continue` or `break`, or a
    # switch's `break`, leaves the lock alive to the end of its own block.
    refuse objects_adv_destructor_exits "$standard" \
        "$(destroyed objects_adv_destructor_exits 29:17 nested_break)" \
        "$(destroyed objects_adv_destructor_exits 44:13 switch_body)" \
        "$(destroyed objects_adv_destructor_exits 54:14 case_body)" \
        "$(destroyed objects_adv_destructor_exits 70:13 do_continue)" \
        "$(destroyed objects_adv_destructor_exits 88:17 switch_in_loop)" \
        "$(destroyed objects_adv_destructor_exits 107:14 inner_continue)" \
        "$(destroyed objects_adv_destructor_exits 131:14 inner_break)" \
        "$(destroyed objects_adv_destructor_exits 148:14 switch_break)" \
        "$(destroyed objects_adv_destructor_exits 169:14 inner_block_continue)"

    # SPEC: CONTRACT-012, CLASS-005, UNSAFE-004, CONSTRUCT-112
    # The destructor is handed what a const initializer, a call through a
    # reference, an unsafe pointer, a returned assignment and a reference
    # binding left; a local a backward `goto` destroys and a call that may throw
    # while a destructor is pending are refused by name.
    refuse objects_adv_destructor_writes "$standard" \
        "$(destroyed objects_adv_destructor_writes 30:5 constant)" \
        "$(destroyed objects_adv_destructor_writes 38:5 called)" \
        "$(destroyed objects_adv_destructor_writes 49:5 unsafe_written)" \
        "$(destroyed objects_adv_destructor_writes 56:5 returned_write)" \
        "$(destroyed objects_adv_destructor_writes 65:5 bound_alias)" \
        "objects_adv_destructor_writes.cpp:68:19: error [unsupported-semantics]: verified function 'backward' has a body this implementation cannot state as a value: a 'goto' to 'again', a label before it, forms a loop that states no invariant, which is not modeled" \
        "objects_adv_destructor_writes.cpp:82:19: error [unsupported-semantics]: verified function 'pushed' has a body this implementation cannot state as a value: it calls 'std::vector::push_back' at line 86 while local 'lock' is alive, and that call is not shown not to end by an exception"

    # SPEC: REFINEOBL-002, REFINE-055, UNSAFE-004, CONSTRUCT-063, CONSTRUCT-061, CONSTRUCT-056
    # Every route that updates an object whose type refines the whole owes its
    # refinement, and so does a record returned whole or handed on.
    refuse objects_adv_refined_writes "$standard" \
        "$(owed objects_adv_refined_writes 42:12 Ordered)" \
        "$(owed objects_adv_refined_writes 55:5 Ordered)" \
        "$(owed objects_adv_refined_writes 64:9 Ordered)" \
        "$(owed objects_adv_refined_writes 75:10 Ordered)" \
        "$(owed objects_adv_refined_writes 87:20 Ordered)" \
        "$(owed objects_adv_refined_writes 138:5 Few)" \
        "$(owed objects_adv_refined_writes 147:5 Few)" \
        "$(owed objects_adv_refined_writes 156:5 Few)" \
        "$(owed objects_adv_refined_writes 180:14 Interval)" \
        "$(owed objects_adv_refined_writes 201:5 Sorted)" \
        "$(owed objects_adv_refined_writes 211:5 Chain)" \
        "objects_adv_refined_writes.cpp:220:5: error [kernel-rejection]: return path 'make path 1' does not satisfy its contract" \
        "objects_adv_refined_writes.cpp:227:5: error [kernel-rejection]: return path 'make_list path 1' does not satisfy its contract" \
        "objects_adv_refined_writes.cpp:240:12: error [proof-failure]: call-site precondition for 'handed -> held' is not proven" \
        "objects_adv_refined_writes.cpp:247:18: error [proof-failure]: this value is not shown to satisfy refinement type 'Ordered'"

    # SPEC: REFINEOBL-002, REFINEOBL-007, REFINE-055
    # A refined record's own default member initializers owe its refinement
    # where they run; a member function whose reference parameter may be its
    # own member owes it of the write through that parameter, and its caller
    # of what the call may leave.
    refuse objects_adv_refined_defaults "$standard" \
        "$(owed objects_adv_refined_defaults 30:18 WrongOrdered)" \
        "$(owed objects_adv_refined_defaults 37:12 WrongOrdered)" \
        "$(owed objects_adv_refined_defaults 44:12 WrongOrdered)" \
        "$(owed objects_adv_refined_defaults 64:9 Ordered)" \
        "objects_adv_refined_defaults.cpp:65:6: error [kernel-rejection]: return path 'Holder::set path 1' does not satisfy its contract" \
        "objects_adv_refined_defaults.cpp:79:5: error [proof-failure]: this value is not shown to satisfy refinement type 'Ordered'" \
        "objects_adv_refined_defaults.cpp:80:12: error [proof-failure]: call-site precondition for 'self_alias -> Holder::gap' is not proven"

    # SPEC: CONTRACT-011, CLASS-004, DEFINEDBEHAVIOR-010, DECLCOVER-011
    # A braced mem-initializer reading a later member reads it uninitialized;
    # a bit-field, of integer or enumeration type, holds only its width's
    # values, however its mem-initializer is written.
    refuse objects_adv_initializers "$standard" \
        "objects_adv_initializers.cpp:19:52: error [kernel-rejection]: an operation in verified function 'Later::Later' is not shown to have defined behavior: read of a member before it is initialized: 'this->to.x' is not shown to have been assigned on every path that reaches this read" \
        "$(stored objects_adv_initializers 34:48 Direct::Direct)" \
        "$(stored objects_adv_initializers 44:50 Member::Member)" \
        "$(stored objects_adv_initializers 53:33 Braced::Braced)" \
        "$(stored objects_adv_initializers 66:5 stored_sign)"

    # SPEC: CLASS-015, CONSTRUCT-148
    # A base handed beside a reference the callee writes may be that storage.
    refuse objects_adv_base_alias "$standard" \
        "objects_adv_base_alias.cpp:23:2: error [kernel-rejection]: return path 'add_into path 1' does not satisfy its contract" \
        "objects_adv_base_alias.cpp:25:19: error [unsupported-semantics]: verified function 'into_base' has a body this implementation cannot state as a value: 'add_into' reads 't' as its base 'Pair', and a write the call makes may reach it; the post-state of a base subobject is not modeled (SPEC.md CLASS-015)"
done

for standard in c++20 c++23; do
    # SPEC: CONSTRUCT-044, ARITH-006, ARITH-003
    # Narrow operands of a three-way comparison are promoted to `int`, not
    # converted to unsigned.
    refuse objects_adv_three_way "$standard" \
        "objects_adv_three_way.cpp:19:12: error [proof-failure]: verified function 'short_order' does not satisfy its contract" \
        "objects_adv_three_way.cpp:26:12: error [kernel-rejection]: return path 'bit_order path 1' does not satisfy its contract" \
        "objects_adv_three_way.cpp:35:12: error [proof-failure]: verified function 'enum_order' does not satisfy its contract" \
        "objects_adv_three_way.cpp:42:12: error [proof-failure]: verified function 'char_order' does not satisfy its contract"

    # SPEC: REFINEOBL-002, REFINE-055, CONTRACT-011
    # A designated list leaves every member it does not name to its default
    # member initializer or its zero.
    refuse objects_adv_designated "$standard" \
        "$(owed objects_adv_designated 30:12 WrongOrdered)" \
        "objects_adv_designated.cpp:44:72: error [kernel-rejection]: return path 'Designated::Designated path 1' does not satisfy its contract"
done

echo 'objects whose destructors, refinements, initializers, bit-fields, bases or comparisons a claim misreads are refused'
