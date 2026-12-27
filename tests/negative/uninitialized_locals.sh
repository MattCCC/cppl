#!/usr/bin/env bash
# What a local declared without an initializer cannot let through (SPEC.md
# DEFINEDBEHAVIOR-010, STORAGE-004): a read the kernel is not shown, on every
# path that evaluates it, to follow an assignment. The accepted twin is
# `fixtures/uninitialized_locals.cpp`, driven by `e2e/uninitialized_locals.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/uninitialized-locals.XXXXXX")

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
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

unassigned() {
    echo "error [kernel-rejection]: an operation in verified function '$1' is not shown to have defined behavior: read of an uninitialized local: '$2', declared without an initializer, is not shown to have been assigned on every path that reaches this read"
}

# SPEC: DEFINEDBEHAVIOR-010, STORAGE-004, COVERAGE-004
# Each read owes that the local was assigned on the paths that evaluate it, and
# none of these is shown: after a join one of whose arms did not assign, in an
# update, a pass by value, a pass by reference (the callee may read first), a
# read through a reference, a branch condition, and an operand `&&` evaluates
# where nothing assigned the local.
refuse uninit_unassigned_path "$(unassigned both_branches x)"
refuse discarded_address "$(unassigned after_address x)" "$(unassigned one_assignment x)"
refuse uninit_compound "$(unassigned updated x)"
refuse uninit_by_value "$(unassigned passed x)"
refuse uninit_by_reference "error [kernel-rejection]: an operation in verified function 'handed' is not shown to have defined behavior: local 'x', declared without an initializer, is handed by reference to a call that is not shown to assign it before reading it, and is not shown to have been assigned before the call"
refuse uninit_reference_read "$(unassigned bound x)"
refuse uninit_condition "$(unassigned chosen b)"
refuse uninit_short_circuit "$(unassigned guarded x)"
# An unsafe block that names the local leaves whether it was assigned unknown.
refuse uninit_unsafe_block "$(unassigned read_after x)"

# SPEC: DEFINEDBEHAVIOR-010, LOOP-002
# Across a loop the invariant is all that is known, and it states the local
# only by reading it where it was assigned: a loop that may run no iteration,
# an invariant that never says, and one that says it in a disjunct nothing
# selects leave the read after the loop unshown. An invariant that reads the
# local before anything assigned it fails on entry, and one an iteration that
# skips the assignment breaks is not preserved.
refuse uninit_after_loop "$(unassigned last_index last)"
refuse uninit_loop_may_skip "$(unassigned last_index last)"
refuse uninit_invariant_disjunct "$(unassigned last_index last)"
refuse uninit_invariant_entry \
    "uninit_invariant_entry.cpp:10:30: error [kernel-rejection]: loop invariant 'last_index loop at line 9 invariant 2' does not hold on entry"
refuse uninit_invariant_partial \
    "error [kernel-rejection]: loop invariant 'last_odd loop at line 9 invariant 1' is not preserved by an iteration"

# SPEC: DEFINEDBEHAVIOR-010, STORAGE-004
# A default-initialized struct or array leaves each scalar member and element
# indeterminate, and each is assigned on its own: a sibling member, a nested
# member, an element a variable index may select, one a write at another index
# did not select, one a loop left out, a std::array element, a copy that reads
# every member and a range-based for that copies every element.
refuse uninit_member "$(unassigned other p.b)"
refuse uninit_nested "$(unassigned inner o.inner.b)"
refuse uninit_element "$(unassigned selected 'a[?]')"
refuse uninit_element_write "$(unassigned crossed 'a[?]')"
refuse uninit_fill_short "$(unassigned filled 'a[?]')"
refuse uninit_standard_array "$(unassigned second 'a[1]')"
refuse uninit_struct_copy "$(unassigned copied p.b)"
refuse uninit_range_for "$(unassigned last 'a[?]')"
# A class whose constructor is not verified is refused where it is
# default-initialized: nothing says which members that constructor leaves.
refuse uninit_constructor \
    "uninit_constructor.cpp:10:19: error [unsupported-semantics]: verified function 'built' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'Built::Built'"

# SPEC: DEFINEDBEHAVIOR-010, REFINEOBL-002, REFINE-010
# No value enters a refined local at its declaration; each write owes the
# predicate.
refuse uninit_refined "error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'"

# SPEC: DEFINEDBEHAVIOR-010
# What a read sees is what its path wrote, so a wrong claim about it fails.
refuse uninit_wrong_value \
    "uninit_wrong_value.cpp:13:12: error [kernel-rejection]: return path 'both_branches path 2' does not satisfy its contract"
