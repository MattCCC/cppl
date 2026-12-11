#!/usr/bin/env bash
# What a local declared without an initializer cannot let through (SPEC.md
# DEFINEDBEHAVIOR-010). A read on a path that has not assigned it is of an
# indeterminate value; so is one a callee or a reference could make where the
# path does not follow it; and a refined type's predicate is never established
# for it. The accepted twin is `fixtures/uninitialized_locals.cpp`, driven by
# `e2e/uninitialized_locals.sh`.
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
    echo "error [unsupported-semantics]: verified function '$1' has a body this implementation cannot state as a value: local '$2' is read before any assignment to it on this path, so its value is indeterminate (SPEC.md DEFINEDBEHAVIOR-010)"
}

# SPEC: DEFINEDBEHAVIOR-010
# A read after a join one of whose paths did not assign.
refuse uninit_unassigned_path "$(unassigned both_branches x)"
# An update reads before it writes.
refuse uninit_compound "$(unassigned updated x)"
# Passing by value reads.
refuse uninit_by_value "$(unassigned passed x)"
# A loop that may run no iteration: the path that skips it never assigned.
refuse uninit_after_loop "$(unassigned last_index last)"
# A callee handed it by reference may read it first.
refuse uninit_by_reference \
    "local 'x' is handed by reference to 'set_one' before any assignment to it on this path, so the callee could read an indeterminate value"
# A reference bound to it is a second name the path would have to follow.
refuse uninit_reference_binding "reference 'r' binds local 'x' before any assignment to it on this path"
# A pointer to it could be read anywhere.
refuse uninit_address_taken \
    "local 'x' is declared without an initializer and its address is taken or an unsafe block may reach it"

# SPEC: DEFINEDBEHAVIOR-010, REFINEOBL-002
# Declaring a refined local without a value must never stand in for the proof
# that its predicate holds.
refuse uninit_refined \
    "local 's' is declared without an initializer, so its refined type's predicate is never established for the value it holds"

# SPEC: DEFINEDBEHAVIOR-010
# What a read sees is what its path wrote, so a wrong claim about it fails.
refuse uninit_wrong_value \
    "uninit_wrong_value.cpp:14:12: error [kernel-rejection]: return path 'both_branches path 2' does not satisfy its contract"
