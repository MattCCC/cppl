#!/usr/bin/env bash
# What a `goto` cannot let through (SPEC.md C.11, COVERAGE-040, EDGECASE-089):
# a fact used after a label that holds on only some of the paths reaching it,
# a loop a backward `goto` forms with no invariant, a jump into the middle of a
# statement, a jump past a declaration into its scope, and a claim about a
# loop left early as if it ran to its end. The accepted twin is
# `fixtures/goto.cpp`, driven by `e2e/goto_statements.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/goto.XXXXXX")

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

for standard in c++17 c++20; do
    # SPEC: EDGECASE-089, VERIFIED-022
    # Only what holds on every path into a label holds after it.
    refuse goto_join_fact "$standard" "return path 'joined path 1' does not satisfy its contract"
    refuse goto_loop_exit "$standard" "return path 'leaves_early path 1' does not satisfy its contract"
    # A labelled expression statement runs on every path into it, and a label
    # after a return starts a path of its own.
    refuse goto_label_expression "$standard" "return path 'labelled_once path 1' does not satisfy its contract" \
        "return path 'labelled_once path 2' does not satisfy its contract"
    refuse goto_after_return "$standard" "return path 'always_one path 1' does not satisfy its contract"

    # SPEC: COVERAGE-040
    # Jumps that are not a way forward through an enclosing statement list.
    refuse goto_backward "$standard" "$(body again "a 'goto' to 'top', a label before it, forms a loop that states no invariant, which is not modeled; write the loop as a 'while' or 'for' with its invariant")"
    refuse goto_into_block "$standard" "$(body inside "a 'goto' to 'middle', a label inside another statement rather than in a statement list enclosing the 'goto', is not modeled")"
    refuse goto_past_declaration "$standard" "$(body past "a 'goto' to 'done' that jumps past a declaration into its scope is not modeled")"
done
