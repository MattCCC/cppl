#!/usr/bin/env bash
# Init-statements in the heads of `switch` and range-based `for` (SPEC.md
# STMT-002, STMT-003, STMT-005, LOOP-004, CLASS-020).
#
# libclang lists none of them among a statement's parts, so the analysis writes
# each as the statement C++ defines it to be. Each claim of
# `fixtures/head_initializers.cpp`, made as if the statement were dropped, run
# after the condition, hid no name or left its object undestroyed, is refused
# where it is written, with no other error; a body the analysis cannot delimit
# is refused by name; and none may be described as proven. The accepted half is
# driven by `e2e/head_initializers.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/head_initializers.XXXXXX")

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
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
    local errors
    errors=$(grep -c ': error \[' "$run/$name.log" || true)
    if [ "$errors" -ne "$#" ]; then
        echo "$name reported $errors errors, not the $# stated" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# SPEC: STMT-002, STMT-003, STMT-005, LOOP-004, CLASS-020
claims=head_initializers_claims.cpp
unmet="does not satisfy its contract"
refuse head_initializers_claims \
    "$claims:37:5: error [kernel-rejection]: return path 'dropped path 2' $unmet" \
    "$claims:49:13: error [kernel-rejection]: return path 'late path 2' $unmet" \
    "$claims:59:13: error [kernel-rejection]: return path 'hidden path 1' $unmet" \
    "$claims:66:18: error [kernel-rejection]: call-site precondition for 'left_open -> Gate::~Gate' is not proven" \
    "$claims:84:5: error [kernel-rejection]: return path 'dropped_from_range path 1' $unmet" \
    "$claims:91:5: error [kernel-rejection]: loop invariant 'past_the_limit loop at line 91 invariant 1' is not preserved by an iteration"

# SPEC: STMT-003, STMT-005, LOOP-004
refused=head_initializers_refused.cpp
body="has a body this implementation cannot state as a value"
refuse head_initializers_refused \
    "$refused:8:19: error [unsupported-semantics]: verified function 'labeled' $body: a 'switch' statement with an init-statement is modeled only where its body is a block" \
    "$refused:17:19: error [unsupported-semantics]: verified function 'selected' $body: a range-based for with an initialization statement before its loop variable is modeled only where its body is a block or a simple statement"
