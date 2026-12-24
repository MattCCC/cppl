#!/usr/bin/env bash
# Init-statements in the heads of `switch` statements (SPEC.md STMT-002,
# STMT-003, CLASS-020) and of range-based `for` statements (STDMODEL-019).
#
# libclang lists none of them among a statement's parts. The analysis writes each
# as the statement C++ defines it to be. Each claim of
# `fixtures/head_initializers.cpp`, made as if the statement were dropped, run
# after the condition, hid no name or left its object undestroyed, is refused
# where it is written, with no other error; a body the analysis cannot delimit is
# refused by name, in an unsafe block too; and none may be described as proven. The accepted half is driven by `e2e/head_initializers.sh`.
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

# SPEC: STMT-002, STMT-003, CLASS-020
claims=head_initializers_claims.cpp
unmet="does not satisfy its contract"
refuse head_initializers_claims \
    "$claims:41:5: error [kernel-rejection]: return path 'dropped path 2' $unmet" \
    "$claims:53:13: error [kernel-rejection]: return path 'late path 2' $unmet" \
    "$claims:63:13: error [kernel-rejection]: return path 'hidden path 1' $unmet" \
    "$claims:70:18: error [kernel-rejection]: call-site precondition for 'left_open -> Gate::~Gate' is not proven" \
    "$claims:90:5: error [kernel-rejection]: return path 'before_a_loop path 1' $unmet" \
    "$claims:102:12: error [kernel-rejection]: return path 'in_an_unsafe_block path 1' $unmet"

# SPEC: STMT-003, STMT-005, STDMODEL-019
refused=head_initializers_refused.cpp
body="has a body this implementation cannot state as a value"
refuse head_initializers_refused \
    "$refused:8:19: error [unsupported-semantics]: verified function 'labeled' $body: a 'switch' statement with an init-statement is modeled only where its body is a block" \
    "$refused:17:19: error [unsupported-semantics]: verified function 'selected' $body: a range-based for with an initialization statement before its loop variable is modeled only where its body is a block" \
    "$refused:29:19: error [unsupported-semantics]: verified function 'in_an_unsafe_block' $body: control leaves the unsafe block at" \
    "$refused:43:19: error [unsupported-semantics]: verified function 'selected_in_an_unsafe_block' $body: control leaves the unsafe block at"
for statement in "a range-based for" "a switch"; do
    if ! grep -qF "through $statement with an init-statement whose body is no block, which is not modeled" \
        "$run/head_initializers_refused.log"; then
        echo "$statement in an unsafe block was not refused for its init-statement" >&2
        exit 1
    fi
done
