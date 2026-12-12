#!/usr/bin/env bash
# What a call that writes what it is handed, in a condition, cannot let
# through (SPEC.md EXPR-002, VERIFIED-019, VERIFIED-021).
#
# `condition_calls_false_claims` makes, for each caller of
# `fixtures/condition_calls.cpp` (driven by `e2e/condition_calls.sh`), one
# claim that ignores what the call its `if` condition is wrote, and each is
# refused at its own return. `condition_calls_refusals` puts such a call, one
# function each, where it is still refused by name: beside another such call
# in one comparison, which C++ does not sequence, inside an arithmetic
# expression, under a conversion that changes the value it returns, as an
# operand of `&&` and of `||`, as a loop's condition, and as the condition of
# a `?:`. Every error is pinned: a unit refused for more reasons than its cases
# state is refused for a reason no case checks.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/condition_calls.XXXXXX")" && pwd)

refuse() {
    local name="$1"
    shift
    local status=0
    (cd "$FIXTURES" && "$CPPL" -std=c++20 --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -ne 1 ]; then
        echo "$name ended with status $status, not a refusal" >&2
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
    local diagnostic errors=0
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
        case "$diagnostic" in
        *'error ['*) errors=$((errors + 1)) ;;
        esac
    done
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne "$errors" ]; then
        echo "$name was refused for more reasons than its cases state" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# SPEC: EXPR-002, VERIFIED-019, VERIFIED-021
# A span claimed out of order, a spent budget claimed kept, a budget claimed
# kept after the first of two calls spent it, a second call claimed run after
# the first succeeded, and a counter claimed not bumped.
refuse condition_calls_false_claims \
    "condition_calls_false_claims.cpp:52:16: error [kernel-rejection]: return path 'span_of path 2' does not satisfy its contract" \
    "condition_calls_false_claims.cpp:64:16: error [kernel-rejection]: return path 'spend_or_keep path 1' does not satisfy its contract" \
    "condition_calls_false_claims.cpp:78:20: error [kernel-rejection]: return path 'bumped path 1' does not satisfy its contract"

# SPEC: EXPR-002, VERIFIED-021
refuse condition_calls_refusals \
    "condition_calls_refusals.cpp:32:15: error [unsupported-semantics]: verified function 'both' has a body this implementation cannot state as a value: a mutating call requires a sequenced statement, initializer or assignment" \
    "condition_calls_refusals.cpp:45:14: error [unsupported-semantics]: verified function 'bumped_sum' has a body this implementation cannot state as a value: a mutating call requires a sequenced statement, initializer or assignment" \
    "condition_calls_refusals.cpp:57:14: error [unsupported-semantics]: verified function 'nonzero' has a body this implementation cannot state as a value: a mutating call requires a sequenced statement, initializer or assignment" \
    "condition_calls_refusals.cpp:69:14: error [unsupported-semantics]: verified function 'spend_twice' has a body this implementation cannot state as a value: a mutating call requires a sequenced statement, initializer or assignment" \
    "condition_calls_refusals.cpp:81:14: error [unsupported-semantics]: verified function 'spend_either' has a body this implementation cannot state as a value: a mutating call requires a sequenced statement, initializer or assignment" \
    "condition_calls_refusals.cpp:94:14: error [unsupported-semantics]: verified function 'drained' has a body this implementation cannot state as a value: a mutating call requires a sequenced statement, initializer or assignment" \
    "condition_calls_refusals.cpp:108:14: error [unsupported-semantics]: verified function 'chosen' has a body this implementation cannot state as a value: a mutating call requires a sequenced statement, initializer or assignment"

echo 'calls that write in a condition are refused unless they are the whole if condition, and false claims are rejected'
