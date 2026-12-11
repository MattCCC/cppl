#!/usr/bin/env bash
# SPEC: VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004
#
# A local declared without an initializer handed to a callee that is not
# shown to assign it before any other use on every path by which it returns,
# attacked (SPEC.md VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004).
# `fixtures/negative/out_parameter_adv_refused.cpp` hands one to a callee
# that assigns it only in a loop that may run no times, one whose `goto`
# passes the assignment, one whose `switch` has no `default`, one whose
# unsafe block reads it first, one that breaks out of a loop before
# assigning it and one whose only assignment reads it: each call is refused.
# A local assigned only by calls in a loop that may run no times is refused
# where it is read after the loop. It writes no program and is described as
# proven nowhere. The counterparts are proven and run by
# `e2e/out_parameter_adversarial.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/out-parameter-adversarial.XXXXXX")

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

# unassigned <line:column> <function>: the call is not shown to assign 'r'.
unassigned() {
    echo "out_parameter_adv_refused.cpp:$1: error [kernel-rejection]: an operation in verified function '$2' is not shown to have defined behavior: local 'r', declared without an initializer, is handed by reference to a call that is not shown to assign it before reading it, and is not shown to have been assigned before the call"
}

for standard in c++17 c++20; do
    # SPEC: VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004
    # Each path by which a callee may return leaving the local unassigned, or
    # by which it reads the local first, refuses the call.
    refuse out_parameter_adv_refused "$standard" \
        "$(unassigned 34:13 use_loop)" \
        "$(unassigned 53:13 use_skipped)" \
        "$(unassigned 74:14 use_switched)" \
        "$(unassigned 91:12 use_peeked)" \
        "$(unassigned 113:11 use_broke)" \
        "$(unassigned 127:17 use_self)" \
        "out_parameter_adv_refused.cpp:150:12: error [kernel-rejection]: an operation in verified function 'use_loop_call' is not shown to have defined behavior: read of an uninitialized local: 'r', declared without an initializer, is not shown to have been assigned on every path that reaches this read"
done

echo 'locals handed to callees not shown to assign them are refused'
