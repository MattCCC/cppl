#!/usr/bin/env bash
# SPEC: EXPR-002, EXPR-019, EXPR-020, VERIFIED-032, VERIFIED-040, STORAGE-010
# SPEC: REFINE-010, ARITH-001, CXXTYPE-007
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/sequenced-calls.XXXXXX")

refuse() {
    local standard="$1" status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/sequenced_calls.cpp" \
        -o "$run/$standard" > "$run/log" 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ -e "$run/$standard" ] || grep -Eq 'PROVEN|C\+\+L Trust Report' "$run/log"; then
        cat "$run/log" >&2
        exit 1
    fi
}

require_error() {
    if ! grep -Fq "$1" "$run/log"; then
        echo "Missing diagnostic $1" >&2
        cat "$run/log" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    refuse "$standard"
    for function in stale discarded overlap compound braced unbounded dispatched; do
        require_error "error [kernel-rejection]: return path '$function path 1' does not satisfy its contract"
    done
    require_error "error [kernel-rejection]: law 'indexed element index' is not proven"
    require_error "error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'"
    require_error "error [kernel-rejection]: call-site precondition for 'missing -> precondition' is not proven"
    require_error "error [kernel-rejection]: call-site precondition for 'consecutive -> only_zero' is not proven"
    # SPEC: TERMINATION-008. The first component decreases even at n == 1.
    # At the next head, n == 0 makes the second component leave @N.
    require_error "error [kernel-rejection]: loop measure 'drain loop at line "
    require_error "error [kernel-rejection]: an operation in verified function 'unchecked_entry measure definedness' is not shown to have defined behavior"
    require_error "error [kernel-rejection]: this value is not shown to satisfy refinement type '@N'"
done

refuse c++14
require_error "verified function 'indexed' has a body this implementation cannot state as a value: a writing call on the right of an assignment requires C++17 assignment ordering"
