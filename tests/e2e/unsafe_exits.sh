#!/usr/bin/env bash
# SPEC: UNSAFE-003, UNSAFE-005, CORRECT-003, COVERAGE-040, EDGECASE-089
# Control leaving an unsafe block by a `return`, a `goto`, or a `break` or
# `continue` of an enclosing loop or switch (TRUST.md TCB-UNSAFE-003).
#
# Each exit is a path of its own from the block's end state, and every contract
# of `fixtures/unsafe_exits.cpp` holds on it as well as on the way through: each
# is proven, for partial correctness only and relying on unsafe code, in every
# standard, and the program runs every exit at least once. The claims an exit
# does not support are refused in `negative/unsafe_boundary.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unsafe_exits.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/unsafe_exits.$standard"
    report="$run/unsafe_exits.$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/unsafe_exits.cpp" -o "$binary" --cppl-trust-report > "$report" 2>&1

    for expected in '^Function contracts proven: +9$' '^  partial correctness only: +9$' \
        '^Unresolved obligations: +0$'; do
        if ! grep -Eq "$expected" "$report"; then
            echo "the trust report for $standard does not state: $expected" >&2
            cat "$report" >&2
            exit 1
        fi
    done

    # switched breaks once and returns 1 once, jumped jumps once and resets
    # once, stopped leaves its loop at once, kept runs its loop to the end,
    # and within_range and paired return from inside their blocks.
    output=$("$binary")
    if [ "$output" != "0 1 4 0 5 1 8 7 6 7 21" ]; then
        echo "unexpected output in $standard: $output" >&2
        exit 1
    fi
done

echo 'every exit from an unsafe block meets the contract on its own path'
