#!/usr/bin/env bash
# Exceptional control flow in verified bodies (SPEC.md 33, EXCEPT-001,
# EXCEPTCONCUR-002, Annex K; RFC 0031 MSP-019, MSP-020, MSP-022, MSP-055).
# Whether a call may end by an exception is read from what C++ declares of
# everything it runs: a verified function whose every standard-library
# operation is declared not to throw is shown not to end by one, and may be
# called while a local whose destructor the body runs is alive. In every
# supported standard each contract is proven with nothing unresolved, and the
# program runs as written. The refused twins are in
# `negative/exceptional_flow.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exceptional_flow.XXXXXX")

for standard in c++17 c++20 c++23; do
    # SPEC: EXCEPT-001, EXCEPTCONCUR-002, CLASS-005
    "$CPPL" "-std=$standard" "$FIXTURES/nonthrowing_library_callee.cpp" -o "$run/library_$standard" \
        --cppl-trust-report > "$run/library_$standard.report"
    for line in 'Function contracts proven: +5' 'Call preconditions proven: +2' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/library_$standard.report"; then
            echo "nonthrowing_library_callee ($standard) does not report '$line'" >&2
            cat "$run/library_$standard.report" >&2
            exit 1
        fi
    done
    for claim in Lock::~Lock counted emptied guarded_count guarded_clear; do
        grep -q "contract of $claim (" "$run/library_$standard.report"
    done
    output=$("$run/library_$standard")
    if [ "$output" != "3 0" ]; then
        echo "nonthrowing_library_callee ($standard) printed '$output'" >&2
        exit 1
    fi
done
