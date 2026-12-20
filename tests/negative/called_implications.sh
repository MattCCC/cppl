#!/usr/bin/env bash
# SPEC: CALL-001, CONTRACT-002, PROOF-002
# What a callee's implications cannot let through: a callee that gives one of
# its eight leftover lanes the value of another group, a caller bounding the
# group of eight by one less than the callee concludes, and a caller bounding
# a lane by its value for one mode where the callee concludes another for the
# rest; a mode rule taking the wrong multiples, a callee moving a lane of four
# to the group of seven, and a caller bounding the group of four by one less.
# Each is refused in every standard. The accepted counterparts are in
# `fixtures/called_implications.cpp`, driven by `e2e/called_implications.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/called-implications.XXXXXX")
cases_begin "$run/cases"

refuse() {
    local name="$1" standard="$2"
    shift 2
    local base="$run/$name.$standard"
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$base" > "$base.log" 2>&1 || status=$?
    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard" >&2
        cat "$base.log" >&2
        exit 1
    fi
    if [ -e "$base" ]; then
        echo "a program was produced for $name in $standard" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$base.log"; then
        echo "$name was described as proven in $standard" >&2
        cat "$base.log" >&2
        exit 1
    fi
    if [ "$(grep -c ': error ' "$base.log")" -ne "$#" ]; then
        echo "$name was refused for other reasons than the stated ones in $standard" >&2
        cat "$base.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$base.log"; then
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$base.log" >&2
            exit 1
        fi
    done
}

for standard in c++17 c++20 c++23 c++26; do
    case_run refuse called_implications_claims "$standard" \
        "called_implications_claims.cpp:44:20: error [kernel-rejection]: return path 'track_moved path 4' does not satisfy its contract" \
        "called_implications_claims.cpp:75:12: error [kernel-rejection]: return path 'admits_short path 6' does not satisfy its contract" \
        "called_implications_claims.cpp:93:12: error [kernel-rejection]: return path 'admits_any_mode path 6' does not satisfy its contract" \
        "called_implications_claims.cpp:137:49: error [kernel-rejection]: return path 'marked_wrong path 2' does not satisfy its contract" \
        "called_implications_claims.cpp:161:20: error [kernel-rejection]: return path 'width_moved path 6' does not satisfy its contract" \
        "called_implications_claims.cpp:188:12: error [kernel-rejection]: return path 'accepts_narrow path 6' does not satisfy its contract"
done
cases_end
