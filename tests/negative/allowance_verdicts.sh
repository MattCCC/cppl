#!/usr/bin/env bash
# SPEC: VERIFIED-008, CASE-015
# What a verdict against an allowance cannot let through: a difference exactly
# at the allowance found past it, and the least difference int64 holds, whose
# size it does not hold, given the difference. Each is refused on the one path
# where its claim is false, and nowhere else, in every mode. The accepted
# counterpart is `fixtures/allowance_verdicts.cpp`, driven by
# `e2e/allowance_verdicts.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/allowance-verdicts.XXXXXX")

refuse() {
    local name="$1" standard="$2" errors="$3"
    shift 3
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
    if [ "$(grep -c ': error ' "$run/$name.log")" -ne "$errors" ]; then
        echo "$name was refused on other paths too in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

claims=allowance_verdicts_claims.cpp
for standard in c++17 c++20 c++23 c++26; do
    refuse allowance_verdicts_claims "$standard" 2 \
        "$claims:39:12: error [kernel-rejection]: return path 'compare_below path 2' does not satisfy its contract" \
        "$claims:60:12: error [kernel-rejection]: return path 'compare_least path 3' does not satisfy its contract"
done
echo 'a verdict off at the allowance and the least difference claimed as the difference refused, in every mode'
