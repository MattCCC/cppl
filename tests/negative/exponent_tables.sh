#!/usr/bin/env bash
# SPEC: VERIFIED-008, LOOP-002, CASE-015
# What a table over an exponent cannot let through: at 18 the quotient taken by
# 10^17, so ten to the eighteenth gives 10, not 1. Carried from an equal
# unknown, the claim is refused with its counterexample; built by a loop whose
# invariant states the true table, its return path is refused. Each in every
# mode. The accepted counterpart is `fixtures/exponent_tables.cpp`, driven by
# `e2e/exponent_tables.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exponent-tables.XXXXXX")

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

claims=exponent_tables_claims.cpp
for standard in c++17 c++20 c++23 c++26; do
    refuse exponent_tables_claims "$standard" \
        "$claims:54:12: error [proof-failure]: verified function 'carried_one_off' does not satisfy its contract" \
        "$claims:54:12: note: counterexample: the goal is false when exponent = 18, step = 18, power = 1000000000000000000" \
        "$claims:68:12: error [kernel-rejection]: return path 'power_of_ten_one_off path 1' does not satisfy its contract"
done
echo 'a table over an exponent one entry off refused, in every mode'
