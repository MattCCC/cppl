#!/usr/bin/env bash
# SPEC: VERIFIED-008, CASE-015
# A C++L construct written inside a macro a backslash continues over several
# lines cannot slip past verification: the program is verified as
# preprocessed, where the macro stands expanded where it is used. A false
# clause spelled by such a macro, and a whole verified function with a false
# contract defined by one, are each refused with a counterexample, in every
# mode (`fixtures/negative/continued_macro_claims.cpp`).
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/continued-macro-claims.XXXXXX")

claims=continued_macro_claims.cpp
for standard in c++17 c++20 c++23 c++26; do
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$claims" -o "$run/program" > "$run/log" 2>&1 || status=$?
    if [ "$status" -eq 0 ]; then
        echo "the claims were accepted in $standard" >&2
        cat "$run/log" >&2
        exit 1
    fi
    if [ -e "$run/program" ]; then
        echo "a program was produced in $standard" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/log"; then
        echo "the claims were described as proven in $standard" >&2
        cat "$run/log" >&2
        exit 1
    fi
    for diagnostic in \
        "$claims:12:12: error [proof-failure]: verified function 'one' does not satisfy its contract" \
        "$claims:12:12: note: counterexample: the goal is false" \
        "error [kernel-rejection]: return path 'doubled path 1' does not satisfy its contract" \
        "note: counterexample: the goal is false when value = 1"; do
        if ! grep -qF -- "$diagnostic" "$run/log"; then
            echo "the claims were not refused for the stated reason in $standard: $diagnostic" >&2
            cat "$run/log" >&2
            exit 1
        fi
    done
done
echo 'claims written inside continued macros refused where they expand, in every mode'
