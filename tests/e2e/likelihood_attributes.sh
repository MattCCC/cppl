#!/usr/bin/env bash
# SPEC: DECLCOVER-021, STMT-003
#
# Statements and labels marked `[[likely]]` or `[[unlikely]]`
# (`fixtures/likelihood_attributes.cpp`) are verified as the statements and
# labels they mark. In each standard every contract is proven with nothing
# unresolved or partial, the claims rest on no trusted assumption, and the
# program prints what it computes. The refused twins are in
# `negative/likelihood_attributes.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/likelihood_attributes.XXXXXX")

expected='5 4 6 6 3 2 7'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/likelihood_attributes.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
    for line in 'Function contracts proven: +4' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "likelihood_attributes ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'likelihood_attributes (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi
done
