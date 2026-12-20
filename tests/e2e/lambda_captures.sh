#!/usr/bin/env bash
# SPEC: CONSTRUCT-078, EXPR-029, 12.9
#
# References declared by init-captures, copies of `*this` and packs captured by
# called lambdas (`fixtures/lambda_captures.cpp`). In each standard every
# contract is proven with nothing unresolved and the program computes what its
# contracts state; a pack captured by an init-capture is C++20's. The refused
# half is in `negative/lambdas.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/lambda_captures.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    proven=15
    if [ "$standard" = c++17 ]; then
        proven=13
    fi
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_captures.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
    for line in "Function contracts proven: +$proven" '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "lambda_captures ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    "$run/program"
done
