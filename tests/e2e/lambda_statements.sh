#!/usr/bin/env bash
# SPEC: CONSTRUCT-078, EXPR-029, LOOP-005, TERMINATION-004
#
# Loops and `switch` statements in the bodies of called lambdas
# (`fixtures/lambda_statements.cpp`). In each standard every contract is proven
# with nothing unresolved, every loop with its measure, and the program computes
# what its contracts state. The refused half is in `negative/lambdas.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/lambda_statements.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/lambda_statements.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
    for line in 'Function contracts proven: +9' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "lambda_statements ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    "$run/program"
done
