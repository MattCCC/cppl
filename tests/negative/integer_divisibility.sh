#!/usr/bin/env bash
# SPEC: ARITH-002, ARITH-007, CASE-015
# What rounding rows over the integers cannot let through: a multiple of 4
# need not be one of 400, a multiple of 400 need not be one of 32, a number
# the rule `by 4 and not by 100, or by 400` holds of need not be divisible by
# 8, and label 9 has size 30, not 31. Without its `% 10 == 0` guard a loop
# dividing by ten loses a nonzero value, a guard one past `(cap - digit) / 10`
# lets `value * 10 + digit` overflow, and an invariant that does not say where
# the loop starts leaves the first value unknown. Each claim is refused for
# its reason, in every mode, with the counterexample where the search finds
# one. The accepted counterpart is `fixtures/integer_divisibility.cpp`, driven
# by `e2e/integer_divisibility.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/integer-divisibility.XXXXXX")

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

claims=integer_divisibility_claims.cpp
overflow="is not shown to have defined behavior: signed overflow:"
for standard in c++17 c++20 c++23 c++26; do
    refuse integer_divisibility_claims "$standard" \
        "$claims:17:12: error [kernel-rejection]: return path 'remainder_by_400 path 1' does not satisfy its contract" \
        "$claims:17:12: note: counterexample: the goal is false when n = 4" \
        "$claims:24:12: error [kernel-rejection]: return path 'remainder_by_32 path 1' does not satisfy its contract" \
        "$claims:24:12: note: counterexample: the goal is false when n = 400" \
        "$claims:36:12: error [kernel-rejection]: return path 'rule_implies_by_8 path 1' does not satisfy its contract" \
        "$claims:36:12: note: counterexample: the goal is false when n = 4" \
        "$claims:47:16: error [proof-failure]: return path 'label_nine_size path 3' does not satisfy its contract" \
        "$claims:47:16: note: counterexample: the goal is false when k = 9" \
        "$claims:62:5: error [kernel-rejection]: loop invariant 'strip_tens_unguarded loop at line 62 invariant 1' is not preserved by an iteration" \
        "$claims:89:17: error [kernel-rejection]: an operation in verified function 'accumulate_past' $overflow 'value#6 * (" \
        "$claims:80:5: error [kernel-rejection]: loop invariant 'accumulate_past loop at line 80 invariant 1' is not preserved by an iteration" \
        "$claims:108:17: error [kernel-rejection]: an operation in verified function 'accumulate_unstarted' $overflow 'value#6 * (" \
        "$claims:100:5: error [kernel-rejection]: loop invariant 'accumulate_unstarted loop at line 100 invariant 1' is not preserved by an iteration"
done
echo 'claims one step past what the integers establish refused, each for its reason'
