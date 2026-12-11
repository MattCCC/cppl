#!/usr/bin/env bash
# What fold expressions and pack expansions cannot let through (SPEC.md 42;
# G.9; G.10 TEMPLATE-004).
#
# Each program here makes a claim one step past what C++ expands its fold or
# pack to, or folds past its type, and must be refused for that reason, at the
# specialization where the claim is false and with each element of an expanded
# pack named as C++26 indexes it. The accepted twins are in
# `fixtures/fold_expressions.cpp`, driven by `e2e/fold_expressions.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/fold-expressions.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" "-std=${STANDARD:-c++20}" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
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
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# SPEC: TEMPLATE-004, ARITH-006, DEFINEDBEHAVIOR-001
# A right fold's outer addition, which the bounds let leave `int`.
refuse fold_overflowing_sum \
    "fold_overflowing_sum.cpp:11:13: error [kernel-rejection]: an operation in verified function 'signed_total' is not shown to have defined behavior: signed overflow: 'values...[0] + (values...[1] + 0)' on the signed type 'int' is not shown to stay within 'int'" \
    "C++ leaves a signed addition undefined" \
    "fold_overflowing_sum.cpp:11:13: note: counterexample: the goal is false when values...[0] = 1, values...[1] = 2147483647"

# SPEC: TEMPLATE-001, TEMPLATE-004, ARITH-005, DEFINEDBEHAVIOR-004
# A left fold claimed to group to the right, an empty && fold claimed to be
# the empty || fold, a comma fold claimed to start from one, an expansion
# passing an element past the callee's precondition, the second element of a
# braced list claimed to be the first, a pack's length claimed for another
# specialization's, each shift of a fold owing its count, and a peeled pack
# claimed to be its first element.
refuse fold_false_claims \
    "fold_false_claims.cpp:19:19: error [kernel-rejection]: return path 'left_difference path 1' does not satisfy its contract" \
    "fold_false_claims.cpp:19:19: note: counterexample: the goal is false when values...[0] = 0, values...[1] = 0, values...[2] = 1" \
    "fold_false_claims.cpp:27:32: error [proof-failure]: verified function 'all_small' does not satisfy its contract" \
    "fold_false_claims.cpp:38:12: error [proof-failure]: verified function 'comma_total' does not satisfy its contract" \
    "fold_false_claims.cpp:38:12: note: counterexample: the goal is false when values...[0] = 0, values...[1] = 0" \
    "fold_false_claims.cpp:47:12: error [proof-failure]: call-site precondition for 'forwarded -> sum' is not proven" \
    "fold_false_claims.cpp:47:12: note: counterexample: the goal is false when values...[0] = 0, values...[1] = 2000" \
    "fold_false_claims.cpp:56:12: error [proof-failure]: verified function 'first_of' does not satisfy its contract" \
    "fold_false_claims.cpp:56:12: note: counterexample: the goal is false when first = 0, rest = 1" \
    "fold_false_claims.cpp:64:22: error [proof-failure]: verified function 'counted' does not satisfy its contract" \
    "fold_false_claims.cpp:64:22: note: counterexample: the goal is false when values...[0] = 0, values...[1] = 0, values...[2] = 0" \
    "fold_false_claims.cpp:73:13: error [kernel-rejection]: an operation in verified function 'shifted' is not shown to have defined behavior: invalid shift count: the count 'counts...[0]' of '1 << counts...[0]' is not shown to be at least 0 and less than 32, the width of 'unsigned int'" \
    "fold_false_claims.cpp:73:13: error [kernel-rejection]: an operation in verified function 'shifted' is not shown to have defined behavior: invalid shift count: the count 'counts...[1]' of '(1 << counts...[0]) << counts...[1]' is not shown to be at least 0 and less than 32, the width of 'unsigned int'" \
    "fold_false_claims.cpp:85:16: error [proof-failure]: verified function 'total' does not satisfy its contract" \
    "fold_false_claims.cpp:85:16: note: counterexample: the goal is false when first = 0, rest = 1"

# SPEC: TEMPLATE-004, COVERAGE-070
# A comma fold whose value is used yields its last operand.
refuse fold_comma_value \
    "fold_comma_value.cpp:11:14: error [proof-failure]: verified function 'running_total' does not satisfy its contract" \
    "fold_comma_value.cpp:11:14: note: counterexample: the goal is false when first = 0, rest...[0] = 0, rest...[1] = 1"

# SPEC: COVERAGE-070
# C++26 pack indexing is not modeled, and is refused by name.
STANDARD=c++2c refuse fold_pack_indexing \
    "fold_pack_indexing.cpp:7:19: error [unsupported-semantics]: verified function 'first_of' has a body this implementation cannot state as a value: 'PackIndexingExpr' is not modeled"

echo 'false fold and pack expansion claims refused'
