#!/usr/bin/env bash
# SPEC: EXPR-007, 12.7, 12.8, LOOP-001
# What a branch on a verified call of `bool` result cannot let through: it
# learns exactly the callee's postcondition of the result it tests, so a claim
# that needs more of the callee, from a callee stating nothing, with the
# branches swapped, past a loop's exit, through a condition variable or a local
# holding the result, is not shown; an operand of `&&` or `||` that C++ does
# not evaluate on a route tells that route nothing; and the call owes its
# precondition where the condition makes it. The accepted counterpart is
# `fixtures/bool_call_conditions.cpp`, driven by `e2e/bool_call_conditions.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bool-call-conditions.XXXXXX")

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

for standard in c++17 c++20 c++23 c++26; do
    refuse bool_call_claims "$standard" \
        "bool_call_claims.cpp:46:12: error [kernel-rejection]: return path 'other_claim path 2' does not satisfy its contract" \
        "bool_call_claims.cpp:54:16: error [kernel-rejection]: return path 'unstated path 1' does not satisfy its contract" \
        "bool_call_claims.cpp:56:12: error [kernel-rejection]: return path 'unstated path 2' does not satisfy its contract" \
        "bool_call_claims.cpp:63:16: error [kernel-rejection]: return path 'swapped path 1' does not satisfy its contract" \
        "bool_call_claims.cpp:65:12: error [kernel-rejection]: return path 'swapped path 2' does not satisfy its contract" \
        "bool_call_claims.cpp:74:16: error [kernel-rejection]: return path 'unevaluated path 1' does not satisfy its contract" \
        "bool_call_claims.cpp:86:12: error [kernel-rejection]: return path 'short_circuit path 3' does not satisfy its contract" \
        "bool_call_claims.cpp:93:16: error [proof-failure]: return path 'declared path 1' does not satisfy its contract" \
        "bool_call_claims.cpp:105:12: error [proof-failure]: return path 'stored path 2' does not satisfy its contract" \
        "bool_call_claims.cpp:119:12: error [kernel-rejection]: return path 'counted path 1' does not satisfy its contract" \
        "bool_call_claims.cpp:126:9: error [kernel-rejection]: call-site precondition for 'parity -> even_below' is not proven"
    # The routes each claim holds on are proven; only the ones above are not.
    for proven in "other_claim path 1" "unevaluated path 2" "short_circuit path 1" "short_circuit path 2" \
        "declared path 2" "stored path 1"; do
        if grep -qF "'$proven' does not satisfy" "$run/bool_call_claims.log"; then
            echo "bool_call_claims refused $proven, which holds, in $standard" >&2
            exit 1
        fi
    done
done
echo 'branches on verified calls of bool result refused where the callees postconditions do not give the claim'
