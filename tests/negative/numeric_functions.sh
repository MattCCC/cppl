#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-003, STDOBL-043, ARITH-010
# Claims past what the models of the numeric library functions state, and calls
# whose precondition is not shown, are refused at their functions, and nothing is
# described as proven. The accepted counterpart is
# `fixtures/numeric_functions.cpp`, driven by `e2e/numeric_functions.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/numeric-functions.XXXXXX")
log="$run/numeric.log"
fail() {
    echo "$1" >&2
    cat "$log" >&2
    exit 1
}
for standard in c++17 c++20 c++23 c++26; do
    if "$CPPL" "-std=$standard" -ffp-contract=off --cppl-trust-report "$FIXTURES/negative/numeric_functions.cpp" \
        -o "$run/program" > "$log" 2>&1; then
        fail "numeric_functions.cpp was accepted in $standard"
    fi
    [ ! -e "$run/program" ] || fail "a program was produced in $standard"
    ! grep -qE 'PROVEN|C\+\+L Trust Report' "$log" || fail "something was described as proven in $standard"
    for name in size kept positive; do
        grep -Eq "error \[(kernel-rejection|proof-failure)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" \
            "$log" || fail "'$name' was not refused for its false claim in $standard"
    done
    for call in 'steps -> std::abs' 'larger -> std::max' 'limited -> std::clamp' 'reversed -> std::clamp'; do
        grep -q "call-site precondition for '$call' is not proven" "$log" ||
            fail "'$call' did not owe its precondition in $standard"
    done
    grep -q "the precondition of verified function 'magnitude_in_a_clause' is not modeled by this implementation: 'std::abs' of an integer owes that its type holds the result where it is evaluated, which a contract clause is not" "$log" ||
        fail "an integer's magnitude was taken in a contract clause in $standard"
    grep -q "the precondition of verified function 'greatest_in_a_clause' is not modeled by this implementation: 'std::max' of floating values owes that none is a NaN where it is evaluated, which a contract clause is not" "$log" ||
        fail "the greatest of floating values was taken in a contract clause in $standard"
    grep -q "an operation in verified function 'doubled' is not shown to have defined behavior: floating overflow" "$log" ||
        fail "'doubled' did not owe its range in $standard"
    grep -q "verified function 'own_classification' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'mine::isnan'" "$log" ||
        fail "a classification of the program's own was not refused as an unverified call in $standard"
done
echo 'claims past the models of the numeric library functions and calls outside their preconditions refused'
