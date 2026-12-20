#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-002, FLOAT-003
# Claims false of the floating value a form gives, and operations such a form
# performs whose undefined evaluations nothing rules out, are refused at their
# functions, and nothing is described as proven. The accepted counterpart is
# `fixtures/floating_forms.cpp`, driven by `e2e/floating_forms.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-forms.XXXXXX")
log="$run/forms.log"
fail() {
    echo "$1" >&2
    cat "$log" >&2
    exit 1
}
for standard in c++17 c++20 c++23 c++26; do
    if "$CPPL" "-std=$standard" -ffp-contract=off --cppl-trust-report "$FIXTURES/negative/floating_forms.cpp" \
        -o "$run/program" > "$log" 2>&1; then
        fail "floating_forms.cpp was accepted in $standard"
    fi
    [ ! -e "$run/program" ] || fail "a program was produced in $standard"
    # SPEC: EXCEPTCONCUR-008
    grep -Eq "error \[unsupported-semantics\]: verified function 'handled'.*reads its parameter 'thrown' of type 'double'.*EXCEPTCONCUR-008" "$log" ||
        fail "a verified handler read its double parameter in $standard"
    ! grep -qE 'PROVEN|C\+\+L Trust Report' "$log" || fail "something was described as proven in $standard"
    for name in omitted constants nonzero scaled braced held remembered; do
        grep -Eq "error \[(kernel-rejection|proof-failure)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" \
            "$log" || fail "'$name' was not refused for its false claim in $standard"
    done
    grep -q "an operation in verified function 'converted_back' is not shown to have defined behavior: unrepresentable floating conversion" "$log" ||
        fail "'converted_back' did not owe its conversion back in $standard"
    grep -q "an operation in verified function 'rounded_back' is not shown to have defined behavior: floating overflow or invalid operation" "$log" ||
        fail "'rounded_back' did not owe its conversion back in $standard"
done
echo 'claims false of a floating form refused, and the operations each performs owed'
