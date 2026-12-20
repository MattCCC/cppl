#!/usr/bin/env bash
# SPEC: ARITH-008, DECLCOVER-007
# What an enumeration's values cannot let through: an integer cast to an
# unscoped enumeration without a fixed underlying type owes that its value is
# one of the enumeration's, above and below them; a value of one is any of
# them, including those no enumerator names, and converts to `bool` as itself;
# a fixed underlying type reduces, and a signed one owes that the value fits;
# and a cast to an enumeration whose values
# are not computed is refused by name. The accepted counterpart is
# `fixtures/unscoped_enumerations.cpp`, driven by `e2e/unscoped_enumerations.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unscoped-enumerations.XXXXXX")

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
    refuse unscoped_enumeration_claims "$standard" \
        "unscoped_enumeration_claims.cpp:19:12: error [kernel-rejection]: an operation in verified function 'past_the_values' is not shown to have defined behavior: unrepresentable enumeration value: 'code' of type 'int' is not shown to be a value of 'Phase', whose values are 0 to 3" \
        "unscoped_enumeration_claims.cpp:19:12: note: counterexample: the goal is false when code = 4" \
        "unscoped_enumeration_claims.cpp:26:12: error [kernel-rejection]: an operation in verified function 'below_the_values' is not shown to have defined behavior: unrepresentable enumeration value: 'difference' of type 'int' is not shown to be a value of 'Balance', whose values are -2 to 1" \
        "unscoped_enumeration_claims.cpp:26:12: note: counterexample: the goal is false when difference = -3" \
        "unscoped_enumeration_claims.cpp:32:12: error [proof-failure]: verified function 'named_only' does not satisfy its contract" \
        "unscoped_enumeration_claims.cpp:32:12: note: counterexample: the goal is false when phase = 3" \
        "unscoped_enumeration_claims.cpp:38:12: error [proof-failure]: verified function 'never_idle' does not satisfy its contract" \
        "unscoped_enumeration_claims.cpp:45:12: error [proof-failure]: verified function 'kept' does not satisfy its contract" \
        "unscoped_enumeration_claims.cpp:45:12: note: counterexample: the goal is false when raw = 300" \
        "unscoped_enumeration_claims.cpp:52:12: error [kernel-rejection]: an operation in verified function 'small' is not shown to have defined behavior: unrepresentable conversion: 'raw' of type 'int' is not shown to be a value of 'Small', to which it is cast" \
        "unscoped_enumeration_claims.cpp:52:12: note: counterexample: the goal is false when raw = 200"
    refuse unscoped_enumerations_unmodeled "$standard" \
        "unscoped_enumerations_unmodeled.cpp:10:15: error [unsupported-semantics]: verified function 'only_zero' has a body this implementation cannot state as a value: a cast to 'Zero' is not modeled: every enumerator of it is 0, and C++17 gives such an enumeration the value 0 alone, which no integer type this implementation models holds alone" \
        "unscoped_enumerations_unmodeled.cpp:17:17: error [unsupported-semantics]: verified function 'marked' has a body this implementation cannot state as a value: a cast to 'Marked' is not modeled: whether its underlying type is fixed, which decides its values, is not read from its declaration"
done
echo 'enumeration conversions refused where a value is not one of the enumeration or its values are not computed'
