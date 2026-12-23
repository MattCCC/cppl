#!/usr/bin/env bash
# SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-027
#
# libclang reports an integral template argument as its value without its
# type, and a class as its spelling, so two specializations of one template
# can carry one list of arguments: `width<2>` and `width<'\2'>`, and `value`
# for two local classes named `S`. A reader that pairs a specialization with
# the contract instantiated for that list checks one specialization against
# the contract of another. An explicit specialization the program does not
# mark `verified` was taken for an instantiation of the verified template in
# that way, checked against the contract instantiated for the `int` of the
# same value and counted as proven, and a verified caller was proven by it.
# It is an ordinary function, and a call to it from verified code is refused
# as a call to any other, whether an expression names it or only the body of
# an instantiation does. A contract true of one of two such specializations
# and false of the other is refused for that one and no other. The accepted
# half is `e2e/specialization_arguments.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/specialization-arguments.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name in $standard" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF "$name.cpp:$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
    local errors
    errors=$(grep -c ': error \[' "$run/$name.log" || true)
    if [ "$errors" -ne "$#" ]; then
        echo "$name reported $errors errors in $standard, not the $# stated" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

contract="does not satisfy its contract"
impure="has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments"

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: TEMPLATE-003, DECLCOVER-027
    refuse specialization_arguments_claims \
        "21:24: error [unsupported-semantics]: verified function 'narrow' $impure: 'width'"
    # SPEC: TEMPLATE-003, DECLCOVER-027
    refuse specialization_arguments_instantiated \
        "22:24: error [unsupported-semantics]: verified function 'through' $impure: 'width'"
    # SPEC: TEMPLATE-001, TEMPLATE-003
    refuse specialization_arguments_types \
        "12:12: error [proof-failure]: verified function 'size' $contract" \
        "19:15: error [proof-failure]: verified function 'value' $contract"
done
echo 'no specialization stood for another of its template arguments'
