#!/usr/bin/env bash
# SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-015, DECLCOVER-016, BIND-003
#
# Clang gives one USR to declarations it does not tell apart by name: two
# overloads that differ in an `enable_if` attribute or in a requires-clause,
# the specializations of one template for two closure types, and for two local
# classes of one name. A reader that takes the USR for the declaration proves
# one of each pair and lets it stand for both: the second body is never
# checked, and a call that runs the one that is not verified is proven by the
# contract of the one that is. Each claim here is false where the program
# runs, and each is refused where it is written: the second body by its own
# contract, the call by the function it runs. A unit that declares one of two
# such overloads another unit defines, with the contract of the other, is
# refused by the symbol its call is linked to. The accepted half is
# `e2e/declaration_names.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
PROVIDER="$2/declaration_names_provider.cpp"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/declaration-names.XXXXXX")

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
    # SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-015, DECLCOVER-016
    refuse declaration_names_claims \
        "31:14: error [unsupported-semantics]: verified function 'lowest' $impure: 'low'" \
        "18:12: error [proof-failure]: verified function 'sign' $contract" \
        "55:12: error [proof-failure]: verified function 'last' $contract" \
        "62:12: error [proof-failure]: verified function 'value' $contract" \
        "69:16: error [proof-failure]: verified function 'Holder::get' $contract"
done
for standard in c++20 c++23 c++26; do
    # SPEC: TEMPLATE-003, DECLCOVER-015, DECLCOVER-016
    refuse declaration_names_constrained \
        "23:14: error [unsupported-semantics]: verified function 'tagged' $impure: 'Box::tag'"
done

# SPEC: TEMPLATE-003, BIND-003 -- this unit sees one declaration under the USR,
# so the record it finds by that name is the one of the other overload, which
# is bound to another symbol than the call is linked to.
cd "$run"
for standard in c++17 c++23; do
    "$CPPL" "-std=$standard" -c "$PROVIDER" -o provider.o --cppl-emit-interface=provider.cppli
    status=0
    "$CPPL" "-std=$standard" -c "$FIXTURES/declaration_names_client.cpp" -o client.o \
        --cppl-import-interface=provider.cppli --cppl-trust-report > client.log 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e client.o ]; then
        echo "a call was proven by the record of another overload in $standard" >&2
        cat client.log >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" client.log; then
        echo "declaration_names_client was described as proven in $standard" >&2
        cat client.log >&2
        exit 1
    fi
    bound="declaration_names_client\.cpp:9:14: error \[verification-interface\]: 'provider\.cppli' binds the contract of 'sign' to the symbol '_?_Z4signUa9enable_ifIXgtfL0p_Li0EEEi', and a call from this translation unit is linked to '_?_Z4signUa9enable_ifIXlefL0p_Li0EEEi'\$"
    unproven="declaration_names_client.cpp:15:12: error [unsupported-semantics]: verified function 'other' cannot be stated to the formal core: its callee 'sign' has no established contract"
    if ! grep -qE "$bound" client.log || ! grep -qF "$unproven" client.log ||
        [ "$(grep -c ': error \[' client.log)" -ne 2 ]; then
        echo "declaration_names_client did not fail for the stated reasons in $standard" >&2
        cat client.log >&2
        exit 1
    fi
done
echo 'no declaration stood for another of its USR'
