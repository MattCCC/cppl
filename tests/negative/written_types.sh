#!/usr/bin/env bash
# SPEC: EXPR-024, EXPR-025, EXPR-031, COVERAGE-005, COVERAGE-030, CONSTRUCT-064, CONSTRUCT-069, FAILCLOSED-004
#
# An expression that stands in a type, a qualifier or a template argument list
# is no operand of the construct that writes it. libclang lists it beside the
# operands, before them where the type stands before them, so a reader that
# takes the first expression it is shown takes `x` for the operand of
# `static_cast<decltype(x)>(y)`, for the value of `decltype(x)()` and for the
# object of `decltype(x)::b`. Each claim such a reader would prove is false
# where the program runs, and each is refused here where it is written: a
# value that is the type's zero, an object the cast does not designate, a
# member of another object, in every place a value can stand, in contracts,
# Laws, refinements and constructors. A construct that holds an expression and
# is not modeled, a type trait among them, is refused by name. The accepted
# half is `e2e/written_types.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/written-types.XXXXXX")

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
body="has a body this implementation cannot state as a value"

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: EXPR-024, EXPR-025, EXPR-031, COVERAGE-005, CONSTRUCT-064
    refuse written_types_claims \
        "45:37: error [proof-failure]: verified function 'converted' $contract" \
        "51:26: error [proof-failure]: verified function 'converted_by_an_alias' $contract" \
        "57:24: error [proof-failure]: verified function 'converted_functionally' $contract" \
        "66:14: error [kernel-rejection]: return path 'written_through path 1' $contract" \
        "75:14: error [kernel-rejection]: return path 'left_alone path 1' $contract" \
        "82:18: error [kernel-rejection]: return path 'constructed path 1' $contract" \
        "88:12: error [proof-failure]: verified function 'zero_of_a_name' $contract" \
        "94:12: error [proof-failure]: verified function 'zero_truth' $contract" \
        "100:12: error [proof-failure]: verified function 'lowest' $contract" \
        "107:12: error [proof-failure]: verified function 'zero_of_a_parameter' $contract" \
        "114:12: error [proof-failure]: verified function 'zero_of_a_literal' $contract" \
        "117:5: error [kernel-rejection]: law 'zero_is_the_name' is not proven" \
        "123:5: error [kernel-rejection]: law 'zero_beside_is_the_name' is not proven" \
        "129:12: error [proof-failure]: verified function 'initialized' $contract" \
        "136:12: error [proof-failure]: verified function 'initialized_by_a_list' $contract" \
        "144:12: error [proof-failure]: verified function 'assigned' $contract" \
        "150:12: error [proof-failure]: verified function 'passed' $contract" \
        "157:12: error [kernel-rejection]: return path 'added path 1' $contract" \
        "167:12: error [proof-failure]: return path 'chosen path 2' $contract" \
        "162:5: error [proof-failure]: verified function 'chosen' $contract" \
        "173:16: error [proof-failure]: return path 'selected path 1' $contract" \
        "171:5: error [proof-failure]: verified function 'selected' $contract" \
        "184:20: error [proof-failure]: return path 'switched path 2' $contract" \
        "178:5: error [proof-failure]: verified function 'switched' $contract" \
        "192:16: error [proof-failure]: verified function 'listed' $contract" \
        "199:12: error [proof-failure]: verified function 'listed_in_an_array' $contract" \
        "207:12: error [kernel-rejection]: return path 'indexed path 1' $contract" \
        "214:12: error [proof-failure]: verified function 'captured' $contract" \
        "220:12: error [proof-failure]: verified function 'refined' $contract" \
        "227:47: error [kernel-rejection]: return path 'Holder::Holder path 1' $contract" \
        "242:9: error [kernel-rejection]: return path 'Derived::of_this path 1' $contract" \
        "248:9: error [kernel-rejection]: return path 'Derived::called_on_this path 1' $contract" \
        "255:9: error [kernel-rejection]: return path 'Derived::bound_to_this path 1' $contract" \
        "262:6: error [kernel-rejection]: return path 'Derived::assign path 1' $contract" \
        "268:23: error [proof-failure]: verified function 'emptied' $contract" \
        "277:12: error [kernel-rejection]: return path 'accumulated path 1' $contract" \
        "283:12: error [proof-failure]: verified function 'zero_widened' $contract" \
        "290:12: error [proof-failure]: verified function 'zero_within_a_closure' $contract"

    # SPEC: EXPR-025, EXPR-031, COVERAGE-030, CONSTRUCT-069, FAILCLOSED-004
    refuse written_types_refused \
        "14:15: error [unsupported-semantics]: verified function 'trait' $body: '__is_integral(decltype(x))' at line 17 is not modeled" \
        "22:14: error [unsupported-semantics]: law 'trait_is_the_name' cannot be given formal meaning: '__is_integral(decltype(x))' at line 22 is not modeled" \
        "25:24: error [unsupported-semantics]: verified function 'offset' $body: '__builtin_offsetof(Row, cells[x])' at line 29 is not modeled" \
        "32:14: error [unsupported-semantics]: verified function 'line' $body: '__builtin_LINE()' at line 35 is not modeled" \
        "39:14: error [unsupported-semantics]: verified function 'bound' $body: reference 'r' must bind a tracked local object; this reference binding is not modeled" \
        "53:15: error [unsupported-semantics]: verified function 'observed' $body: a typeid at line 56: the std::type_info object it yields"
done
echo 'every expression in a type taken for an operand was refused'
