#!/usr/bin/env bash
# What a braced list handed to a call cannot let through (C++
# [dcl.init.list], [over.ics.list], SPEC.md EXPR-002, EXPR-015,
# REFINEOBL-002): a temporary an rvalue reference lets the callee write, a
# list in an arm C++ evaluates only on some paths, an element's write beside
# an unsequenced read, a claim reading the members in another order, a member
# left out at another value or an element read after a later one's effect,
# and a refined member not shown to hold its element. Each is pinned where it
# is refused. The accepted twin is `fixtures/braced_arguments.cpp`, driven by
# `e2e/braced_arguments.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/braced-arguments.XXXXXX")

# refuse <fixture> <standard> <diagnostic>...: refused with each diagnostic,
# writing no program and claiming nothing proven.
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

# body <fixture> <line:column> <function> <reason>
body() {
    echo "$1.cpp:$2: error [unsupported-semantics]: verified function '$3' has a body this implementation cannot state as a value: $4"
}
# path <fixture> <line:column> <function>
path() {
    echo "$1.cpp:$2: error [kernel-rejection]: return path '$3 path 1' does not satisfy its contract"
}
unsequenced="a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)"
temporary="a braced list passed for rvalue reference parameter 'p' of 'take_rvalue' initializes a temporary the callee may write, which is not modeled; pass it a local"
arm="a braced list of 'Pair' is a value only where it initializes a local, is returned, is assigned, or is passed for a parameter taken by value or by const reference of a call evaluated wherever its statement is"
refined="error [kernel-rejection]: this value is not shown to satisfy refinement type 'Small'"

for standard in c++17 c++20; do
    # SPEC: EXPR-002, EXPR-015
    # A temporary the callee may write, a list C++ forms only on some paths,
    # and an element's write unsequenced with a read beside the call.
    refuse braced_argument_refused "$standard" \
        "$(body braced_argument_refused 35:19 rvalue "$temporary")" \
        "$(body braced_argument_refused 42:19 arm "$arm")" \
        "$(body braced_argument_refused 49:19 unsequenced "$unsequenced")"
    # SPEC: VERIFIED-022, EDGECASE-040
    # The members in declaration order, a member left out at its default
    # member initializer, and an element read before a later one's effect.
    refuse braced_argument_claims "$standard" \
        "$(path braced_argument_claims 42:12 swapped)" \
        "$(path braced_argument_claims 49:12 zeroed)" \
        "$(path braced_argument_claims 57:12 read_late)"
    # SPEC: REFINEOBL-002
    # A refined member owes its predicate where the element enters it, named
    # or positional, and the call's precondition is not met without it.
    refuse braced_argument_refined "$standard" \
        "braced_argument_refined.cpp:22:21: $refined" \
        "braced_argument_refined.cpp:22:12: error [kernel-rejection]: call-site precondition for 'positional -> limited' is not proven" \
        "braced_argument_refined.cpp:29:26: $refined" \
        "braced_argument_refined.cpp:29:12: error [kernel-rejection]: call-site precondition for 'named -> limited' is not proven"
done

echo 'braced lists handed to calls that the callee may write, that C++ forms only on some paths, or whose claims are false are refused'
