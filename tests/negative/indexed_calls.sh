#!/usr/bin/env bash
# What a subscript whose index a writing call computes cannot let through
# (C++ [expr.sub], SPEC.md EXPR-002, CONSTRUCT-055): a read of what the call
# writes beside the subscript, two such subscripts in one expression, an
# object naming what the call writes, any of it before C++17 sequences the
# object first, a claim that reads the index before the call, a claim the
# element's type does not state, and an index past the end. Each is pinned
# where it is refused. The accepted twin is `fixtures/indexed_calls.cpp`,
# driven by `e2e/indexed_calls.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/indexed-calls.XXXXXX")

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

# body <line:column> <function> <reason>
body() {
    echo "indexed_call_refused.cpp:$1: error [unsupported-semantics]: verified function '$2' has a body this implementation cannot state as a value: $3"
}
# claim <line:column> <diagnostic>
claim() {
    echo "indexed_call_claims.cpp:$1: error [kernel-rejection]: $2"
}
unsequenced="a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)"
object="the object a subscript selects from names storage the call computing its index writes; C++ evaluates the object first, and this implementation forms it after that call, so it is not modeled; write the call as a statement of its own (C++ [expr.sub])"
sequenced="a mutating call requires a sequenced statement, initializer or assignment"

# SPEC: EXPR-002, CONSTRUCT-055
# From C++17 the object is evaluated before the index; what the call writes
# is still unsequenced with the rest of the expression, and an object that
# names it is refused by name.
for standard in c++17 c++20; do
    refuse indexed_call_refused "$standard" \
        "$(body 26:19 read_beside "$unsequenced")" \
        "$(body 35:19 twice "$unsequenced")" \
        "$(body 44:19 object_written "$object")"
done
# Before C++17 the object and the index are unsequenced.
refuse indexed_call_refused c++14 \
    "$(body 26:19 read_beside "$sequenced")" \
    "$(body 35:19 twice "$sequenced")" \
    "$(body 44:19 object_written "$sequenced")" \
    "$(body 52:19 before_17 "$sequenced")"

# SPEC: EXPR-002, CONSTRUCT-055
# The call writes before the element is selected, the element read is only
# what its type states, and the index owes its bound.
for standard in c++17 c++20; do
    refuse indexed_call_claims "$standard" \
        "$(claim 25:12 "return path 'before_call path 1' does not satisfy its contract")" \
        "$(claim 34:12 "return path 'stronger path 1' does not satisfy its contract")" \
        "$(claim 44:12 "call-site precondition for 'past_end -> next_index' is not proven")" \
        "$(claim 44:12 "law 'past_end element index' is not proven")"
done

echo 'subscripts whose index a writing call computes, read or written where C++ does not fix the order, claimed wrongly, or out of bounds, are refused'
