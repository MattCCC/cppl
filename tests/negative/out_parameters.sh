#!/usr/bin/env bash
# What a local declared without an initializer handed by reference cannot let
# through (SPEC.md VERIFIED-041, VERIFIED-033, DEFINEDBEHAVIOR-010): a callee
# that reads the parameter first, assigns it on some paths only, returns
# before assigning it or assigns it in an unsafe block; the local handed twice
# to one call or beside a `const` reference to it; a claim of another value
# than the callee's contract states; and a read on a path that never made the
# call. Each is pinned where it is refused. The accepted twin is
# `fixtures/out_parameters.cpp`, driven by `e2e/out_parameters.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/out-parameters.XXXXXX")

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

# handed <line:column> <function>: the local handed where the call stands is
# owed assigned there.
handed() {
    echo "out_parameter_refused.cpp:$1: error [kernel-rejection]: an operation in verified function '$2' is not shown to have defined behavior: local 'r', declared without an initializer, is handed by reference to a call that is not shown to assign it before reading it, and is not shown to have been assigned before the call"
}
# claim <line:column> <diagnostic>
claim() {
    echo "out_parameter_claims.cpp:$1: error [kernel-rejection]: $2"
}

for standard in c++17 c++20; do
    # SPEC: VERIFIED-041, VERIFIED-033, DEFINEDBEHAVIOR-010
    # A callee that reads the parameter first, assigns it on some paths,
    # returns before assigning it or assigns it in an unsafe block, and a call
    # that hands the local twice or beside a `const` reference to it.
    refuse out_parameter_refused "$standard" \
        "$(handed 65:10 reads_first)" "$(handed 73:11 some_paths)" "$(handed 81:11 returns_early)" \
        "$(handed 89:10 twice_handed)" "$(handed 89:13 twice_handed)" "$(handed 97:10 read_beside)" \
        "$(handed 105:17 through_unsafe)"
    # SPEC: VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004
    # The value the callee's contract states and no other, and only on the
    # path that made the call.
    refuse out_parameter_claims "$standard" \
        "$(claim 28:12 "return path 'wrong path 1' does not satisfy its contract")" \
        "$(claim 36:12 "return path 'swapped path 1' does not satisfy its contract")" \
        "$(claim 47:12 "an operation in verified function 'one_branch' is not shown to have defined behavior: read of an uninitialized local: 'r', declared without an initializer, is not shown to have been assigned on every path that reaches this read")"
done

echo 'locals handed by reference to calls not shown to assign them first, or claimed at another value, are refused'
