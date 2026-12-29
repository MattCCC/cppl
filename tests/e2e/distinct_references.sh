#!/usr/bin/env bash
# SPEC: STORAGE-012, STORAGE-002, TUBOUND-004
# RFC 0073; AGENTS.md 11, 16, 23
#
# A precondition states that two reference parameters are different objects.
#
# `fixtures/distinct_references.cpp` holds functions that state it and callers
# that show it of two locals, wherever the call stands, and of two members, two
# elements, a local beside a reference and two references their own
# precondition states apart, where the callee may write one of them. Every
# claim is proven, with one call precondition for each call, and the program
# run prints what the claims say. `fixtures/distinct_references_units` does the
# same across two translation units, through the verification interface.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/distinct-references.XXXXXX")
cases_begin "$run/cases"

# proven <standard>: the fixture is verified and run in that language mode.
proven() {
    local standard="$1" log="$run/$1.log" printed
    if ! "$CPPL" "-std=$standard" "$FIXTURES/distinct_references.cpp" -o "$run/$standard" --cppl-trust-report \
        > "$log" 2>&1; then
        cat "$log" >&2
        exit 1
    fi
    grep -Eq '^Function contracts proven: +19$' "$log"
    grep -Eq '^Call preconditions proven: +19$' "$log"
    grep -Eq '^Unresolved obligations: +0$' "$log"
    printed=$("$run/$standard")
    if [ "$printed" != "2 3 5 7 6 9 12 9 4 4 6 2 1" ]; then
        echo "under $standard the program printed '$printed'" >&2
        exit 1
    fi
}
for standard in c++17 c++20 c++23; do
    case_run proven "$standard"
done

# The contract another unit calls by: what it states apart is part of the
# statement the interface records, and the calling unit owes it.
units() {
    local from="$FIXTURES/distinct_references_units" log="$run/units.log" printed
    "$CPPL" -std=c++20 -c "$from/keep.cpp" -o "$run/keep.o" "--cppl-emit-interface=$run/keep.cppli" > "$log" 2>&1
    "$CPPL" -std=c++20 -c "$from/client.cpp" -o "$run/client.o" "--cppl-import-interface=$run/keep.cppli" \
        "--cppl-emit-interface=$run/client.cppli" --cppl-trust-report >> "$log" 2>&1
    grep -Eq '^Call preconditions proven: +1$' "$log"
    "$CPPL" "$run/client.o" "$run/keep.o" "--cppl-import-interface=$run/keep.cppli" \
        "--cppl-import-interface=$run/client.cppli" -o "$run/units" >> "$log" 2>&1
    printed=$("$run/units")
    if [ "$printed" != "2" ]; then
        echo "the two units printed '$printed'" >&2
        cat "$log" >&2
        exit 1
    fi
}
case_run units
cases_end
echo "parameters stated to be different objects were kept apart and shown apart at every call"
