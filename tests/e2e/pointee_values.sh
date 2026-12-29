#!/usr/bin/env bash
# SPEC: STORAGE-013, CONTRACT-024, TUBOUND-004
# RFC 0074; AGENTS.md 11, 16, 23
#
# A contract speaks of the object a pointer parameter designates.
#
# `fixtures/pointee_values.cpp` holds functions whose clauses read `*p` and
# `old(*p)` under a capability an earlier clause states, and callers that hand
# their own pointer parameters on: through a loop, a recursion, an operand call
# one object handed twice and two references stated apart beside it. Every
# claim is proven, with a call precondition
# for each clause a call owes, and the program run prints what the claims say.
# `fixtures/pointee_values_units` does the same across two translation units,
# through the verification interface.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/pointee-values.XXXXXX")
cases_begin "$run/cases"

# proven <standard>: the fixture is verified and run in that language mode.
proven() {
    local standard="$1" log="$run/$1.log" printed
    if ! "$CPPL" "-std=$standard" "$FIXTURES/pointee_values.cpp" -o "$run/$standard" --cppl-trust-report \
        > "$log" 2>&1; then
        cat "$log" >&2
        exit 1
    fi
    grep -Eq '^Function contracts proven: +20$' "$log"
    grep -Eq '^Call preconditions proven: +21$' "$log"
    grep -Eq '^Unresolved obligations: +0$' "$log"
    printed=$("$run/$standard")
    if [ "$printed" != "3 3 3 1 5 5 11 1 6 3 5 5 2" ]; then
        echo "under $standard the program printed '$printed'" >&2
        exit 1
    fi
}
for standard in c++17 c++20 c++23; do
    case_run proven "$standard"
done

# The contract another unit calls by: what it says of the object is part of
# the statement the interface records, which the calling unit owes and takes.
units() {
    local from="$FIXTURES/pointee_values_units" log="$run/units.log" printed
    "$CPPL" -std=c++20 -c "$from/keep.cpp" -o "$run/keep.o" "--cppl-emit-interface=$run/keep.cppli" > "$log" 2>&1
    "$CPPL" -std=c++20 -c "$from/client.cpp" -o "$run/client.o" "--cppl-import-interface=$run/keep.cppli" \
        "--cppl-emit-interface=$run/client.cppli" --cppl-trust-report >> "$log" 2>&1
    grep -Eq '^Call preconditions proven: +4$' "$log"
    "$CPPL" "$run/client.o" "$run/keep.o" "--cppl-import-interface=$run/keep.cppli" \
        "--cppl-import-interface=$run/client.cppli" -o "$run/units" >> "$log" 2>&1
    printed=$("$run/units")
    if [ "$printed" != "3 3" ]; then
        echo "the two units printed '$printed'" >&2
        cat "$log" >&2
        exit 1
    fi
}
case_run units
cases_end
echo "what contracts say of the objects their pointer parameters designate was proven and held at run time"
