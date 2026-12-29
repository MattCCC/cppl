#!/usr/bin/env bash
# SPEC: EXCEPTCONCUR-001, EXCEPTCONCUR-008, EXCEPTCONCUR-009
# RFC 0075; AGENTS.md 11, 16, 23
#
# The exception object a handler takes by reference.
#
# A class object thrown from a braced list holds what the list gives each
# member. A handler that takes it by reference and names it follows it member
# by member: it reads what was thrown, a handler of an unambiguous public base
# takes an object of a derived class, standing first, and reads the base's
# members of it, and what a handler writes through its reference is what a
# rethrow throws again. In every supported standard each contract is proven
# with nothing unresolved, and the program runs as written. The refused twins
# are in `negative/caught_objects.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/caught-objects.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/caught_objects.cpp" -o "$run/caught_$standard" \
        --cppl-trust-report > "$run/caught_$standard.report"
    for line in 'Function contracts proven: +17' ' +partial correctness only: +0' 'Call preconditions proven: +1' \
        'Loop invariants proven: +4' 'Loop measures proven: +1' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/caught_$standard.report"; then
            echo "caught_objects ($standard) does not report '$line'" >&2
            cat "$run/caught_$standard.report" >&2
            exit 1
        fi
    done
    for claim in read by_base second_base derived_first passed changed nested conditional refuse unstated code_of raise \
        handed base_changed twice_changed fresh_inside counted; do
        grep -q "contract of $claim (" "$run/caught_$standard.report"
    done
    output=$("$run/caught_$standard")
    expected=$(printf '5 7 3 2 8 5 6 0 5\n5 11 5 13 3 4')
    if [ "$output" != "$expected" ]; then
        echo "caught_objects ($standard) printed '$output'" >&2
        exit 1
    fi
done
