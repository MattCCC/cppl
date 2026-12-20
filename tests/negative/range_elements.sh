#!/usr/bin/env bash
# SPEC: LOOP-001, LOOP-004, STMT-005, STDMODEL-019, STORAGE-005, STORAGE-010, VERIFIED-038, CLASS-015
#
# What a range-based `for` over records or over rows cannot hide: the member
# kept is not the one tested, a write through the loop variable reaches the
# array and the row, a write of a copy does not, and a loop variable is
# declared only from an element of its own type and reached through a pointer
# under the capability each access needs. The accepted half is driven by
# `e2e/range_elements.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/range_elements.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    log="$run/$standard.log"
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/range_elements_claims.cpp" -o "$run/program" \
        > "$log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/program" ] || grep -qE 'PROVEN|C\+\+L Trust Report|\[internal\]' "$log"; then
        echo "range_elements_claims was not refused in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    for refusal in \
        "loop invariant 'other_member_kept loop at line [0-9]+ invariant 1' is not preserved by an iteration" \
        "return path 'Basket::empty path [0-9]+' does not satisfy its contract" \
        "return path 'element_before path [0-9]+' does not satisfy its contract" \
        "return path 'copy_written path [0-9]+' does not satisfy its contract" \
        "return path 'row_before path [0-9]+' does not satisfy its contract" \
        "written_under_readable.*writing through 'order' requires 'writable\(order\)'" \
        "copied_by_the_program.*copy constructor of 'Counted' is user-provided" \
        "converted.*initializing loop variable 'level' of type 'unsigned int' from an element of type 'Reading' is a conversion that is not modeled"; do
        if ! grep -qE -- "$refusal" "$log"; then
            echo "range_elements_claims did not fail in $standard for the stated reason: $refusal" >&2
            cat "$log" >&2
            exit 1
        fi
    done
done
