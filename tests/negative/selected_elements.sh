#!/usr/bin/env bash
# SPEC: STORAGE-005, STORAGE-010, VERIFIED-038, VERIFIED-043, CLASS-011, REFINEOBL-002
#
# What an element selected at a term cannot hide: the value of another element
# or of one before a write, a subscript past the extent of the array it
# indexes, the bound a member call through a pointer owes, and a refinement of
# the whole object a part is written of. The accepted half is driven by
# `e2e/selected_elements.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/selected_elements.XXXXXX")

for standard in c++17 c++20 c++23; do
    log="$run/$standard.log"
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/selected_elements_claims.cpp" -o "$run/program" \
        > "$log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/program" ] || grep -qE 'PROVEN|C\+\+L Trust Report|\[internal\]' "$log"; then
        echo "selected_elements_claims was not refused in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    for function in other_term stale_constant stale_term other_member live_copy other_row one_storage; do
        if ! grep -qF "return path '$function path 1' does not satisfy its contract" "$log"; then
            echo "the claim of $function was not refused ($standard)" >&2
            cat "$log" >&2
            exit 1
        fi
    done
    for function in row_past_end column_past_end call_past_end member_past_end call_past_extent array_past_end; do
        if ! grep -qF "law '$function element index' is not proven" "$log"; then
            echo "the index of $function was not owed its bound ($standard)" >&2
            cat "$log" >&2
            exit 1
        fi
    done
    for refusal in \
        "verified function 'call_on_one_object' has a body this implementation cannot state as a value: subscripting 'items' requires 'readable(items, n)'" \
        "verified function 'part_of_refined' has a body this implementation cannot state as a value: 'p' designates an object of type 'Ordered', which states a refinement of a whole object" \
        "verified function 'shared_element' has a body this implementation cannot state as a value: 'shared' has static storage and is not a constant"; do
        if ! grep -qF -- "$refusal" "$log"; then
            echo "selected_elements_claims did not fail in $standard for the stated reason: $refusal" >&2
            cat "$log" >&2
            exit 1
        fi
    done
done
