#!/usr/bin/env bash
# SPEC: STORAGE-005, STORAGE-010, STDMODEL-011
#
# What selecting an element at a term cannot claim
# (`fixtures/negative/element_values_claims.cpp`): another element's value, an
# element a write at another term may have reached, a write at a term seen at
# every term or kept from the constant element it selects, the transposed cell
# of a table, the last element for an index past the end, and an array another
# reference may have written. Each claim is refused for its contract, the index
# past the end for its bound, and nothing is written. The accepted half is
# driven by `e2e/element_values.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/element_values.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    log="$run/$standard.log"
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/element_values_claims.cpp" -o "$run/program" \
        > "$log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/program" ] || grep -qE 'C\+\+L Trust Report|\[internal\]' "$log"; then
        echo "element_values_claims was not refused in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    for function in first_for_any smallest_claimed write_unseen write_everywhere constant_untouched swapped_cell \
        through_other; do
        if ! grep -qF "return path '$function path 1' does not satisfy its contract" "$log"; then
            echo "the claim of $function was not refused ($standard)" >&2
            cat "$log" >&2
            exit 1
        fi
    done
    if ! grep -qF "law 'last_past_end element index' is not proven" "$log"; then
        echo "the index of last_past_end was not owed its bound ($standard)" >&2
        cat "$log" >&2
        exit 1
    fi
done
