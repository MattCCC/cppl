#!/usr/bin/env bash
# SPEC: 12.9, 12.10, STORAGE-005, STORAGE-010, VERIFIED-038, VERIFIED-043, UNSAFE-003
#
# What a reference bound to a selected element or to a pointee cannot hide: an
# index written after it was bound, a write through the other name, an index
# with no bound, and an access without the pointer's capability or after an
# unsafe block ended it. The accepted half is driven by
# `e2e/selected_references.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/selected_references.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    log="$run/$standard.log"
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/selected_references_claims.cpp" -o "$run/program" \
        > "$log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/program" ] || grep -qE 'PROVEN|C\+\+L Trust Report|\[internal\]' "$log"; then
        echo "selected_references_claims was not refused in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    for function in index_followed stale_element possible_alias stale_pointee element_after_unsafe; do
        if ! grep -qF "return path '$function path 1' does not satisfy its contract" "$log"; then
            echo "the claim of $function was not refused ($standard)" >&2
            cat "$log" >&2
            exit 1
        fi
    done
    for function in object_unbounded scalar_unbounded region_unbounded; do
        if ! grep -qF "law '$function element index' is not proven" "$log"; then
            echo "the index of $function was not owed its bound ($standard)" >&2
            cat "$log" >&2
            exit 1
        fi
    done
    for refusal in \
        "read_of_written.*reading 'p' requires 'readable\(p\)'" \
        "written_of_read.*writing through 'p' requires 'writable\(p\)'" \
        "scalar_after_unsafe.*no longer holds after the unsafe block" \
        "object_after_unsafe.*no longer holds after the unsafe block"; do
        if ! grep -qE -- "$refusal" "$log"; then
            echo "selected_references_claims did not fail in $standard for the stated reason: $refusal" >&2
            cat "$log" >&2
            exit 1
        fi
    done
done
