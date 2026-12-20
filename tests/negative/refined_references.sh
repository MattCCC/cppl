#!/usr/bin/env bash
# SPEC: 12.9, 12.10, 17.3, REFINEOBL-002, REFINE-019, REFINE-055, REFINE-060, REFINE-061, VERIFIED-038
#
# SPEC: REFINE-064, REFINE-065. Both the unestablished pointee and
# an element invalidated by an alias must lose unproved membership.
# What a write of part of a refined object cannot hide behind a reference, a
# pointer, an index or a loop variable: each owes the refinement where it
# stands, even where the next write restores it. The accepted half is driven by
# `e2e/refined_references.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/refined_references.XXXXXX")

# owed <line:column> [type]: the refinement is not shown of what the write at
# that position leaves.
owed() {
    echo "refined_references_claims.cpp:$1: error \[(kernel-rejection|proof-failure)\]:" \
        "this value is not shown to satisfy refinement type '${2:-Ordered}'"
}

for standard in c++17 c++20 c++23 c++26; do
    log="$run/$standard.log"
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/refined_references_claims.cpp" -o "$run/program" \
        > "$log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/program" ] || grep -qE 'PROVEN|C\+\+L Trust Report|\[internal\]' "$log"; then
        echo "refined_references_claims was not refused in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    for refusal in \
        "$(owed 21:5)" \
        "$(owed 26:5)" \
        "$(owed 34:5)" \
        "$(owed 40:5)" \
        "$(owed 55:5)" \
        "$(owed 73:9)" \
        "$(owed 81:5 Led)" \
        "$(owed 90:5)" \
        "$(owed 97:5)" \
        "$(owed 104:5)" \
        "$(owed 110:5)" \
        "$(owed 123:5)" \
        "$(owed 131:16 Positive)" \
        "refined_references_claims.cpp:143:5: error \\[kernel-rejection\\]: call-site precondition for 'bad_argument -> read_rows' is not proven" \
        "return path 'pointee_supposed path [0-9]+' does not satisfy its contract" \
        "return path 'element_kept path [0-9]+' does not satisfy its contract"; do
        if ! grep -qE -- "$refusal" "$log"; then
            echo "refined_references_claims did not fail in $standard for the stated reason: $refusal" >&2
            cat "$log" >&2
            exit 1
        fi
    done
done
