#!/usr/bin/env bash
# SPEC: VERIFIED-009, CONSTRUCT-063
#
# What leaving a return type to deduction cannot hide: a false claim about the
# value, one the deduced type's width makes false, one about a member of the
# object returned, one a function returning nothing does not establish, and a
# `result` whose type no declaration can name. A template whose return type is
# deduced is refused by `negative/refused_declarations.sh`. The accepted half is
# driven by `negative/refused_twins.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/deduced_results.XXXXXX")

# refuse <fixture> <standard>: the fixture is refused, and nothing is written.
refuse() {
    local fixture="$1" standard="$2" status=0
    log="$run/$fixture.$standard.log"
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$fixture.cpp" -o "$run/program" > "$log" 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ -e "$run/program" ] || grep -qE 'PROVEN|C\+\+L Trust Report|\[internal\]' "$log"; then
        echo "$fixture was not refused in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
}

# because <pattern>: the refusal just made states it.
because() {
    if ! grep -qE -- "$1" "$log"; then
        echo "not refused for the stated reason: $1" >&2
        cat "$log" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    refuse deduced_results_claims "$standard"
    for function in off_by_one narrowed swapped untouched; do
        because "'$function( path [0-9]+)?' does not satisfy its contract"
    done
    because "'Gauge::operator [^']*' does not satisfy its contract"

    refuse deduced_results_unnamed "$standard"
    because "return type of verified function 'undefined' is deduced, and no definition in this unit"
    because "return type of verified function 'local' is deduced, and its type, '[^']*Held', has no name"
done
echo "a claim about a deduced result is refused where it is false, and where its type has no name"
