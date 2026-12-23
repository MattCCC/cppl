#!/usr/bin/env bash
# SPEC: REFINEOBL-001, MODULE-001, TEMPLATE-001
#
# A selection names the declarations of a unit by their offsets in its text. A
# header the unit imports as a module stays out of that text, and a declaration
# of it has an offset in its own file. Read as an offset of the unit, it names
# whatever the unit declares there: the plain alias `Raw` of
# `fixtures/negative/imported_offsets/raw.h` stands at the offset the unit
# declares the refinement `Positive` at, was read as that refinement, and the
# contract of a function taking it was proven from a predicate no caller owes.
# The program returns the -1 it is passed against `result > 0`. The accepted
# half is `e2e/imported_offsets.sh`, and `unit_imported_offsets_test` states the
# collision where the offsets do not depend on how the unit is compiled.
set -euo pipefail

CPPL="$1"
UNIT="$2/negative/imported_offsets"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/imported-offsets.XXXXXX")

# The unit is compiled from its directory under its own name: the offsets of
# its text follow from the name the preprocessor records in it.
cd "$UNIT"
for standard in c++17 c++20 c++23 c++26; do
    status=0
    "$CPPL" "-std=$standard" -fmodules "-fmodules-cache-path=$run/cache-$standard" \
        -fmodule-map-file=module.modulemap --cppl-trust-report consumer.cpp -o "$run/program-$standard" \
        > "$run/$standard.log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/program-$standard" ]; then
        echo "the imported alias was read as the refinement in $standard" >&2
        cat "$run/$standard.log" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$standard.log"; then
        echo "the unit was described as proven in $standard" >&2
        cat "$run/$standard.log" >&2
        exit 1
    fi
    if ! grep -qF "consumer.cpp:18:12: error [proof-failure]: verified function 'f' does not satisfy its contract" \
        "$run/$standard.log" || [ "$(grep -c ': error \[' "$run/$standard.log")" -ne 1 ]; then
        echo "the unit did not fail for the stated reason in $standard" >&2
        cat "$run/$standard.log" >&2
        exit 1
    fi
done
echo 'no declaration of another file was read as one of the unit'
