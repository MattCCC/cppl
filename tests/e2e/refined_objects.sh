#!/usr/bin/env bash
# A local or a by-value parameter whose type states a refinement of the whole
# object owes it of the value its initialization and each update leave (SPEC.md
# REFINEOBL-002, Annex I.6, REFINE-055): every function of
# `fixtures/refined_objects.cpp` is proven with nothing unresolved, in each
# language mode, and the program prints what the contracts state. The refused
# twins are driven by `negative/refined_objects.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/refined_objects.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/refined_objects_$standard"
    report="$run/refined_objects_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/refined_objects.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: REFINEOBL-002, REFINE-055
    grep -Eq "^Function contracts proven: +24$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    expected="11 5 12 16 1 9 11 26 20 12 12 8 9 2 5 6"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done

echo 'objects whose type refines the whole owe it at their initialization and at each update, and are proven'
