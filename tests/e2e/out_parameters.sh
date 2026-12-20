#!/usr/bin/env bash
# A local declared without an initializer handed by reference to a verified
# function of the unit that assigns that parameter for its caller (SPEC.md
# VERIFIED-041, VERIFIED-033, DEFINEDBEHAVIOR-010): the callee assigns it whole
# on every path by which it returns before any other use, which its own
# verification owes, and the caller reads the local afterwards at the value
# the callee's contract states -- through branches, after a loop, as a
# returned or initializing call, in one branch of the caller and read under
# the same condition after the join, on each iteration of a loop whose
# invariant states where it is assigned, for an integer, a `bool` and an
# enumeration. A callee that reads its parameter first or writes it only in an
# unsafe block assigns nothing for its caller, and is handed an assigned
# local, verified as before, reading it after the block as any reference.
# Every function of `fixtures/out_parameters.cpp` is proven with nothing
# unresolved, in each language mode, and the program prints what the
# contracts state. The refused twins are driven by
# `negative/out_parameters.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/out-parameters.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/out_parameters_$standard"
    report="$run/out_parameters_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/out_parameters.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: VERIFIED-041, VERIFIED-033, DEFINEDBEHAVIOR-010, STORAGE-004
    grep -Eq "^Function contracts proven: +25$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"
    # The two callees writing their parameter in an unsafe block, and their caller.
    grep -Eq "^Unsafe-dependent claims: +3$" "$report"
    grep -Eq "^Assumption-free claims: +22$" "$report"

    expected="1 3 5 2 8 5 9 4 1 1 5 3 5 3"
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        echo "expected the verified program to print '$expected', got '$output'" >&2
        exit 1
    fi
done
