#!/usr/bin/env bash
# Locals declared without an initializer (SPEC.md DEFINEDBEHAVIOR-010). A read
# that stands on a path which assigned the local verifies, sees the value that
# path wrote, and the program runs as C++ runs it. The refused counterparts are
# driven by `negative/uninitialized_locals.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/uninitialized-locals.XXXXXX")

for standard in c++17 c++20 c++23; do
    binary="$run/uninitialized_locals_$standard"
    report="$run/uninitialized_locals_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/uninitialized_locals.cpp" -o "$binary" --cppl-trust-report > "$report"

    # SPEC: DEFINEDBEHAVIOR-010
    grep -Eq "^Function contracts proven: +5$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    output=$("$binary")
    if [ "$output" != "2 5 1 7 6" ]; then
        echo "expected the verified program to print '2 5 1 7 6', got '$output'" >&2
        exit 1
    fi
done
