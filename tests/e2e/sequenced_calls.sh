#!/usr/bin/env bash
# SPEC: EXPR-019, EXPR-020, VERIFIED-032, VERIFIED-040, STORAGE-010, REFINE-010
# SPEC: ERASE-003, ERASE-010, ARITH-001, CXXTYPE-007
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/sequenced-calls.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    prefix="$run/$standard"
    "$CPPL" "-std=$standard" --cppl-trust-report "--cppl-emit-projection=$prefix.cpp" \
        -c "$FIXTURES/sequenced_calls.cpp" -o "$prefix.o" > "$prefix.report"
    grep -Eq '^Function contracts proven: +20$' "$prefix.report"
    # Only the payload assignment uses a standard-library model.
    grep -Eq '^  assumption-free: +19$' "$prefix.report"
    grep -Eq '^Library-model-dependent claims: +1$' "$prefix.report"
    grep -Fq 'rests on the std::optional model' "$prefix.report"
    grep -Eq '^Trust-dependent claims: +0$' "$prefix.report"
    grep -Eq '^Unsafe-dependent claims: +0$' "$prefix.report"
    grep -Eq '^Unresolved obligations: +0$' "$prefix.report"
    grep -Eq '^Trusted external axioms: +0$' "$prefix.report"
    grep -Eq '^Trusted solvers: +0$' "$prefix.report"
    grep -Eq '^Loop measures proven: +2$' "$prefix.report"
    if grep -Eq 'decreases|@N|@Z' "$prefix.cpp"; then
        echo "proof-only measure or domain survived erasure ($standard)" >&2
        exit 1
    fi
    # Link the object with ordinary Clang and also run the projected C++
    # independently. Both paths exercise distinct and aliased arguments.
    "$CLANG" "$prefix.o" -o "$prefix.native"
    "$prefix.native"
    "$CLANG" "-std=$standard" -O2 "$prefix.cpp" -o "$prefix.erased"
    "$prefix.erased"
done
