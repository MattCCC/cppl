#!/usr/bin/env bash
# SPEC: CONSTRUCT-112, REFINEOBL-002, EXPR-002
# Braces left out of a nested member (C++ [dcl.init.aggr]): every function of
# `fixtures/brace_elision.cpp` is proven with nothing unresolved, in each
# language mode, for a local, a `std::array` of records, a mem-initializer, a
# returned and an assigned list, and the program prints what the contracts
# state. The refused twins are driven by `negative/brace_elision.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/brace_elision.XXXXXX")

expected=$'320 370 4230 16\n3201 4230 3 423 20202 61'

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/elision_$standard"
    report="$run/elision_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/brace_elision.cpp" -o "$binary" --cppl-trust-report > "$report"
    for line in 'Function contracts proven: +12' 'Call preconditions proven: +2' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Trusted solvers: +0'; do
        if ! grep -Eq "^$line\$" "$report"; then
            echo "brace_elision ($standard) does not report '$line'" >&2
            cat "$report" >&2
            exit 1
        fi
    done
    output=$("$binary")
    if [ "$output" != "$expected" ]; then
        printf 'brace_elision (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi
done
