#!/usr/bin/env bash
# SPEC: STORAGE-005, STORAGE-010, STDMODEL-011, STMT-005
#
# Elements selected at a term hold the elements their indices select
# (`fixtures/element_values.cpp`): a read at a term of an array a const
# reference designates, of a local built-in array, of a local std::array and of
# a table; a write at one term read back at another, at a constant position and
# the other way round; and the element a range-based for is at. In each
# standard every contract is proven with nothing unresolved, the claims rest on
# no trusted assumption, and the program prints what it computes. The refused
# twins are in `negative/element_values.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/element_values.XXXXXX")

expected=$'3 4 6 3 20 6\n4 7 9 1 9'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/element_values.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
    for line in 'Function contracts proven: +11' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "element_values ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'element_values (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi
done
