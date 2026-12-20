#!/usr/bin/env bash
# SPEC: LOOP-001, LOOP-004, STMT-005, STDMODEL-019, STORAGE-005, STORAGE-010, VERIFIED-038
#
# Range-based `for` loops over arrays of records and of arrays
# (`fixtures/range_elements.cpp`). In each standard every contract and every
# loop is proven with nothing unresolved and the program prints what it
# computes. The refused half is in `negative/range_elements.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/range_elements.XXXXXX")

expected=$'6 11 0 12\n1 8 13 2\n0 0 4\n4 0 0 4'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/range_elements.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
    for line in 'Function contracts proven: +12' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "range_elements ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'range_elements (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi
done
