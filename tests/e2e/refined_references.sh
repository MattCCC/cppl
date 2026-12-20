#!/usr/bin/env bash
# SPEC: 12.9, 12.10, 17.3, REFINEOBL-002, REFINE-055, REFINE-060, VERIFIED-038, STORAGE-005
#
# Writes of part of a refined object through a reference, a pointer, an index
# and a range-based `for` (`fixtures/refined_references.cpp`). In each standard
# every contract is proven with nothing unresolved and the program prints what
# it computes. The refused half is in `negative/refined_references.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/refined_references.XXXXXX")

expected=$'7 9 5\n12 7 12\n0 1 1\n1 0 9'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/refined_references.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
    for line in 'Function contracts proven: +17' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "refined_references ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'refined_references (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi
done
