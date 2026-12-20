#!/usr/bin/env bash
# SPEC: STORAGE-005, STORAGE-010, VERIFIED-038, CLASS-011
#
# Elements selected at a term, followed into their members, the arrays they
# hold and whole (`fixtures/selected_elements.cpp`). In each standard every
# contract is proven with nothing unresolved and the program prints what it
# computes. The refused half is in `negative/selected_elements.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/selected_elements.XXXXXX")

expected=$'11 4 12 30 13 24\n16 17 50 18 19\n21 22 22 2 21 4\n23 3 23 5 1\n25 1 25'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/selected_elements.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
    for line in 'Function contracts proven: +19' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "selected_elements ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'selected_elements (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi
done
