#!/usr/bin/env bash
# A standard type is modeled by which declaration it is, whatever header
# declared it first (RFC 0020 §1, SPEC.md STDMODEL-010). With libstdc++,
# <cmath> declares std::char_traits first, inside an `extern "C++"` block,
# which declares into namespace std all the same (C++ [dcl.link]).
#
# fixtures/string_after_cmath.cpp includes <cmath> before <string>, as any
# translation unit may, and verifies against the std::string model and runs.
# Then the sequence and sum-type fixtures verify with the same trust report,
# byte for byte, with <cmath>, <cstdlib> or <algorithm> included before their
# first line.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/include_orders.XXXXXX")

# SPEC: STDMODEL-010, STDMODEL-013
"$CPPL" -std=c++20 "$FIXTURES/string_after_cmath.cpp" -o "$run/program" --cppl-trust-report > "$run/report"
for expected in '^Function contracts proven: +2$' '^Library-model-dependent claims: +2$' \
    '^Unresolved obligations: +0$'; do
    if ! grep -Eq "$expected" "$run/report"; then
        echo "the report does not state: $expected" >&2
        cat "$run/report" >&2
        exit 1
    fi
done
"$run/program"

for case in containers:c++20 sum_type_operations:c++20 expected_operations:c++23 \
    containers:c++26 sum_type_operations:c++26 expected_operations:c++26; do
    fixture=${case%%:*}
    standard=${case#*:}
    "$CPPL" "-std=$standard" "$FIXTURES/$fixture.cpp" -o "$run/$fixture" --cppl-trust-report > "$run/$fixture.report"
    for first in cmath cstdlib algorithm; do
        if ! "$CPPL" "-std=$standard" -include "$first" "$FIXTURES/$fixture.cpp" -o "$run/$fixture.$first" \
            --cppl-trust-report > "$run/$fixture.$first.report" 2>&1; then
            echo "$fixture.cpp is refused with <$first> included first:" >&2
            cat "$run/$fixture.$first.report" >&2
            exit 1
        fi
        if ! cmp -s "$run/$fixture.report" "$run/$fixture.$first.report"; then
            echo "$fixture.cpp reports otherwise with <$first> included first:" >&2
            diff "$run/$fixture.report" "$run/$fixture.$first.report" >&2 || true
            exit 1
        fi
    done
done
echo 'standard models are recognized whatever header declares them first'
