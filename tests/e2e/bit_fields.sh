#!/usr/bin/env bash
# SPEC: CONSTRUCT-122, DECLCOVER-011, MEM-007, ARITH-008, EDGECASE-061
# Bit-fields of the program's own structs in verified bodies: every contract of
# the fixture is proven in each language mode, from bit-fields that hold the
# values of their widths and promote by them, and the program prints what was
# proven, beside what ordinary code stores where a bit-field cannot hold the
# value. The erased program behaves the same. The refused forms are in
# `negative/bit_fields.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-fields.XXXXXX")
expected='7 -8 -1 2 1 0 5 7 18 0 1 4000000000 7 3'
for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" "$FIXTURES/bit_fields.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +19$' "$run/report"
    grep -Eq '^Assumption-free claims: +19$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    # The bit-fields are declared as written.
    grep -Fq 'unsigned count : 3;' "$run/runtime.cpp"
    grep -Fq 'unsigned char code : 9;' "$run/runtime.cpp"
    grep -Fq 'Mode mode : 2;' "$run/runtime.cpp"
    grep -Fq 'unsigned : 0;' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'bit-fields verified at their widths in every language mode, with ordinary wraparound beside them'
