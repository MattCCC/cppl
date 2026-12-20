#!/usr/bin/env bash
# SPEC: ARITH-013, ARITH-006, ARITH-008, DECLCOVER-011, ERASE-003
# Updates whose computation type is not the type of the place: a character type,
# a bit-field, an enumerator or a wider operand on the right. The program
# repeats each in ordinary code. The false twins are driven by
# negative/compound_integer_types.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/compound-integers.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/compound_integer_types.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +25$' "$run/report"
    grep -Eq '^Call preconditions proven: +2$' "$run/report"
    grep -qF 'amount *= stride;' "$run/runtime.cpp"
    grep -qF 'scale_small(amount, stride);' "$run/runtime.cpp"
    grep -qF '++amount;' "$run/runtime.cpp"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Laws trusted: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    "$run/program"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'updates computed at the type C++ selects and converted back in every language mode'
