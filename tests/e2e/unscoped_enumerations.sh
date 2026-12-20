#!/usr/bin/env bash
# SPEC: ARITH-008, DECLCOVER-007, DECLCOVER-008
# Conversions to and from an enumeration: an unscoped one without a fixed
# underlying type holds the values of the narrowest integer type holding its
# enumerators, converts to an integer type as its value and to `bool` as
# whether it is nonzero, and an integer cast to it owes that its value is one
# of them; one with a fixed type holds that type's values, and any
# enumeration's value cast to an integer type is that value converted. Every
# contract is proven with nothing unresolved and nothing trusted in each
# language mode, and the program and its erasure print what was proven. The
# refused counterparts are driven by `negative/unscoped_enumerations.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unscoped-enumerations.XXXXXX")
expected='2 3 2 -2 1 -1
1 0 0 1 1 44
1 2 300'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/unscoped_enumerations.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +12$' "$run/report"
    grep -Eq '^Defined operations proven: +3$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    # The casts are the program's own.
    grep -Fq 'return static_cast<Phase>(code);' "$run/runtime.cpp"
    grep -Fq 'return static_cast<long long>(balance);' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'enumerations converted to and from integers as C++ defines each, in every language mode'
