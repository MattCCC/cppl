#!/usr/bin/env bash
# An integer cast to a scoped enumeration, verified and run (SPEC.md ARITH-008,
# 20.1).
#
# Every function in fixtures/enum_casts.cpp states the value the cast gives:
# the integral conversion to the enumeration's fixed underlying type. The
# program runs and checks it, and the erased program, compiled by Clang alone,
# runs the same.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/enum-casts.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/enum_casts.cpp" -o "$run/program" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-008
    expect '^Function contracts proven: +4$'
    expect '^Defined operations proven: +1$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    "$run/program"
    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'integer casts to scoped enumerations verified'
