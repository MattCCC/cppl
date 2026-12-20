#!/usr/bin/env bash
# Contracts stating one case per range of a value, and cases whose premises
# `&&` and `||` connect, used where the path decides none of them
# (fixtures/ranged_cases.cpp; SPEC.md VERIFIED-008, CASE-015). The false twins
# are refused by negative/ranged_cases.sh. The counts are asserted because a
# claim passed over would otherwise look like one that was proven. The program
# then runs; the erased program, compiled by Clang alone, runs the same.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/ranged_cases.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/ranged_cases.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: VERIFIED-008, CASE-015
    expect '^Function contracts proven: +7$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +7$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    if grep -Eq '\b(verified|ensures|expects|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'cases over ranges and over connected premises verified, with the runtime program unchanged'
