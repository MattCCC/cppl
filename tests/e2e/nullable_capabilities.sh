#!/usr/bin/env bash
# Capabilities of a pointer that may be null, verified and run (SPEC.md
# VERIFIED-046, RFC 0035).
#
# Every function in fixtures/nullable_capabilities.cpp writes through a pointer
# parameter whose precondition states `p == nullptr || writable(p)` or
# `p != nullptr -> writable(p)`, only on a route a test of it against `nullptr`
# selects, or hands it on to a callee that owes the capability under the same
# test. The program then runs with storage and with `nullptr`; the erased
# program, compiled by Clang alone, runs the same.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nullable-capabilities.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" "$FIXTURES/nullable_capabilities.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: VERIFIED-046
    expect '^Function contracts proven: +6$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    for written in 'if (out != nullptr) {' 'if (nullptr == odd) {' 'if (product != 0 && nonzero != nullptr) {' \
        'if (!(flag == nullptr)) {'; do
        if ! grep -Fq -e "$written" "$run/runtime.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|writable|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'capabilities of a pointer that may be null verified, with the runtime program unchanged'
