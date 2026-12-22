#!/usr/bin/env bash
# Capabilities of a pointer that may be null, verified and run (SPEC.md
# VERIFIED-046, RFC 0035).
#
# Every function in fixtures/nullable_capabilities.cpp writes through a pointer
# parameter whose precondition states `p == nullptr || writable(p)` or
# `p != nullptr ==> writable(p)`, only on a route a test of it against `nullptr`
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

# shellcheck source=../support/nullable_routes.sh
source "$(dirname "$0")/../support/nullable_routes.sh"
nullable_routes accepted > "$run/routes.cpp"

for standard in c++17 c++20 c++23 c++26; do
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

    # SPEC: VERIFIED-038, VERIFIED-046, VERIFIED-047, ERASE-003.
    for source in "$FIXTURES/one_object_bounds.cpp" "$run/routes.cpp" "$FIXTURES/null_arguments.cpp"; do
        "$CPPL" "-std=$standard" "$source" -o "$run/checked" \
            --cppl-trust-report "--cppl-emit-projection=$run/objects.cpp" > "$run/report"
        if [[ $source == "$run/routes.cpp" ]]; then
            expect '^Function contracts proven: +64$'
            count=64
        elif [[ $source == "$FIXTURES/null_arguments.cpp" ]]; then
            expect '^Function contracts proven: +6$'
            expect '^Call preconditions proven: +8$'
            expect 'call-site precondition empty -> clear '
            expect 'call-site precondition empty -> sample '
            grep -Fq 'clear(nullptr)' "$run/objects.cpp"
            grep -Fq 'adjust(x, nullptr)' "$run/objects.cpp"
            count=2
        else
            expect '^Function contracts proven: +9$'
            count=8
        fi
        expect '^Unresolved obligations: +0$'
        expect '^Trusted solvers: +0$'
        expect '^Trusted external axioms: +0$'
        test "$(grep -c 'element index within extent' "$run/report")" -eq "$count"
        "$run/checked"
        grep -Fq 'p[0]' "$run/objects.cpp"
        if grep -Eq '\b(verified|ensures|expects|readable|writable|assert|abort|__builtin_trap)\b' "$run/objects.cpp"; then
            echo "a proof or a runtime check survived erasure of $source" >&2
            exit 1
        fi
        "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/objects.cpp" -o "$run/objects"
        "$run/objects"
    done
done
echo 'capabilities of a pointer that may be null verified, with the runtime program unchanged'
