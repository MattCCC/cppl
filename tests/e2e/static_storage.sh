#!/usr/bin/env bash
# Constants of static storage and thread-local locals in verified bodies,
# verified and run (SPEC.md E.19, E.20, CONCUR-002, X.106 CONSTRUCT-106, X.107
# CONSTRUCT-107, X.108 CONSTRUCT-108).
#
# Every function in fixtures/static_storage.cpp reads a `static constexpr` or
# `static const` local or a namespace-scope constant, each read as the value
# C++ gives it, or a `thread_local` local, holding an arbitrary value where it
# is declared; its twin in fixtures/negative/static_storage_false_claims.cpp
# claims another.
# The counts are asserted because a read passed over would otherwise look like
# one that was proven. The program then runs; the erased program, compiled by
# Clang alone, runs the same, with every declaration as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/static_storage.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/static_storage.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: CONSTRUCT-106, CONSTRUCT-107, CONSTRUCT-108
    # One contract for each function, each proven with no assumption.
    expect '^Function contracts proven: +10$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +10$'
    expect '^Library-model-dependent claims: +0$'
    # `stepped`'s signed addition of the lambda's constant, `shifted`'s, and
    # `counted_down`'s two decrements and its invariant's subtraction.
    expect '^Defined operations proven: +5$'
    expect '^Loop invariants proven: +10$'
    expect '^Loop measures proven: +2$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: RUNTIMECHECK-009, ERASE-003
    # The declarations are the program's own, unchanged, and nothing checks them.
    awk '/^# [0-9]+ "/ { own = index($0, "static_storage.cpp\"") > 0; next } own { print }' \
        "$run/runtime.cpp" > "$run/own.cpp"
    for written in 'static constexpr unsigned factor = 3u;' 'static constexpr Mode mode = Mode::on;' \
        'constexpr unsigned kLimit = 10u;' 'static constexpr int step = 7;' 'static constexpr unsigned two = 2u;' \
        'static const int shift = -5;' 'thread_local unsigned calls = 0u;' \
        'static thread_local unsigned last = 7u;' 'thread_local Mode mode;' \
        'thread_local int last = -1;'; do
        if ! grep -Fq -e "$written" "$run/own.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/own.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'constants of static storage and thread-local locals verified, with the runtime program unchanged'
