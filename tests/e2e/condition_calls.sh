#!/usr/bin/env bash
# A call that writes what it is handed, standing as the whole condition of an
# `if`, verified and run (SPEC.md EXPR-002, VERIFIED-019).
#
# Every caller in fixtures/condition_calls.cpp branches on such a call: the
# whole condition, under `!` as ScanPrice's `if (!alignScales(...))` does, or
# a member call writing its object. Each is evaluated once, as a step of its
# own, and both branches continue from what it wrote; its twin in
# fixtures/negative/condition_calls_false_claims.cpp claims what one of them
# does not establish, and fixtures/negative/condition_calls_refusals.cpp holds
# the conditions still refused. The counts are asserted because a
# claim passed over would otherwise look like one that was proven. The
# program then runs; the erased program, compiled by Clang alone, runs the
# same, with every condition as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/condition_calls.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" "$FIXTURES/condition_calls.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: EXPR-002, VERIFIED-019
    # The three callees' contracts and the three callers', each proven with no
    # assumption; each call owes its callee's precondition where it runs.
    expect '^Function contracts proven: +6$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +6$'
    expect '^Call preconditions proven: +2$'
    expect '^Library-model-dependent claims: +0$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    # The conditions are the program's own, unchanged.
    awk '/^# [0-9]+ "/ { own = index($0, "condition_calls.cpp\"") > 0; next } own { print }' \
        "$run/runtime.cpp" > "$run/own.cpp"
    for written in 'if (!align(a, b, range)) {' 'if (take(left, 5)) {' 'if (!counter.bump()) {'; do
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
echo 'calls that write, as whole if conditions, verified, with the runtime program unchanged'
