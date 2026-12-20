#!/usr/bin/env bash
# `std::clamp` over one integer type in a verified body, verified and run
# (SPEC.md STDOBL-043, STDMODEL-010; TRUST.md TCB-LIB-015).
#
# fixtures/clamped_values.cpp clamps an `int` between bounds a precondition
# orders, bounds a loop's condition by a clamp, clamps a `long long` into a
# local, an `unsigned` from its least value, a `long long` named for the call
# with `int` arguments converted to it, and a clamp of a clamp. Each call
# owes `!(hi < lo)` where it is evaluated, counted with the call
# preconditions, and each claim resting on the summary is reported as resting
# on the std::clamp model, never as assumption-free. Its twins are refused by
# negative/clamped_values.sh. The program then runs; the erased program,
# compiled by Clang alone, prints the same, with every call as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/clamped_values.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/clamped_values.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: STDOBL-043, STDMODEL-010
    expect '^Function contracts proven: +6$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +0$'
    expect '^Call preconditions proven: +7$'
    expect '^Loop invariants proven: +4$'
    expect '^Loop measures proven: +1$'
    expect '^Library-model-dependent claims: +6$'
    expect 'rests on the std::clamp model'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program" > "$run/output"
    if [ "$(cat "$run/output")" != '0 2 3 8 -1000 7 100 42 -5 2 4' ]; then
        echo "the program printed: $(cat "$run/output")" >&2
        exit 1
    fi

    # SPEC: ERASE-003
    # The calls are the program's own, unchanged, and nothing checks them.
    awk '/^# [0-9]+ "/ { own = index($0, "clamped_values.cpp\"") > 0; next } own { print }' \
        "$run/runtime.cpp" > "$run/own.cpp"
    for written in 'return std::clamp(value, low, high);' 'while (steps < std::clamp(requested, 0, kWidest))' \
        'return static_cast<int>(std::clamp<long long>(value, -5, 5));' \
        'return std::clamp(std::clamp(value, 0, 10), 2, 5);'; do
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
    "$run/erased" > "$run/erased.output"
    cmp "$run/output" "$run/erased.output"
done
echo 'std::clamp over one integer type, verified against its model, with the runtime program unchanged'
