#!/usr/bin/env bash
# A table of cases over an exponent, one for each power of ten int64 holds,
# verified and run (SPEC.md VERIFIED-008, LOOP-002, ARITH-007).
#
# fixtures/exponent_tables.cpp states `value` is `base` times 10^k when the
# exponent is k, by `%` and `/`, for k from 0 to 18. The table is carried
# from `step` to an equal `exponent`, and through a loop whose invariant
# states it of the step count, case by case. The program then runs; the
# erased program, compiled by Clang alone, runs the same. A table one entry
# off is refused by negative/exponent_tables.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exponent-tables.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/exponent_tables.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: VERIFIED-008, LOOP-002, ARITH-007
    expect '^Function contracts proven: +2$'
    expect '^Loop invariants proven: +2$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    for written in 'power *= 10;' 'return power;'; do
        if ! grep -Fq -e "$written" "$run/runtime.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'a table over every power of ten int64 holds verified, with the runtime program unchanged'
