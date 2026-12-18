#!/usr/bin/env bash
# Claims that follow from several equalities among the same unknowns, verified
# and run (SPEC.md EQ-010, ARITH-002; KERNEL.md 13).
#
# Every function in fixtures/linear_equalities.cpp is proven by refuting its
# negation, which the search finds only by substituting each equality for one
# of its unknowns: combining every pair of rows passes its bound on rows. The
# kernel checks each certificate. The program then runs and checks the values
# its functions compute; the erased program, compiled by Clang alone, runs the
# same. Each claim one step past is refused by negative/linear_equalities.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/linear-equalities.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" "$FIXTURES/linear_equalities.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: EQ-010, ARITH-002, ARITH-006
    expect '^Function contracts proven: +10$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    for written in 'return a;' 'return 4u * d - a;' 'return 0u;' 'return 1000003u * x == 1000003u * y;'; do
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
echo 'claims that follow from several equalities verified, with the runtime program unchanged'
