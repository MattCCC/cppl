#!/usr/bin/env bash
# A difference held against an allowance, with no verdict where int64 holds
# neither the difference nor its size, verified and run (SPEC.md VERIFIED-008,
# ARITH-007, CASE-015).
#
# fixtures/allowance_verdicts.cpp states the verdict beside the difference and
# the allowance, as a relation and as one implication per verdict. Each claim
# of the contract takes its own cases on comparisons, so a verdict proven on
# its own is proven beside the others. The program then runs; the erased
# program, compiled by Clang alone, runs the same. A verdict off at the
# allowance, and the least difference claimed as the result's, are refused by
# negative/allowance_verdicts.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/allowance-verdicts.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/allowance_verdicts.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: VERIFIED-008, ARITH-007, CASE-015
    expect '^Function contracts proven: +2$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: CASE-015. The premise of an implication a path supposes is proven
    # without cases of its own, so the path that states the verdicts closes by
    # linear arithmetic alone.
    "$CPPL" prove "-std=$standard" "$FIXTURES/allowance_verdicts.cpp" > "$run/methods"
    if ! grep -Eq "PROVEN return path 'compare path 2' \[obligation [0-9a-f]+\]: .* by linear-arithmetic\$" \
        "$run/methods"; then
        echo "the second path of 'compare' is not closed by linear arithmetic alone ($standard)" >&2
        grep -F "'compare path 2'" "$run/methods" >&2 || true
        exit 1
    fi

    # SPEC: ERASE-003
    if ! grep -Fq -e '__builtin_sub_overflow(seen, wanted, &gap)' "$run/runtime.cpp"; then
        echo 'the runtime program lost its overflow check' >&2
        exit 1
    fi
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'verdicts against an allowance verified beside the difference, with the runtime program unchanged'
