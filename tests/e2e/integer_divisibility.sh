#!/usr/bin/env bash
# Claims whose proofs need the integers, verified and run (SPEC.md ARITH-002,
# ARITH-007, CASE-015; KERNEL.md 12, 13).
#
# Every function in fixtures/integer_divisibility.cpp is proven by refuting its
# negation, which the rationals alone cannot: a multiple of 400 leaves no
# remainder by 4 or 100, a nonzero multiple of ten divided by ten is not zero,
# and a size chosen by a switch is pinned by wrapped comparisons. The search
# rounds rows whose coefficients share a factor their constant does not, and
# the kernel checks each rounding as a split of the integers. A loop invariant
# guarded by where the loop stands is used by taking cases on its guard. The
# program then runs; the erased program, compiled by Clang alone, runs the
# same. Each claim one step past is refused by negative/integer_divisibility.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/integer-divisibility.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/integer_divisibility.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-002, ARITH-007, CASE-015
    expect '^Function contracts proven: +6$'
    expect '^Loop invariants proven: +4$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    for written in 'return n % 100u;' 'return by_4_not_100_or_by_400(n) ? 29 : 28;' 'at.value /= 10;' \
        'value = value * 10 + digit;'; do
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
echo 'claims that need the integers verified, with the runtime program unchanged'
