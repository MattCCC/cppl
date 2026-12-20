#!/usr/bin/env bash
# SPEC: ARITH-003, ARITH-006, DEFINEDBEHAVIOR-001, EDGECASE-089
#
# Products of bounded unknowns, attacked from the accepted side (SPEC.md
# ARITH-003, ARITH-006; KERNEL.md 12): the true and defined counterpart of each
# claim in `negative/nonlinear_adversarial.sh` -- McCormick corners of
# mixed-sign ranges, `signed char` by `unsigned char` and `short` squared
# after promotion, `int` widened to `long long` before it multiplies, three
# unsigned factors below 2^32, factors a refinement bounds, an order a common
# factor keeps where nothing wraps, an enumeration's fixed type and a bound an
# invariant carries -- each proven with nothing unresolved in C++17, C++20 and
# C++23.
#
# Then the program checks every contract against what it computes, at the
# corners of each range, and the erased program, compiled by Clang alone,
# computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nonlinear-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/nonlinear_adversarial.cpp" -o "$run/verified.$standard" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
        2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    for line in '^Function contracts proven: +10$' '^  partial correctness only: +0$' '^Unresolved obligations: +0$' \
        '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 16197098663575306557" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'products of bounded unknowns compute what their contracts state'
