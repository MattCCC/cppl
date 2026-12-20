#!/usr/bin/env bash
# SPEC: TEMPLATE-001, TEMPLATE-004, EXPR-015, EXPR-022
#
# Folds over a pack, attacked from the accepted side (SPEC.md TEMPLATE-001,
# TEMPLATE-004, EXPR-015, EXPR-022): the counterpart of each claim in
# `negative/fold_adversarial.sh` -- an unsigned sum of bounded elements never
# below its first, a fold of a bounded nonnegative `int` and bounded
# `unsigned` elements below 100, an empty `&&` fold true, an `&&` fold
# dividing by nonzero elements, a bounded signed product and a shift fold
# whose counts stay below the width -- each proven with nothing unresolved in
# C++17, C++20, C++23 and C++26 at the specializations the program makes.
#
# Then the program checks every contract against what it computes, and the
# erased program, compiled by Clang alone, computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/fold-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/fold_adversarial.cpp" -o "$run/verified.$standard" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
        2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    for line in '^Function contracts proven: +8$' '^  partial correctness only: +0$' '^Unresolved obligations: +0$' \
        '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 11572631758920669320" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'folds within their bounds compute what their contracts state'
