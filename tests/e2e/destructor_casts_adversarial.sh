#!/usr/bin/env bash
# SPEC: CONTRACT-012, CLASS-005, STMT-008
#
# A local of a class with a destructor initialized from a braced functional
# cast, and one declared by a labelled statement, attacked from the accepted
# side (SPEC.md CONTRACT-012, CLASS-005, STMT-008): the true counterpart of
# each claim in `negative/destructor_casts_adversarial.sh` -- `Lock{...}` copied
# to the local by `=`, `auto`, parentheses and direct initialization, an empty
# list, a default member initializer the body resets, member lists and an
# array member of zeros, a conditional member a precondition settles, and
# labelled locals reset before each exit, under two labels, in a nested block,
# in a loop body and reached by a forward `goto` -- each proven with nothing
# unresolved in C++17, C++20, C++23 and C++26.
#
# Then the program checks every contract against what it computes, and the
# erased program, compiled by Clang alone, computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/destructor-casts-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/destructor_casts_adversarial.cpp" -o "$run/verified.$standard" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
        2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    for line in '^Function contracts proven: +22$' '^  partial correctness only: +0$' '^Unresolved obligations: +0$' \
        '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 17123258752623134878" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'locals from braced casts and labelled locals meet the preconditions of their destructors'
