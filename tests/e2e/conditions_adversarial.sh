#!/usr/bin/env bash
# SPEC: EXPR-007, EXPR-015, ARITH-006, CONSTRUCT-112
#
# Conditions that call `bool` functions, a `bool` used as an integer, and
# structured bindings to bit-fields, attacked from the accepted side (SPEC.md
# EXPR-007, EXPR-015, ARITH-006, CONSTRUCT-112): the true and defined
# counterpart of each claim in `negative/conditions_adversarial.sh` -- a `bool`
# parameter selecting an arm, a call's result kept across a later write,
# summed, compared with 1 and with another call's, nested in its own argument
# and switched on, a precondition owed only where `&&` reaches the call, loops
# whose condition is a call, and names bound to bit-fields read after a write,
# stored within their widths and incremented within their types -- each
# proven with nothing unresolved in C++17, C++20, C++23 and C++26.
#
# Then the program checks every contract against what it computes, and the
# erased program, compiled by Clang alone, computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/conditions-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/conditions_adversarial.cpp" -o "$run/verified.$standard" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
        2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    for line in '^Function contracts proven: +32$' '^  partial correctness only: +0$' '^Unresolved obligations: +0$' \
        '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 8799921476633355654" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'conditions through bool calls and bound bit-fields compute what their contracts state'
