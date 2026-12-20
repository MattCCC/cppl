#!/usr/bin/env bash
# SPEC: EXCEPT-001, CLASS-005
#
# Classes read as Clang instantiated them and `thread_local` variables
# initialized on their first use, in unsafe blocks read closed, attacked from
# the accepted side (SPEC.md EXCEPT-001, CLASS-005): the counterpart of each
# call in `negative/instantiated_routes_adversarial.sh` -- callees whose blocks
# may raise an exception through a `thread_local`'s first use, a conversion
# in a braced list by a template of a partial specialization, of a member
# class or of a dependent base, a partial specialization's default
# constructor template or a destructor a template argument or an explicit
# specialization lets throw, called before a lock is declared -- each proven
# with nothing unresolved in C++17, C++20, C++23 and C++26, the callees and their
# callers for partial correctness only.
#
# Then the program checks every contract against what it computes, the
# exceptions included, and the erased program, compiled by Clang alone,
# computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/instantiated-routes-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/instantiated_routes_adversarial.cpp" -o "$run/verified.$standard" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
        2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    for line in '^Function contracts proven: +27$' '^  partial correctness only: +26$' '^Unresolved obligations: +0$' \
        '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 3379022487063998531" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'callees raising exceptions through instantiated classes and thread_local objects compute what their contracts state'
