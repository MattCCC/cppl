#!/usr/bin/env bash
# SPEC: UNSAFE-003, UNSAFE-005, EXCEPT-001, CLASS-005
#
# Unsafe blocks reaching a structured binding's object and raising exceptions
# by other routes, attacked from the accepted side (SPEC.md UNSAFE-003,
# UNSAFE-005, EXCEPT-001, CLASS-005): the counterpart of each claim in
# `negative/unsafe_routes_adversarial.sh` -- a block writing a binding's name
# leaving another object, one writing a copy's name leaving the object copied,
# and callees raising an exception through a function pointer, a lambda, a
# rethrow, a conversion and a copy called before a lock is declared -- each
# proven with nothing unresolved in C++17, C++20, C++23 and C++26, those through a
# block that need not return for partial correctness only.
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
run=$(mktemp -d "$WORK/unsafe-routes-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/unsafe_routes_adversarial.cpp" -o "$run/verified.$standard" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
        2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    for line in '^Function contracts proven: +13$' '^  partial correctness only: +12$' '^Unresolved obligations: +0$' \
        '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 935875796916970674" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'unsafe blocks reaching bindings and raising exceptions by other routes compute what their contracts state'
