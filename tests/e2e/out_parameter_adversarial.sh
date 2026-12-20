#!/usr/bin/env bash
# SPEC: VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004
#
# A local declared without an initializer handed to a callee that assigns
# it, attacked from the accepted side (SPEC.md VERIFIED-041,
# DEFINEDBEHAVIOR-010, STORAGE-004): the counterpart of each call in
# `negative/out_parameter_adversarial.sh` -- callees that assign the local
# before any other use and again in a loop, before a loop they may break out
# of and by an assignment reading it, a local assigned by a call before a
# loop of calls, and a local initialized before it is handed to the callees
# whose `goto` passes the assignment, whose `switch` has no `default` or whose
# unsafe block reads it first -- each proven with nothing unresolved in
# C++17, C++20, C++23 and C++26, those through an unsafe block or a loop with no
# `decreases` for partial correctness only.
#
# Then the program checks every contract against what it computes, and the
# erased program, compiled by Clang alone, computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/out-parameter-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/out_parameter_adversarial.cpp" -o "$run/verified.$standard" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
        2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    for line in '^Function contracts proven: +14$' '^  partial correctness only: +4$' '^Unresolved obligations: +0$' \
        '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 7817740130705101063" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'locals handed to callees that assign them compute what their contracts state'
