#!/usr/bin/env bash
# SPEC: UNSAFE-003, UNSAFE-005, CORRECT-003, CLASS-005, EDGECASE-089
#
# Control leaving an unsafe block, attacked from the accepted side (SPEC.md
# UNSAFE-003, UNSAFE-005, C.11, CLASS-005; TRUST.md TCB-UNSAFE-002,
# TCB-UNSAFE-003, TCB-OBJ-012): the true counterpart of each false claim in
# `negative/unsafe_exits_adversarial.sh` -- a record and a narrow result the
# block returns, each within its type; a destructor at a `return`, `break`,
# `continue` and `goto` out of a block that never names its object; a `break`
# and a `continue` of a loop or switch inside the block; a lambda's `return`; a
# value read through a pointer before the block revokes its capability;
# storage the block reaches by no name; and a member function's block that
# writes its object -- each proven, for partial correctness only, with nothing
# unresolved in C++17, C++20, C++23 and C++26.
#
# Then the program checks every contract against what it computes, taking
# every exit on some call, and the erased program, compiled by Clang alone,
# computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/unsafe-exits-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/unsafe_exits_adversarial.cpp" -o "$run/verified.$standard" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
        2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    # SPEC: CORRECT-003, CORRECT-005
    # Every contract but the destructor's rests on an unsafe block, its own or
    # a callee's.
    for line in '^Function contracts proven: +27$' '^  partial correctness only: +25$' \
        '^Unresolved obligations: +0$' '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' \
        '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 10198894174964476548" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'exits from unsafe blocks keep every contract that does not rest on what the block did'
