#!/usr/bin/env bash
# SPEC: CONTRACT-011, CONTRACT-012, CLASS-005, CLASS-015, REFINEOBL-002, REFINE-055, CONSTRUCT-044
#
# Objects, attacked from the accepted side (SPEC.md CLASS-005, REFINEOBL-002,
# CONTRACT-011, CLASS-015, CONSTRUCT-044): the true counterpart of each false
# claim in `negative/objects_adversarial.sh` -- a destructor run at every exit
# of its block and at no exit of an inner loop or switch, handed what every
# route left in its object; an object whose type refines the whole, updated
# through a member reference, a call in an init-statement or an increment, a
# conversion, a call operator, a subscript and a constructor, and arrays whose
# types refine the whole; a refined record's own default member initializers;
# braced and, from C++20, designated mem-initializers; bit-fields at their
# width and promotion; a prefix base's default member initializers; and, from
# C++20, three-way comparisons of operands C++ promotes to `int` -- each proven
# with nothing unresolved in C++17, C++20, C++23 and C++26.
#
# Then the program checks every contract against what it computes, and the
# erased program, compiled by Clang alone, computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objects-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/objects_adversarial.cpp" -o "$run/verified.$standard" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" 2> "$run/verify.$standard.log" ||
        fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    # SPEC: CLASS-005, REFINEOBL-002, CONSTRUCT-044, EDGECASE-089
    # Six more contracts, the three-way comparisons and designated
    # initializers, exist from C++20.
    proven=59
    digest=2877637670362867907
    if [ "$standard" = c++17 ]; then
        proven=53
        digest=10873440225527837139
    fi
    for line in "^Function contracts proven: +$proven\$" '^Unresolved obligations: +0$' \
        '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest $digest" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'destructors, refined objects, mem-initializers, bit-fields, prefix bases and three-way comparisons compute what their contracts state'
