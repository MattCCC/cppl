#!/usr/bin/env bash
# SPEC: CLASS-003, CLASS-012, CONSTRUCT-056, CONSTRUCT-061
#
# Explicit object parameters, static operators, static members called through
# an object and trailing return types, attacked from the accepted side
# (SPEC.md CLASS-003, CLASS-012, CONSTRUCT-056, CONSTRUCT-061): the true
# counterpart of each claim in `negative/member_forms_adversarial.sh` -- a
# by-value `this Counter self` and a by-value call operator leaving the
# caller's object, a by-value object writing the caller's own object through a
# reference, two calls through `this Counter&`, a `const` copy read after a
# write, an unsafe block writing only the copy, a refined member of the copy
# stored a value of its refinement, static `operator()` and `operator[]` on a
# temporary, a parameter and by name, a static member through a member of a
# local and a reference parameter, and trailing return types a refinement, a
# narrower type and `int` the value fits -- each proven with nothing
# unresolved in C++23, two of them (an unsafe block that need not return, and
# its caller) for partial correctness only.
#
# Then the program checks every contract against what it computes, and the
# erased program, compiled by Clang alone, computes the same values.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/member-forms-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

standard=c++23
report="$run/report.$standard"
"$CPPL" "-std=$standard" "$FIXTURES/member_forms_adversarial.cpp" -o "$run/verified.$standard" \
    --cppl-trust-report "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" \
    2> "$run/verify.$standard.log" || fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

for line in '^Function contracts proven: +29$' '^  partial correctness only: +2$' '^Unresolved obligations: +0$' \
    '^Contracts holding vacuously: 0$' '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
    grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
done

verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
[ "$verified" = "0 failures, digest 11961242280071057217" ] ||
    fail "the program verified in $standard computed other values: $verified"

# SPEC: ERASE-003
"$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
    -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
    fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
[ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
echo 'explicit objects, static operators and trailing return types compute what their contracts state'
