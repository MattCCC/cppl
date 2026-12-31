#!/usr/bin/env bash
# Loop invariants and a postcondition stating one case per count of trailing
# zeros, up to the nine an `int` can have, verified and run (SPEC.md
# VERIFIED-008, LOOP-002).
#
# In fixtures/trailing_zeros.cpp nothing bounds the count but the cases
# themselves: keeping it at most nine needs the case at nine, whose conclusion
# contradicts the path, so the search takes cases on the count where a goal
# bounds it. One loop counts in plain locals under a precondition; the other
# states its cases of one member's distance from another only of a nonzero
# mantissa, so they are concluded from that premise before cases are taken.
# Its twins in fixtures/negative/trailing_zeros_false_claims.cpp, refused by
# negative/trailing_zeros.sh, claim one case fewer, a last case one power
# short, the count's bound without the value being nonzero, and cases stated
# of a nonzero exponent rather than a nonzero mantissa. The counts
# are asserted because a claim passed over would otherwise look like one that
# was proven. The program then runs; the erased program, compiled by Clang
# alone, prints the same.
#
# fixtures/case_tables.cpp states a callee's result as a table of twenty-four
# cases, outright and of a switch that is on, and a table of eight products of
# that switch, and its callers bound every one of them, and one bounds the
# argument at which the first table states its greatest result; the twins in
# fixtures/negative/case_tables_false_claims.cpp claim a bound one case is
# past, the bound where the switch may be off, a bound one product is past, and
# that argument past where it is.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/trailing_zeros.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/trailing_zeros.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: VERIFIED-008, LOOP-002
    expect '^Function contracts proven: +2$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +2$'
    expect '^Loop invariants proven: +4$'
    expect '^Loop measures proven: +2$'
    expect '^Library-model-dependent claims: +0$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program" > "$run/output"
    if [ "$(cat "$run/output")" != '12 0 -2 11 0 0 3 9 0' ]; then
        echo "the program printed: $(cat "$run/output")" >&2
        exit 1
    fi

    # SPEC: ERASE-003
    awk '/^# [0-9]+ "/ { own = index($0, "trailing_zeros.cpp\"") > 0; next } own { print }' \
        "$run/runtime.cpp" > "$run/own.cpp"
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/own.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased" > "$run/erased.output"
    cmp "$run/output" "$run/erased.output"

    # SPEC: VERIFIED-008. A callee's table of twenty-four cases, which a caller's
    # claim about every one of them is reached through only by a chain of them,
    # stated outright and stated of a switch the caller knows is on; and eight
    # products stated of that switch, bounded only with each supposed in turn.
    "$CPPL" "-std=$standard" "$FIXTURES/case_tables.cpp" -o "$run/tables" \
        --cppl-trust-report "--cppl-emit-projection=$run/tables.cpp" > "$run/report"
    expect '^Function contracts proven: +7$'
    expect '^  assumption-free: +7$'
    expect '^Unresolved obligations: +0$'
    if [ "$("$run/tables")" != '11 95 95 80000 18' ]; then
        echo "the table's program printed: $("$run/tables")" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/tables.cpp" -o "$run/tables-erased"
    [ "$("$run/tables-erased")" = '11 95 95 80000 18' ]
    # A claim that bounds only the argument the cases are taken on begins the
    # chain as well: each case before the one stating the greatest result is
    # refuted in turn, by linear arithmetic alone.
    "$CPPL" prove "-std=$standard" "$FIXTURES/case_tables.cpp" > "$run/methods"
    if ! grep -Eq "PROVEN return path 'greatest_at path 1' \[obligation [0-9a-f]+\]: .* by linear-arithmetic\$" \
        "$run/methods"; then
        echo "the bound on the table's argument is not closed by its cases ($standard)" >&2
        grep -F "'greatest_at path 1'" "$run/methods" >&2 || true
        exit 1
    fi
done
echo 'cases of a count bounded only by its last case, verified, with the runtime program unchanged'
