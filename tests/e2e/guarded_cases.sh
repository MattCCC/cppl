#!/usr/bin/env bash
# A loop invariant and a postcondition stating one case per step count under a
# guard, verified and run (SPEC.md VERIFIED-008, LOOP-002).
#
# In fixtures/guarded_cases.cpp each case is an implication nested under
# `value != 0`, and the path reaches its premise only through arithmetic on
# the step count it has: the search takes first the cases whose premise
# arithmetic settles. Its twins in
# fixtures/negative/guarded_cases_false_claims.cpp, refused by
# negative/guarded_cases.sh, claim one power too many, one step past the
# cases, and a copy halved once more. The counts are asserted because a claim
# passed over would otherwise look like one that was proven. The program then
# runs; the erased program, compiled by Clang alone, prints the same.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/guarded_cases.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/guarded_cases.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" "--cppl-emit-evidence=$run/evidence" > "$run/report"
    # SPEC: VERIFIED-008, LOOP-002
    # Both contracts, the loop's invariant on entry and kept by each
    # iteration, and its measure, each proven with no assumption.
    expect '^Function contracts proven: +2$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +2$'
    expect '^Loop invariants proven: +2$'
    expect '^Loop measures proven: +1$'
    expect '^Library-model-dependent claims: +0$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    # Each case cites the clauses it uses by hypotheses supposed once, before
    # the conjunction of cases is split, not through every conjunction above
    # them in every case's arithmetic.
    forms=$(tr -cd '(' < "$run/evidence" | wc -c)
    if [ "$forms" -gt 150000 ]; then
        echo "the evidence holds $forms forms, past the 150000 expected" >&2
        exit 1
    fi
    "$run/program" > "$run/output"
    if [ "$(cat "$run/output")" != '3 2 7 0 8 3 0 4 3 2' ]; then
        echo "the program printed: $(cat "$run/output")" >&2
        exit 1
    fi

    # SPEC: ERASE-003
    awk '/^# [0-9]+ "/ { own = index($0, "guarded_cases.cpp\"") > 0; next } own { print }' \
        "$run/runtime.cpp" > "$run/own.cpp"
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/own.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased" > "$run/erased.output"
    cmp "$run/output" "$run/erased.output"
done
echo 'guarded cases of a loop invariant and a postcondition, verified, with the runtime program unchanged'
