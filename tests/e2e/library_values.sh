#!/usr/bin/env bash
# Functions and class templates of the standard library whose values a verified
# body and its contract read (SPEC.md Annex J.3 to J.6, STDOBL-043): each
# fixture is verified with nothing left unresolved and no axiom, every claim
# that rests on a library model says so, the program runs, and the erased
# program, compiled by Clang alone, prints the same. Each fixture's refused
# twin is in fixtures/negative/twins (negative/refused_twins.sh).
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/library_values.XXXXXX")

fail() {
    echo "$1" >&2
    [ ! -e "$run/report" ] || cat "$run/report" >&2
    exit 1
}

# values <fixture> <model> <output> <standard>...: the fixture verifies in each
# standard, resting on the library model named, and prints the output.
values() {
    local fixture="$1" model="$2" output="$3" standard expected line
    shift 3
    for standard in "$@"; do
        "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/$fixture.cpp" -o "$run/$fixture" \
            --cppl-trust-report "--cppl-emit-projection=$run/$fixture.runtime.cpp" > "$run/report" ||
            fail "$fixture is refused in $standard"
        expected=$(grep -c '^[[:space:]]*verified ' "$FIXTURES/$fixture.cpp")
        for line in "^Function contracts proven: +$expected\$" "rests on the $model model" \
            '^Unresolved obligations: +0$' '^Trusted external axioms: +0$' '^Trusted solvers: +0$'; do
            grep -Eq -- "$line" "$run/report" || fail "$fixture in $standard: the report does not state: $line"
        done
        [ "$("$run/$fixture")" = "$output" ] || fail "$fixture in $standard printed: $("$run/$fixture")"
        "$CLANG" "-std=$standard" -x c++-cpp-output "$run/$fixture.runtime.cpp" -o "$run/$fixture.erased"
        [ "$("$run/$fixture.erased")" = "$output" ] || fail "$fixture erased in $standard printed otherwise"
    done
}

# SPEC: STDOBL-043, STDMODEL-010
values least_and_greatest std::max '4 -3 0 100 9 2 0 4' c++17 c++20 c++23 c++26
values midpoints std::midpoint '4 2147483646 7 3' c++20 c++23 c++26

# SPEC: STDMODEL-003, STDMODEL-004, STDMODEL-005
values optional_values std::optional $'4 3 1 1 0 6 8 5\n2 2.5 4 1 0 0' c++17 c++20 c++23 c++26
values payload_writes std::optional $'5 7 2 8 9 12\n6 11 10' c++17 c++20 c++23 c++26
values expected_values std::expected '4 0 1 1 0 6' c++23 c++26
values expected_members std::expected '9 7 7 4' c++23 c++26
values sum_member_calls std::optional '0' c++17 c++20 c++23 c++26
values sum_members std::optional $'4 7 7 8 6\n9 12 7 3\n11 10 17' c++17 c++20 c++23 c++26

# SPEC: STDMODEL-001, CONSTRUCT-112
values product_values std::pair $'7 3 9 6 0 1\n2 4 6 8 5\n9 2 6' c++17 c++20 c++23 c++26
values product_equality std::array $'1 0 1 1\n9 6 1 0' c++17 c++20 c++23 c++26

# SPEC: STDMODEL-003, STDOBL-022, STDOBL-023, CONSTRUCT-044
values library_order std::optional '1 1 1 1 0' c++17 c++20 c++23 c++26
grep -Eq '^Library-model-dependent claims: +6$' "$run/report"
grep -Eq '^Call preconditions proven: +4$' "$run/report"
for model in std::array std::tuple std::pair; do
    grep -Fq "rests on the $model model" "$run/report"
done

echo 'library values verified against their models, with the runtime programs unchanged'
