#!/usr/bin/env bash
# Fold expressions and pack expansions in verified function templates, verified
# and run (SPEC.md 42; G.9; G.10 TEMPLATE-004).
#
# Every specialization in fixtures/fold_expressions.cpp is checked with its
# contract instantiated at its own pack, over the operations Clang expanded the
# folds and expansions to; each is one step inside the claim its twin in
# fixtures/negative/fold_*.cpp makes. The counts are asserted because a
# specialization passed over would otherwise look like one that was proven. The
# program then runs and checks the values its contracts state; the erased
# program, compiled by Clang alone, runs the same, with every fold and expansion
# as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/fold-expressions.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/fold_expressions.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: TEMPLATE-001, TEMPLATE-003, TEMPLATE-004, COVERAGE-061, COVERAGE-070
    # One contract for each specialization `main` instantiates, and one for
    # `sum`; `from_array` rests on the std::array model.
    expect '^Function contracts proven: +34$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +33$'
    expect '^Library-model-dependent claims: +1$'
    expect '^  contract of from_array '
    # `forwarded`, `doubled` and `consume_all` owe a precondition for each
    # element their expansion passes.
    expect '^Call preconditions proven: +6$'
    # Each subtraction of `left_difference` and `right_difference`, each
    # addition of `signed_total` at its two elements, and the count of each
    # shift of `shifted`.
    expect '^Defined operations proven: +8$'
    expect '^Loop invariants proven: +4$'
    expect '^Loop measures proven: +1$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: RUNTIMECHECK-009, ERASE-003
    # The folds and expansions are the program's own, unchanged, and nothing
    # checks them. Only the fixture's own text is searched: the standard
    # headers it includes are not the program's.
    awk '/^# [0-9]+ "/ { own = index($0, "fold_expressions.cpp\"") > 0; next } own { print }' \
        "$run/runtime.cpp" > "$run/own.cpp"
    for written in 'return (... - values);' 'return (values - ...);' 'return (values + ... + 0);' \
        'return ((values < 100u) && ...);' 'return ((values == 0u) || ...);' 'if (((values > 0u) && ...)) {' \
        'return (1u << ... << counts);' '((total += values), ...);' 'return ((count += rest), ...);' \
        '(consume(values), ...);' \
        '((best = Rest > best ? Rest : best), ...);' 'return sum(values...);' 'return sum((values * 2u)...);' \
        'const unsigned all[] = {first, rest...};' 'return {first, rest...};' \
        'const std::array<unsigned, sizeof...(Values)> all{values...};' 'return sizeof...(values);' \
        'return first + total(rest...);'; do
        if ! grep -Fq -e "$written" "$run/own.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/own.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'fold expressions and pack expansions verified per specialization, with the runtime program unchanged'
