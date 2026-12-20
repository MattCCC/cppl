#!/usr/bin/env bash
# SPEC: SPECEXPR-002, ARITH-010, ARITH-015
# `&&` and `||` as values inside a specification's term, verified and run
# (fixtures/term_short_circuits.cpp): beneath `!`, compared with a result,
# guarding a quotient, and naming a subtraction's overflow by sums formed only
# where they fit, beside `__builtin_sub_overflow` and a struct's default
# member values. Each second operand owes its definedness only where the first
# selects it, as C++ evaluates it; every contract is proven in each standard,
# the program checks what each function computes, and the erased program,
# compiled by Clang alone, runs the same. The twins whose second operand is
# reached where it is undefined are negative/term_short_circuits.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/term-short-circuits.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/term_short_circuits.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report" 2>&1 || {
        echo "the fixture was not verified in $standard" >&2
        cat "$run/report" >&2
        exit 1
    }
    expect '^Function contracts proven: +6$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    if grep -Eq '\b(verified|ensures|expects|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    grep -Fq '__builtin_sub_overflow(seen, wanted, &gap)' "$run/runtime.cpp" || {
        echo 'the runtime program lost the checked subtraction' >&2
        exit 1
    }
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"

    # SPEC: EXPR-020, ARITH-010, ERASE-003
    "$CPPL" "-std=$standard" "$FIXTURES/specification_comma.cpp" -o "$run/with-comma" \
        --cppl-trust-report "--cppl-emit-projection=$run/comma.cpp" > "$run/report" 2>&1 || {
        cat "$run/report" >&2
        exit 1
    }
    expect '^Laws proven: +1$'
    expect '^Function contracts proven: +1$'
    expect '^Unresolved obligations: +0$'
    "$run/with-comma"
    if grep -Eq '\b(law|verified|ensures|expects)\b|1u / x' "$run/comma.cpp"; then
        echo 'an erased comma operand reached the program' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/comma.cpp" -o "$run/without-comma"
    "$run/without-comma"
done
echo "a term's && and || owe their second operand's definedness where the first selects it"
