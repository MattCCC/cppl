#!/usr/bin/env bash
# Bounds through a quotient by an unknown divisor, and a power of ten a loop
# invariant states as a table, verified and run (RFC 0033; KERNEL.md 11, 12).
#
# Every operation in fixtures/quotient_bounds.cpp is shown to stay within its
# type by the integer lemma table's rows, which the kernel checks, and by cases
# on the table an invariant states, one step inside the claim its twin in
# fixtures/negative/quotient_*.cpp or power_of_ten_*.cpp makes. The program
# then runs and checks the values its contracts state; the erased program,
# compiled by Clang alone, runs the same. Verification adds no check: every
# product and quotient reaches the runtime program exactly as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/quotient-bounds.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/quotient_bounds.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" "--cppl-emit-evidence=$run/evidence" > "$run/report"
    # SPEC: ARITH-006, ARITH-007, DEFINEDBEHAVIOR-001, LOOP-001
    expect '^Function contracts proven: +16$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +16$'
    expect '^Defined operations proven: +64$'
    expect '^Loop invariants proven: +2$'
    expect '^Loop measures proven: +1$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    expect '^Formal core version: +cppl-core-0\.18\.0$'
    "$run/program"

    # The evidence of the power-of-ten table stays far within the 4194304 forms
    # a document may hold: each case cites the invariant's clauses by the
    # hypotheses the analysis supposed, not through every conjunction above
    # them, which alone would take it to the limit.
    forms=$(tr -cd '(' < "$run/evidence" | wc -c)
    if [ "$forms" -gt 1000000 ]; then
        echo "the evidence holds $forms forms, past the 1000000 expected" >&2
        exit 1
    fi

    # SPEC: RUNTIMECHECK-009, ERASE-003
    # The operations are the program's own, unchanged, and nothing checks them.
    for written in 'product = x * y;' 'x > INT64_MAX_VALUE / y' 'x < INT64_MIN_VALUE / y' 'y < INT64_MIN_VALUE / x' \
        'x < INT64_MAX_VALUE / y' 'return doubled >= divisor ? truncated + 1 : truncated;' \
        'return doubled <= -divisor ? truncated - 1 : truncated;' 'power = power * 10;' \
        'return value < 0 ? truncated - 1 : truncated + 1;' 'return value / divisor * divisor;' 'return value / divisor - 1;' 'return value / divisor + 1;' \
        'return count * factor;' 'return value / whole * part;' 'return part * (value / whole);' \
        'return value / more;'; do
        if ! grep -Fq -e "$written" "$run/runtime.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|invariant|decreases|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'checked multiplication, rounded quotients and a power-of-ten table verified, with the runtime program unchanged'
