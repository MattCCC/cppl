#!/usr/bin/env bash
# Products of unknowns, squares, and division by a positive divisor, verified
# and run (SPEC.md 29; KERNEL.md 12).
#
# Every bound in fixtures/nonlinear_arithmetic.cpp is proven from lemmas the
# automation builds and the kernel checks, one step inside the claim its twin in
# fixtures/negative/nonlinear_*.cpp makes. The program then runs and checks the
# values its contracts state; the erased program, compiled by Clang alone, runs
# the same. Verification adds no check: every product reaches the runtime
# program exactly as written.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nonlinear-arithmetic.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: ARITH-006, ARITH-007. Reverse a product order and compare
    # quantities divided by a literal that occurs only in the conclusion.
    "$CPPL" "-std=$standard" "$FIXTURES/ordered_arithmetic.cpp" -o "$run/ordered" \
        --cppl-trust-report "--cppl-emit-projection=$run/ordered.cpp" > "$run/report"
    expect '^Function contracts proven: +5$'
    expect '^  assumption-free: +5$'
    expect '^Unresolved obligations: +0$'
    "$run/ordered"
    "$CLANG" "-std=$standard" -O2 "$run/ordered.cpp" -o "$run/ordered-erased"
    "$run/ordered-erased"

    "$CPPL" "-std=$standard" "$FIXTURES/nonlinear_arithmetic.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    # SPEC: ARITH-003, ARITH-006, ARITH-007
    expect '^Function contracts proven: +24$'
    expect '^  partial correctness only: +0$'
    expect '^  assumption-free: +24$'
    expect '^Call preconditions proven: +1$'
    expect '^Defined operations proven: +19$'
    expect '^Loop invariants proven: +8$'
    expect '^Loop measures proven: +1$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    expect '^Formal core version: +cppl-core-0\.19\.0$'
    "$run/program"

    # SPEC: RUNTIMECHECK-009, ERASE-003
    # The operations are the program's own, unchanged, and nothing checks them.
    for written in 'return x * y;' 'return b * a;' 'return width * height;' 'return area(width, height) * depth;' \
        'return x * x;' 'return x * x + y;' 'return x * x * x;' 'return x * y * z;' \
        'return a * c <= b * c;' 'return 100u * x * y;' 'last = i * i;' 'return x / 2u;' 'return x / 4;' \
        'return x % y;'; do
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
echo 'products, squares and divisions verified, with the runtime program unchanged'
