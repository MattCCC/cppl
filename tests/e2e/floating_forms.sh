#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-003, FLOAT-004, CONSTRUCT-044, CONSTRUCT-106, CONSTRUCT-107, COVERAGE-012
# Floating values wherever a scalar is initialized, held, converted or updated:
# members, constructors, constants, thread-local variables, braced
# initializers, lambda captures, handlers, optionals, vectors, range-based
# loops, ghosts, updates computed in another type, conversions to `bool` and
# three-way comparisons. Every contract and every defined operation is proven
# with nothing unresolved in each language mode, and the program and its
# erasure print what was proven. The refused counterparts are driven by
# `negative/floating_forms.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-forms.XXXXXX")
expected='1.50 1 0.75 3.00 1 2.00
1 0 1 0
1.10 10 3.50 2.00
1 0.50 2.00 3.50 1 1 0.75
1 0 0 1'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/floating_forms.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +22$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    test "$("$run/program")" = "$expected"
    grep -Fq 'f += 0.1;' "$run/runtime.cpp"
    grep -Fq 'n *= 1.5;' "$run/runtime.cpp"
    if grep -Fq 'double before' "$run/runtime.cpp"; then
        echo "a ghost reached the program in $standard" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'floating values proven wherever a scalar is initialized, held, converted or updated, in every language mode'
