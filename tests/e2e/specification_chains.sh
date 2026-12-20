#!/usr/bin/env bash
# SPEC: SPECEXPR-002, ARITH-010, EXPR-016, BOUNDARYEX-001
# Long chains of a specification's connectives whose operands owe
# definedness, verified and run (fixtures/specification_chains.cpp).
#
# A connective owes its first operand's definedness whatever the outcome and
# its second's where the first selects it. Each once restated its first
# operand whole, requirement and all, in both what it states and what it
# requires, so every level of a chain doubled it: eighteen guarded disjuncts
# in one postcondition made the compiler allocate until it aborted with
# std::bad_alloc. A connective now restates its first operand's truth alone,
# and every chain here, `||`, `&&`, the two alternating and `?:`, verifies
# under a memory and CPU cap in each standard. The operands left undefined
# where no earlier operand selects them verify too; their twins, undefined
# where they are reached, are negative/specification_chains.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/specification-chains.XXXXXX")

# 3 GiB of address space and 60 s of CPU: far more than these chains need, and
# far less than the doubled ones took. An instrumented build reserves its
# shadow memory up front and cannot start under an address-space cap, and some
# hosts refuse to set one; there the CPU cap alone bounds each compile.
memory_kib=3145728
if ! (ulimit -v "$memory_kib" && "$CPPL" --cppl-version > /dev/null 2>&1); then
    memory_kib=
fi

capped() {
    (
        if [ -n "$memory_kib" ]; then
            ulimit -v "$memory_kib"
        fi
        ulimit -t 60 2> /dev/null || true
        exec "$@"
    )
}

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    status=0
    capped "$CPPL" "-std=$standard" "$FIXTURES/specification_chains.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report" 2>&1 || status=$?
    if [ "$status" -ne 0 ]; then
        echo "the chains were not verified in $standard (status $status)" >&2
        cat "$run/report" >&2
        exit 1
    fi
    expect '^Function contracts proven: +8$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    # SPEC: ERASE-003
    if grep -Eq '\b(verified|ensures|expects|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo "long chains of guarded connectives verified in moments, with the runtime program unchanged"
