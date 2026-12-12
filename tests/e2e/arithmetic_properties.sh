#!/usr/bin/env bash
# The verifier's decision on each operation against the host's (SPEC.md
# ARITH-005 to ARITH-008, DEFINEDBEHAVIOR-001 to DEFINEDBEHAVIOR-005).
#
# tests/property/arithmetic_oracle.cpp writes one function per operation, over
# the edges of every integer type and values drawn from a seed, and decides from
# the host compiler's own promotions, checked builtins, division, shifts and
# bitwise operators, and from the standard's words for the language mode,
# whether the operation is defined and what it computes. Every function it calls
# defined must verify, and the program must compute, at runtime and after
# erasure, the value each contract states; every function it calls undefined
# must be refused for its definedness, and for nothing else. It runs once for
# C++17 and once for C++20, whose shifts differ, the two side by side in
# directories of their own (support/parallel.sh). The seed is printed; set
# CPPL_ARITHMETIC_SEED to replay one.
set -euo pipefail
CPPL="$1"
WORK="$3"
CLANG="$4"
ORACLE="$5"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/arithmetic-properties.XXXXXX")
seed="${CPPL_ARITHMETIC_SEED:-20260926}"

fail() {
    echo "seed $seed ($standard): $1" >&2
    shift
    for log in "$@"; do
        grep -E 'error' "$log" | head -20 >&2 || true
    done
    exit 1
}

# refused <base>: every function <base>.names lists is refused for its
# definedness, and nothing in <base>.cpp for anything else.
refused() {
    local base="$1" status=0 name errors
    "$CPPL" "-std=$standard" "$base.cpp" -o "$base" > "$base.log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$base" ]; then
        fail "an operation in $(basename "$base").cpp was accepted"
    fi
    while IFS= read -r name; do
        if ! grep -qF "an operation in verified function '$name' is not shown to have defined behavior" "$base.log"; then
            fail "'$name' was not refused for its definedness" "$base.log"
        fi
    done < "$base.names"
    if errors=$(grep -E 'error' "$base.log") && grep -vqF 'is not shown to have defined behavior' <<< "$errors"; then
        fail "an operation in $(basename "$base").cpp was refused for another reason" "$base.log"
    fi
}

# against <standard>: the oracle's programs for the standard, compiled and run.
against() {
    local standard="$1"
    local out="$run/$standard"
    mkdir -p "$out"
    "$ORACLE" "$seed" "$standard" "$out"

    # SPEC: ARITH-005, ARITH-006, ARITH-007, ARITH-008, EXPR-009, COVERAGE-011
    if ! "$CPPL" "-std=$standard" "$out/defined.cpp" -o "$out/defined" --cppl-trust-report \
        "--cppl-emit-projection=$out/defined.runtime.cpp" > "$out/defined.report" 2> "$out/defined.log"; then
        fail "an operation the host defines was refused" "$out/defined.log"
    fi
    grep -Eq '^Unresolved obligations: +0$' "$out/defined.report" || fail "an obligation was left unresolved"
    "$out/defined" || fail "a verified function computed, at runtime, another value than its contract states"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$out/defined.runtime.cpp" -o "$out/erased"
    "$out/erased" || fail "the erased program computed another value"

    # SPEC: DEFINEDBEHAVIOR-001, DEFINEDBEHAVIOR-002, DEFINEDBEHAVIOR-003, DEFINEDBEHAVIOR-004, DEFINEDBEHAVIOR-005
    refused "$out/undefined"

    # SPEC: ARITH-008, DEFINEDBEHAVIOR-005
    # Before C++20 some shifts are defined with a value the implementation
    # chooses: a signed `>>` of a negative value, and a signed `<<` whose
    # product only the unsigned type holds, converted back. C++L owes that a
    # conversion to a signed type keeps its value in every mode (ARITH-008), and
    # owes the same of these shifts, so each is refused for its definedness
    # although C++17 defines it. From C++20 there are none.
    if [ -s "$out/implementation.names" ]; then
        refused "$out/implementation"
    elif ! "$CPPL" "-std=$standard" "$out/implementation.cpp" -o "$out/implementation" \
        > "$out/implementation.log" 2>&1; then
        fail "a program with no implementation-defined shift was refused" "$out/implementation.log"
    fi
    echo "seed $seed ($standard): $(grep -c . "$out/undefined.names") undefined operations refused," \
        "$(grep -c . "$out/implementation.names" || true) implementation-defined shifts refused, and every defined" \
        "one verified with its value"
}

cases_begin "$run/cases"
for standard in c++17 c++20; do
    case_run against "$standard"
done
cases_end
