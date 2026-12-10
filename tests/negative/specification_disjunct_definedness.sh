#!/usr/bin/env bash
# SPEC: EXPR-016, SPECEXPR-002, ARITH-010
# An operand of `||` in a specification must itself be well-defined (SPEC.md
# EXPR-016): short-circuiting cannot hide an undefined operand, and neither
# can the other disjunct's truth (SPECEXPR-002).
#
# KNOWN DEFECT, pinned: this test fails until it is fixed. A specification's
# `A || B` is stated as `(defined(A) && A) || (defined(B) && B)`
# (compiler/obligations/src/definedness.cpp, `specified`), so a body making B
# true proves the clause however undefined A is. Each program below is
# accepted today and must be refused.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/specification-disjunct-definedness.XXXXXX")

refuse() {
    local name="$1"
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?
    if [ "$status" -eq 0 ] || grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was proven though an operand of its '||' may be undefined" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if ! grep -qF "does not satisfy its contract" "$run/$name.log"; then
        echo "$name was not refused for its contract" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

refuse spec_disjunct_shift
refuse spec_disjunct_division

echo 'an undefined operand of a specification disjunction is refused'
