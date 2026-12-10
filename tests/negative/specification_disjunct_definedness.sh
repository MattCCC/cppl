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
# accepted today and must be refused. The programs are written here rather
# than under fixtures/negative/, so that the sweeps over every refused fixture
# (negative/erasure.sh) do not fail for the same defect a second time; once it
# is fixed they belong there.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/specification-disjunct-definedness.XXXXXX")

# The left operand of `||` shifts by a count nothing bounds.
printf '%s\n' \
    'verified unsigned in_clause(unsigned x, int k)' \
    '    ensures (result == (x >> k) || result == 0u)' \
    '{' \
    '    return 0u;' \
    '}' > "$run/disjunct_shift.cpp"

# The left operand of `||` divides by a value that may be zero.
printf '%s\n' \
    'verified unsigned in_clause(unsigned x, unsigned y)' \
    '    ensures (result == x / y || result == 0u)' \
    '{' \
    '    return 0u;' \
    '}' > "$run/disjunct_division.cpp"

refuse() {
    local name="$1"
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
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

refuse disjunct_shift
refuse disjunct_division

echo 'an undefined operand of a specification disjunction is refused'
