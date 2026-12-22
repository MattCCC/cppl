#!/usr/bin/env bash
# SPEC: EXPR-016, SPECEXPR-002, SPECEXPR-007, SPECEXPR-008, ARITH-010, BOOL-002
# An operand of `||` in a specification must itself be well-defined (SPEC.md
# EXPR-016): short-circuiting cannot hide an undefined operand, and neither
# can the other disjunct's truth (SPECEXPR-002).
#
# A specification's `A || B` owes A's operations defined whatever B states,
# and B's where A fails (ARITH-010, BOUNDARYEX-001); an implication owes its
# premise's defined whatever it concludes, so an undefined premise never makes
# the implication hold vacuously (GRAMMAR.md 29). The accepted side, where
# the route selects an operation, is fixtures/signed_arithmetic.cpp
# (`predecessor_unless_least`). The programs are written here, so that the
# sweeps over every refused fixture (negative/erasure.sh) stay as they were.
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

# The premise divides by a value that may be zero, and is false wherever it
# is defined.
printf '%s\n' \
    'verified unsigned in_clause(unsigned x, unsigned y)' \
    '    ensures (x / y > x ==> result == 0u)' \
    '{' \
    '    return 1u;' \
    '}' > "$run/premise_division.cpp"

# The premise divides by a value that may be zero, and its other conjunct
# makes it false, by linear arithmetic alone, wherever the division is defined:
# only the premise's own definedness, owed whatever it concludes, refuses it.
printf '%s\n' \
    'verified unsigned in_clause(unsigned y)' \
    '    ensures ((7u / y == 7u && y == 0u) ==> result == 0u)' \
    '{' \
    '    return 1u;' \
    '}' > "$run/premise_contradicted.cpp"

# The premise divides by a value that may be zero, and the conclusion holds
# whatever the premise states: only the premise's own definedness, owed
# whatever it concludes, refuses it.
printf '%s\n' \
    'verified unsigned in_clause(unsigned x, unsigned y)' \
    '    ensures (x / y > x ==> result == 1u)' \
    '{' \
    '    return 1u;' \
    '}' > "$run/premise_concluded.cpp"

refuse() {
    local name="$1"
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?
    if [ "$status" -eq 0 ] || grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was proven though an operand it must evaluate may be undefined" >&2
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
refuse premise_division
refuse premise_contradicted
refuse premise_concluded

echo 'an undefined first operand of a specification disjunction or implication is refused'
