#!/usr/bin/env bash
# SPEC: SPECEXPR-002, ARITH-010
# The refused twins of fixtures/term_short_circuits.cpp: a term's `&&` or `||`
# whose second operand is undefined where the first selects it. Guarding the
# second operand by the first's outcome asks what C++ evaluates and no less, so
# each is refused for its contract in every standard. The programs are written here, so that the sweeps over every refused
# fixture (negative/erasure.sh) stay as they were.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/term-short-circuits.XXXXXX")

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then
        cat "$2" >&2
    fi
    exit 1
}

# refuse <name>: the program on standard input is refused for its contract in
# every standard, with no program written and nothing described as proven.
refuse() {
    local name="$1" standard status
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    for standard in c++17 c++20 c++23 c++26; do
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
            status=$?
        [ "$status" -eq 1 ] || fail "$name ($standard) ended with status $status, which is not a refusal" "$run/$name.log"
        [ ! -e "$run/$name" ] || fail "a program was produced for $name ($standard)"
        if grep -qE 'PROVEN|C\+\+L Trust Report' "$run/$name.log"; then
            fail "$name ($standard) was described as proven" "$run/$name.log"
        fi
        grep -qF 'does not satisfy its contract' "$run/$name.log" ||
            fail "$name ($standard) was not refused for its contract" "$run/$name.log"
    done
}

# SPEC: EXPR-020, ARITH-010. Both operands must be defined even when
# the first value goes unused. The second case loses the result of the
# division on the outer comma, and the third uses it on the right.
refuse discarded_quotient <<'CPP'
verified unsigned identity(unsigned x) ensures ((1u / x, result) == x) { return x; }
CPP

refuse nested_discard <<'CPP'
verified unsigned identity(unsigned x) ensures (((0u, 1u / x), result) == x) { return x; }
CPP

refuse right_quotient <<'CPP'
verified unsigned identity(unsigned x) ensures ((x, 1u / x) == (x, 1u / x)) { return x; }
CPP

refuse discarded_signed_sum <<'CPP'
verified int identity(int x) ensures ((x + 1, result) == x) { return x; }
CPP

# Each second operand compares a value with itself, so whatever value the core
# gives an operation that overflows or divides by zero, only its definedness
# makes the contract false.

# Beneath `!`: the sum is formed where `w` is positive, and passes int64 at 1.
refuse negated_conjunct <<'CPP'
#include <cstdint>
verified int reached(std::int64_t w)
    ensures (!(w > 0 && INT64_MAX + w != INT64_MAX + w))
{
    return 0;
}
CPP

# Compared with the result: `&&` forms the sum where `w` is positive.
refuse compared_conjunct <<'CPP'
#include <cstdint>
verified bool reached(std::int64_t w)
    ensures (result == (w > 0 && INT64_MAX + w == INT64_MAX + w))
{
    return w > 0;
}
CPP

# `||` forms the sum where `w` is not negative.
refuse compared_disjunct <<'CPP'
#include <cstdint>
verified bool reached(std::int64_t w)
    ensures (result == (w < 0 || INT64_MAX + w == INT64_MAX + w))
{
    return true;
}
CPP

# The quotient is formed where its divisor is zero.
refuse guarded_by_the_wrong_test <<'CPP'
verified int reached(int a, int b)
    ensures (!(a == 0 && b / a != b / a))
{
    return 0;
}
CPP

echo "a term's && or || whose second operand is undefined where it is reached is refused"
