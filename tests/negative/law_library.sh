#!/usr/bin/env bash
# SPEC: LAW-001, LAW-002
# The standard property Laws (stdlib/include/cppl/laws.hpp) of functions that do
# not have the property. Each is refused as an unproven Law, one compile each,
# and the compiler names values that falsify it. The functions that have the
# properties are proven in e2e/law_library.sh.
set -euo pipefail

cppl=$1
work=$3
root=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$work"
cd "$(mktemp -d "$work/laws.XXXXXX")"

fail() {
    echo "$1" >&2
    exit 1
}

cat > functions.hpp << 'CPP'
#pragma once
#include <cppl/laws.hpp>

pure unsigned subtract(unsigned a, unsigned b) {
    return a - b;
}
pure unsigned add_one(unsigned v) {
    return v + 1u;
}
pure unsigned twice(unsigned v) {
    return v + v;
}
pure bool less(int a, int b) {
    return a < b;
}
pure bool at_most(int a, int b) {
    return a <= b;
}
pure bool differs(int a, int b) {
    return a != b;
}
pure bool is_negative(int v) {
    return v < 0;
}
pure bool is_nonpositive(int v) {
    return v <= 0;
}
pure unsigned add_seven(unsigned v) {
    return v + 7u;
}
pure unsigned sub_six(unsigned v) {
    return v - 6u;
}
CPP

# refuse <law> <macro use>: the Law is refused as not proven, with a
# counterexample, and the compile fails.
refuse() {
    local law="$1" use="$2"
    printf '#include "functions.hpp"\n\n%s;\n' "$use" > "$law.cpp"
    if "$cppl" -std=c++20 "-I$root/stdlib/include" -I. -c "$law.cpp" -o "$law.o" > "$law.log" 2>&1; then
        fail "the property Law '$law' of a function without the property was accepted"
    fi
    grep -Fq "law '$law' is not proven" "$law.log" ||
        fail "'$law' was not refused as an unproven Law: $(cat "$law.log")"
    grep -Fq "counterexample: the goal is false when" "$law.log" ||
        fail "no values falsifying '$law' were named: $(cat "$law.log")"
}

# Subtraction neither commutes nor associates, and adding one changes a value
# applied to it twice.
refuse subtract_commutes 'CPPL_LAW_COMMUTATIVE(subtract_commutes, unsigned, subtract)'
refuse subtract_associates 'CPPL_LAW_ASSOCIATIVE(subtract_associates, unsigned, subtract)'
refuse add_one_idempotent 'CPPL_LAW_IDEMPOTENT(add_one_idempotent, unsigned, add_one)'
# Doubling wraps, so it is not monotone over every unsigned value, nor does it
# keep [0, 1000].
refuse twice_monotone 'CPPL_LAW_MONOTONE(twice_monotone, unsigned, twice)'
refuse twice_keeps_0_to_1000 'CPPL_LAW_PRESERVES_BOUNDS(twice_keeps_0_to_1000, unsigned, twice, 0u, 1000u)'
# < is not reflexive, <= is not symmetric and != is not transitive.
refuse less_reflexive 'CPPL_LAW_REFLEXIVE(less_reflexive, int, less)'
refuse at_most_symmetric 'CPPL_LAW_SYMMETRIC(at_most_symmetric, int, at_most)'
refuse differs_transitive 'CPPL_LAW_TRANSITIVE(differs_transitive, int, differs)'
# A negative value is also nonpositive.
refuse negative_nonpositive_exclusive \
    'CPPL_LAW_EXCLUSIVE(negative_nonpositive_exclusive, int, is_negative, is_nonpositive)'
# Subtracting six does not undo adding seven, and doubling is not adding one.
refuse seven_six_round_trip 'CPPL_LAW_ROUND_TRIP(seven_six_round_trip, unsigned, add_seven, sub_six)'
refuse twice_is_add_one 'CPPL_LAW_EQUIVALENT(twice_is_add_one, unsigned, twice, add_one)'
