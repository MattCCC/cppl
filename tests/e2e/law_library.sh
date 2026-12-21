#!/usr/bin/env bash
# SPEC: LAW-001
# The standard property Laws (stdlib/include/cppl/laws.hpp). Given functions
# that have its property, each macro declares a Law the compiler proves. The
# source stays an ordinary C++ program, which compiles and runs. The functions
# without the property are refused in negative/law_library.sh.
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

cat > holds.cpp << 'CPP'
#include <cppl/laws.hpp>

pure int max_of(int a, int b) {
    return a < b ? b : a;
}
pure unsigned clamp_to_100(unsigned v) {
    return v < 100u ? v : 100u;
}
pure unsigned twice(unsigned v) {
    return v + v;
}
pure unsigned times_two(unsigned v) {
    return v * 2u;
}
pure bool at_most(int a, int b) {
    return a <= b;
}
pure bool same_sign(int a, int b) {
    return (a < 0) == (b < 0);
}
pure bool is_negative(int v) {
    return v < 0;
}
pure bool is_positive(int v) {
    return v > 0;
}
pure unsigned add_seven(unsigned v) {
    return v + 7u;
}
pure unsigned sub_seven(unsigned v) {
    return v - 7u;
}

type Below1000 = unsigned where (self < 1000u);

CPPL_LAW_COMMUTATIVE(max_commutes, int, max_of);
CPPL_LAW_ASSOCIATIVE(max_associates, int, max_of);
CPPL_LAW_IDEMPOTENT(clamp_idempotent, unsigned, clamp_to_100);
CPPL_LAW_MONOTONE(clamp_monotone, unsigned, clamp_to_100);
CPPL_LAW_MONOTONE(twice_monotone_below_1000, Below1000, twice);
CPPL_LAW_REFLEXIVE(at_most_reflexive, int, at_most);
CPPL_LAW_SYMMETRIC(same_sign_symmetric, int, same_sign);
CPPL_LAW_TRANSITIVE(at_most_transitive, int, at_most);
CPPL_LAW_EXCLUSIVE(sign_exclusive, int, is_negative, is_positive);
CPPL_LAW_ROUND_TRIP(seven_round_trip, unsigned, add_seven, sub_seven);
CPPL_LAW_EQUIVALENT(twice_is_times_two, unsigned, twice, times_two);
CPPL_LAW_PRESERVES_BOUNDS(clamp_keeps_0_to_1000, unsigned, clamp_to_100, 0u, 1000u);

int main() {
    return max_of(1, 2) == 2 && twice(3u) == 6u && sub_seven(add_seven(5u)) == 5u ? 0 : 1;
}
CPP

"$cppl" check --cppl-json -std=c++20 "-I$root/stdlib/include" holds.cpp > holds.json 2> holds.err ||
    fail "a property Law of a function that has the property was refused: $(cat holds.err)"

# Each Law by name, as the claim the compiler records, and proven. Only the
# top-level "claims" list is read: obligations name subjects too.
awk '/^  "/ { in_claims = /^  "claims":/ }
     in_claims && /"subject":/ { subject = $2 }
     in_claims && /"status":/ { print subject, $2 }' holds.json | tr -d '",' > claims
for law in max_commutes max_associates clamp_idempotent clamp_monotone twice_monotone_below_1000 \
    at_most_reflexive same_sign_symmetric at_most_transitive sign_exclusive seven_round_trip \
    twice_is_times_two clamp_keeps_0_to_1000; do
    grep -qx "$law PROVEN" claims || fail "the Law '$law' is not recorded as proven: $(cat claims)"
done
[ "$(wc -l < claims)" -eq 12 ] || fail "the macros declared other claims than the twelve Laws: $(cat claims)"

# The Laws erase: the program compiles and runs as written.
"$cppl" -std=c++20 "-I$root/stdlib/include" holds.cpp -o holds 2> build.err ||
    fail "the program declaring the Laws did not compile: $(cat build.err)"
./holds || fail "the program declaring the Laws does not run as written"
