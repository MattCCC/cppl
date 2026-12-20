#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-003
# Claims true of one arm of a floating selection only, and an operation one arm
# evaluates under a condition that does not define it, are refused at their
# functions, and nothing is described as proven. The accepted counterpart is
# `fixtures/floating_selections.cpp`, driven by `e2e/floating_selections.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-selections.XXXXXX")
log="$run/selections.log"
fail() {
    echo "$1" >&2
    cat "$log" >&2
    exit 1
}
for standard in c++17 c++20 c++23 c++26; do
    if "$CPPL" "-std=$standard" -ffp-contract=off --cppl-trust-report "$FIXTURES/negative/floating_selections.cpp" \
        -o "$run/program" > "$log" 2>&1; then
        fail "floating_selections.cpp was accepted in $standard"
    fi
    [ ! -e "$run/program" ] || fail "a program was produced in $standard"
    ! grep -qE 'PROVEN|C\+\+L Trust Report' "$log" || fail "something was described as proven in $standard"
    for name in branched chosen accumulated larger tested; do
        grep -Eq "error \[(kernel-rejection|proof-failure)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" \
            "$log" || fail "'$name' was not refused for its false claim in $standard"
    done
    grep -q "an operation in verified function 'inverse' is not shown to have defined behavior: floating division by zero" "$log" ||
        fail "'inverse' did not owe its divisor on the arm that divides in $standard"
    grep -q "an operation in verified function 'ghost_divisor' is not shown to have defined behavior: floating division by zero" "$log" ||
        fail "the unused ghost did not owe its false arm's division in $standard"
    grep -q "ghost_choices.*does not hold on entry" "$log" ||
        fail "the invariant was not checked on both ghost paths in $standard"
done

# Erasure checks both arms before the proof chooses a path (GHOST-001).
cat > "$run/effect.cpp" <<'CPP'
verified int hidden(bool b)
    expects (b)
    ensures (result == 3)
{
    double x = 1.0;
    ghost double g = b ? 2.0 : ++x;
    return 3;
}
CPP
if "$CPPL" -std=c++20 -ffp-contract=off -c "$run/effect.cpp" -o "$run/effect.o" > "$log" 2>&1; then
    fail 'an effect in a discarded ghost arm was accepted'
fi
grep -q "the initializer of ghost 'g' has an increment or decrement" "$log" ||
    fail 'the discarded arm was not checked for observable effects'
test ! -e "$run/effect.o"
echo 'claims true of one selected floating value only refused, and each arm owing what it evaluates'
