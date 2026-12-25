#!/usr/bin/env bash
# SPEC: SPECEXPR-006, SPECEXPR-003, PURE-005, PURE-008, TERMINATION-006
#
# Contract clauses applying verified pure functions whose bodies the formal
# core does not unfold, refused (SPEC.md SPECEXPR-006). A function is applied
# only once characterized by its contract, and each that is not is refused by
# name where it is applied: one whose loop states no measure, so it may not
# terminate; one whose postcondition does not mention `result`, so it states
# nothing of the value; one that may end by an exception; one calling a
# function that is neither a definition nor characterized, or one writing its
# parameter; one calling a library operation. An application inside a
# quantifier's body is refused by name, and so is a contract applying its own
# function, whose contract is not established before it is stated. A clause
# applying a characterized function rests on that function's contract: one
# that is not proven leaves it unproven, called or not. An application owes the
# function's preconditions where it is evaluated, and the clause states nothing
# of values outside them, so a premise its postcondition cannot meet there
# proves nothing. Applications are one value only at equal arguments, and the
# value is what the contract characterizes, so a false claim is refused as any
# is. Each unit is refused in C++17, C++20, C++23 and C++26. The accepted twins are
# tests/e2e/characterized_applications.sh.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/characterized-applications.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

unit=""
expected=()
first=0
begin() {
    unit="$1"
    expected=()
    : > "$run/$unit.cpp"
}

# at <first> <text>: the line:column of the first of the lines from <first> on
# that holds <text>, and where on it <text> starts.
at() {
    awk -v from="$1" -v text="$2" 'NR >= from && index($0, text) { print NR ":" index($0, text); exit }' \
        "$run/$unit.cpp"
}

# Declarations the cases of a unit share, refused nowhere.
shared() {
    cat >> "$run/$unit.cpp"
}

# case_of <name> <where> <reason>: the case <name> follows on stdin. It is
# refused at the first of its lines that holds <where>, where <where> starts,
# for <reason>.
case_of() {
    local name="$1" where="$2" reason="$3"
    first=$(($(wc -l < "$run/$unit.cpp") + 1))
    cat >> "$run/$unit.cpp"
    expected+=("$unit.cpp:$(at "$first" "$where"): error [$reason")
    [ -n "$name" ]
}

# also <where> <reason>: the case just read is refused at <where> as well.
also() {
    expected+=("$unit.cpp:$(at "$first" "$1"): error [$2")
}

# line_of <text>: the case just read names, where it says @LINE@, the line of
# the first of its lines that holds <text>.
line_of() {
    local last=$((${#expected[@]} - 1)) where
    where=$(at "$first" "$1")
    expected[last]="${expected[last]//@LINE@/${where%%:*}}"
}

# check: the unit is refused in each standard with exactly the errors its
# cases expect.
check() {
    local standard log status diagnostic errors
    echo 'int main() { return 0; }' >> "$run/$unit.cpp"
    for standard in c++17 c++20 c++23 c++26; do
        log="$run/$unit.$standard.log"
        status=0
        (cd "$run" && "$CPPL" "-std=$standard" -c "$unit.cpp" -o "$unit.o") > "$log" 2>&1 || status=$?
        # A refusal is an ordinary failure; a crash or a missing tool is not one.
        [ "$status" -eq 1 ] || { cat "$log" >&2; fail "unit '$unit' ended with status $status in $standard"; }
        [ ! -e "$run/$unit.o" ] || fail "an object was written for unit '$unit' in $standard"
        if grep -qE 'PROVEN|C\+\+L Trust Report' "$log"; then
            cat "$log" >&2
            fail "unit '$unit' was described as proven in $standard"
        fi
        for diagnostic in "${expected[@]}"; do
            grep -qxF -- "$diagnostic" "$log" ||
                { cat "$log" >&2; fail "not refused for the stated reason in $standard: $diagnostic"; }
        done
        errors=$(grep -c 'error \[' "$log")
        [ "$errors" -eq "${#expected[@]}" ] ||
            { cat "$log" >&2; fail "unit '$unit': $errors errors for ${#expected[@]} cases in $standard"; }
    done
    echo "unit '$unit': ${#expected[@]} errors in each standard, each for its stated reason"
}

uncharacterized() {
    echo "unsupported-semantics]: verified function '$1' cannot be stated to the formal core: '$2' is not characterized by its contract, so a specification may not apply it (SPEC.md SPECEXPR-006): $3"
}

unproven() {
    echo "kernel-rejection]: return path '$1 path 1' does not satisfy its contract"
}

# SPEC: SPECEXPR-006, TERMINATION-006, PURE-005
# Functions that are not characterized, each refused where it is applied.
begin uncharacterized

shared <<'CPP'
#include <algorithm>

CPP

case_of unmeasured 'spin(n)' "$(uncharacterized unmeasured spin "its loop at uncharacterized.cpp:@LINE@ states no measure, so its termination is not established (SPEC.md TERMINATION-006)")" <<'CPP'
verified pure int spin(int n)
    expects (n >= 0 && n <= 10)
    ensures (result == n)
{
    int counted = 0;
    while (counted < n)
        invariant (counted >= 0 && counted <= n)
    {
        ++counted;
    }
    return counted;
}

verified int unmeasured(int n)
    expects (n >= 0 && n <= 10)
    ensures (result == spin(n))
{
    return n;
}

CPP
line_of 'while (counted < n)'

case_of unconstrained 'loose(n)' "$(uncharacterized unconstrained loose "its postcondition does not mention 'result', so it states nothing of the value an application would denote")" <<'CPP'
verified pure int loose(int n)
    ensures (n == n)
{
    int chosen = 0;
    if (n > 0) {
        chosen = 1;
    }
    return chosen;
}

verified int unconstrained(int n)
    ensures (result == loose(n) || result != loose(n))
{
    return n;
}

CPP

case_of throwing 'thrower(n)' "$(uncharacterized throwing thrower "it may end by an exception, or evaluate an operand before a call beside it, and only a normal return gives an application a value")" <<'CPP'
verified pure int thrower(int n)
    ensures (result == 1)
{
    if (n == 7) {
        throw 7;
    }
    return 1;
}

verified int throwing(int n)
    ensures (result == thrower(n))
{
    return 1;
}

CPP

# `plain` is verified and terminates, but is not declared pure, and its loop is
# no definition.
case_of impure_callee 'relayed(n)' "$(uncharacterized impure_callee relayed "it calls 'plain', which is neither a definition nor characterized by its contract")" <<'CPP'
verified int plain(int n)
    expects (n >= 0 && n <= 10)
    ensures (result == n)
{
    int counted = 0;
    for (int step = 0; step < n; ++step)
        invariant (step >= 0 && step <= n && counted == step)
        decreases (static_cast<unsigned>(n - step))
    {
        ++counted;
    }
    return counted;
}

verified pure int relayed(int n)
    expects (n >= 0 && n <= 10)
    ensures (result == n)
{
    int kept = 0;
    if (n != 0) {
        kept = plain(n);
    }
    return kept;
}

verified int impure_callee(int n)
    expects (n >= 0 && n <= 10)
    ensures (result == relayed(n))
{
    return n;
}

CPP

case_of writing_callee 'recorded(n)' "$(uncharacterized writing_callee recorded "it calls 'record', which is not characterized by its contract: it may write its parameter 'seen', so an application would have an effect")" <<'CPP'
verified pure int record(int n, int& seen)
    ensures (result == n && seen == n)
{
    seen = n;
    return n;
}

verified pure int recorded(int n)
    ensures (result == n)
{
    int seen = 0;
    const int kept = record(n, seen);
    return kept;
}

verified int writing_callee(int n)
    ensures (result == recorded(n))
{
    return n;
}

CPP

# SPEC: SPECEXPR-006, STDMODEL-013
case_of library_callee 'limited(n)' "$(uncharacterized library_callee limited "it calls the library operation 'std::clamp', which is not established pure or terminating")" <<'CPP'
verified pure int limited(int n)
    ensures (result >= 0 && result <= 9)
{
    int kept = 0;
    if (n > 3) {
        kept = std::clamp(n, 0, 9);
    }
    return kept;
}

verified int library_callee(int n)
    ensures (result == limited(n))
{
    return 0;
}

CPP

# SPEC: SPECEXPR-006, FORALL-001
case_of quantified 'tally(j)' "unsupported-semantics]: verified function 'quantified' cannot be stated to the formal core: 'tally' is applied inside a quantifier's body: an application of a function characterized by its contract is stated by one value of the whole clause, and there its arguments may name the quantifier's binders (SPEC.md SPECEXPR-006)" <<'CPP'
verified pure int tally(int n)
    ensures (result == 1)
{
    int counted = 0;
    if (n >= 0) {
        counted = 1;
    }
    if (n < 0) {
        counted = 1;
    }
    return counted;
}

verified int quantified(int n)
    ensures (result == tally(n) && forall (int j) { tally(j) == 1 })
{
    return 1;
}

CPP

check

# SPEC: SPECEXPR-006
# A contract applying its own function: it is not established before it is
# stated, so the function is never characterized when it is.
begin self_applied

case_of self_applied 'itself(int n)' "unsupported-semantics]: verified function 'itself' cannot be stated to the formal core: its contract applies 'itself', whose contract is not established before this one is stated, so it is not characterized by it (SPEC.md SPECEXPR-006)" <<'CPP'
verified pure int itself(int n)
    ensures (n > 0 ==> result == itself(n - 1))
{
    int value = 0;
    if (n > 0) {
        value = 0;
    }
    return value;
}

CPP

check

# SPEC: SPECEXPR-006, PURE-008, SPECEXPR-002
# What a clause applying a characterized function relies on, and what it does
# not state.
begin reliance

shared <<'CPP'
verified pure int bounded(int k)
    expects (k >= 0)
    ensures (result >= 0 && result == k)
{
    int counted = 0;
    for (int step = 0; step < k; ++step)
        invariant (step >= 0 && step <= k && counted == step)
        decreases (static_cast<unsigned>(k - step))
    {
        ++counted;
    }
    return counted;
}

verified pure int some_even(int x)
    ensures (result == 0 || result == 2)
{
    int chosen = 0;
    if (x > 0) {
        chosen = 2;
    }
    return chosen;
}

verified pure int power_of_two(int k)
    ensures ((k == 2 ==> result == 4) && (k != 2 ==> result == 1))
{
    int power = 1;
    if (k == 2) {
        power = 4;
    }
    return power;
}

CPP

# The callee's own contract is false, so a clause applying it, without ever
# calling it, is not proven either.
case_of unproven_callee '3;' "proof-failure]: return path 'unproven_callee path 1' does not satisfy its contract" <<'CPP'
verified pure int wrong(int k)
    ensures (result == k + 1)
{
    int value = k;
    if (k > 0) {
        value = k;
    }
    return value;
}

verified int unproven_callee(int k)
    expects (k == 2)
    ensures (result == wrong(k))
{
    return 3;
}

CPP
also 'ensures (result == k + 1)' "proof-failure]: verified function 'wrong' does not satisfy its contract"
also 'value;' "proof-failure]: return path 'wrong path 1' does not satisfy its contract"
also 'value;' "proof-failure]: return path 'wrong path 2' does not satisfy its contract"

# `bounded(k)` owes `k >= 0` wherever it is evaluated, even where what the
# clause states of it would hold of any value.
case_of outside_precondition 'k;' "$(unproven outside_precondition)" <<'CPP'
verified int outside_precondition(int k)
    ensures (result == k && bounded(k) == bounded(k))
{
    return k;
}

CPP

# Below 0 nothing is stated of `bounded(k)`: its postcondition, which no value
# meets there, is no premise of the claim.
case_of outside_vacuous '0;' "$(unproven outside_vacuous)" <<'CPP'
verified int outside_vacuous(int k)
    expects (k < 0)
    ensures (result == 1 && (k >= 0 ==> bounded(k) == k))
{
    return 0;
}

CPP

# Applications at arguments not shown equal are not one value.
case_of unequal 'a;' "$(unproven unequal)" <<'CPP'
verified int unequal(int a, int b)
    ensures (result == a && some_even(a) == some_even(b))
{
    return a;
}

CPP

case_of false_value '8;' "$(unproven false_value)" <<'CPP'
verified int false_value()
    ensures (result == power_of_two(2))
{
    return 8;
}

CPP

# A precondition applying one is owed where the function is called.
case_of outside_call 'below(9)' "kernel-rejection]: call-site precondition for 'outside_call -> below' is not proven" <<'CPP'
verified int below(int n)
    expects (n >= 0 && bounded(n) < 5)
    ensures (result == n)
{
    return n;
}

verified int outside_call()
    ensures (result == 9)
{
    return below(9);
}

CPP

check

echo 'applications of functions not characterized by their contracts are refused by name, and claims resting on one that is hold only as its contract does'
