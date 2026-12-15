#!/usr/bin/env bash
# SPEC: PURE-007, PURE-008, SPECEXPR-002, SPECEXPR-003, ARITH-010, ARITH-011, TERMINATION-005, RUNTIMECHECK-020
#
# Verified pure functions whose contracts state preconditions, applied in
# other specifications, refused (SPEC.md PURE-008). An application owes the
# function's preconditions at its arguments wherever the specification is
# stated, and nothing supposes them: so an application outside them is refused
# in a postcondition, a law, a precondition a caller must establish, a loop
# invariant and a refinement's predicate, each at an argument `x + x` wraps to
# a value the stated comparison holds of, so that only the owed precondition
# refuses it; a validation of that refinement, which would test any value, is
# refused by name. A false claim is refused as any is: a verified pure
# function's own, a postcondition's and a law's. A definition that is not one
# the formal core may unfold is refused by name where it is applied: a
# recursive one, which would not end (PURE-007); one whose precondition applies
# itself; a pure function that is not verified applying a guarded one, which
# would owe nothing; a measure applying one, which must be defined for every
# argument (TERMINATION-005), and a proof's argument, a term owing nothing; one
# whose body evaluates an operation C++ defines
# only under a condition (ARITH-011). Member forms too: an application on the
# object a parameter passed by value holds owes the precondition of that
# object, a call on a reference parameter in a clause is refused by name, and
# so is one that writes a mutable member. The accepted twins are in
# tests/e2e/verified_pure_applications.sh.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/verified-pure-applications.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

unit=""
expected=()
notes=()
first=0
begin() {
    unit="$1"
    expected=()
    notes=()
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

# noted <where> <note>: the case just read is explained at <where> by <note>.
noted() {
    notes+=("  $unit.cpp:$(at "$first" "$1"): note: $2")
}

# check [<standard>]: the unit is refused, at C++20 unless <standard> is named,
# with exactly the errors its cases expect, each with the notes stated for it.
check() {
    local standard="${1:-c++20}" log="$run/$unit.log" status=0 diagnostic errors
    echo 'int main() { return 0; }' >> "$run/$unit.cpp"
    (cd "$run" && "$CPPL" "-std=$standard" -c "$unit.cpp" -o "$unit.o") > "$log" 2>&1 || status=$?
    # A refusal is an ordinary failure; a crash or a missing tool is not one.
    [ "$status" -eq 1 ] || { cat "$log" >&2; fail "unit '$unit' ended with status $status, not a refusal"; }
    [ ! -e "$run/$unit.o" ] || fail "an object was written for unit '$unit'"
    if grep -qE 'PROVEN|C\+\+L Trust Report' "$log"; then
        cat "$log" >&2
        fail "unit '$unit' was described as proven"
    fi
    for diagnostic in "${expected[@]}" "${notes[@]}"; do
        grep -qxF -- "$diagnostic" "$log" || { cat "$log" >&2; fail "not refused for the stated reason: $diagnostic"; }
    done
    errors=$(grep -c 'error \[' "$log")
    [ "$errors" -eq "${#expected[@]}" ] || { cat "$log" >&2; fail "unit '$unit': $errors errors for ${#expected[@]} cases"; }
    echo "unit '$unit': ${#expected[@]} errors, each for its stated reason"
}

unproven() {
    echo "proof-failure]: verified function '$1' does not satisfy its contract"
}

unstated() {
    echo "unsupported-semantics]: verified function '$1' cannot be stated to the formal core: '$2' is not available to the formal core as a definition"
}

guarded_note="'twice' states preconditions, so the formal core unfolds it only where a specification that applies it owes them: a contract clause, a law, a proof's proposition, a refinement's predicate or a loop invariant (SPEC.md PURE-008)"
recursive_note="its definition is recursive, or depends on a definition that could not be admitted"

# SPEC: PURE-008, SPECEXPR-003, ARITH-010
# `x + x` of 2147483648 wraps to 0, so each stated comparison holds there:
# only the precondition each application owes refuses it, wherever the
# specification is stated.
begin applications

shared <<'CPP'
verified pure unsigned twice(unsigned x)
    expects (x < 1000u)
    ensures (result == x + x)
{
    return x + x;
}

verified unsigned halve(unsigned x)
    expects (twice(x) < 500u)
    ensures (result == x)
{
    return x;
}

verified pure unsigned offset(unsigned base, unsigned step)
    expects (base < 2000u && step < 10u)
    ensures (result == base + step)
{
    return base + step;
}

type Small = unsigned where (twice(self) < 100u);

CPP

case_of outside_postcondition '0u;' "$(unproven outside_postcondition)" <<'CPP'
verified unsigned outside_postcondition(unsigned x)
    expects (x == 2147483648u)
    ensures (result == twice(x))
{
    return 0u;
}

CPP
noted '0u;' 'goal: forall u32. (Eq<u32>(#0, 2147483648:u32) -> (Eq<u1>(lt:u32(#0, 1000:u32), 1:u1) && Eq<u32>(0:u32, def#0(#0))))'

case_of outside_law 'outside_law(' "kernel-rejection]: law 'outside_law' is not proven" <<'CPP'
law outside_law(unsigned x)
    proves (twice(x) == 2u * x);

CPP
noted 'outside_law(' 'goal: forall u32. (Eq<u1>(lt:u32(#0, 1000:u32), 1:u1) && Eq<u32>(def#0(#0), mul_wrap:u32(2:u32, #0)))'

# A precondition applying `twice` owes its precondition at every call too.
case_of outside_precondition 'halve(x);' "proof-failure]: call-site precondition for 'outside_precondition -> halve' is not proven" <<'CPP'
verified unsigned outside_precondition(unsigned x)
    expects (x == 2147483648u)
    ensures (result == x)
{
    return halve(x);
}

CPP
noted 'halve(x);' 'goal: forall u32. (Eq<u32>(#0, 2147483648:u32) -> (Eq<u1>(lt:u32(#0, 1000:u32), 1:u1) && Eq<u1>(lt:u32(def#0(#0), 500:u32), 1:u1)))'
also 'halve(x);' "$(unproven outside_precondition)"

case_of outside_invariant 'twice(i) <=' "kernel-rejection]: loop invariant 'outside_invariant loop at line @LINE@ invariant 2' does not hold on entry" <<'CPP'
verified unsigned outside_invariant(unsigned n)
    expects (n < 2000u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && twice(i) <= twice(n))
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

CPP
line_of 'while (i < n)'
noted 'twice(i) <=' 'goal: forall u32. (Eq<u1>(lt:u32(#0, 2000:u32), 1:u1) -> (Eq<u1>(lt:u32(#0, 1000:u32), 1:u1) && Eq<u1>(le:u32(def#0(0:u32), def#0(#0)), 1:u1)))'

case_of outside_refinement 'x;' "$(unproven outside_refinement)" <<'CPP'
verified Small outside_refinement(unsigned x)
    expects (x == 2147483648u)
    ensures (result == x)
{
    return x;
}

CPP

# SPEC: PURE-008, GHOST-001
# A ghost's initializer is a call of the body it stands in, and owes the
# precondition as any call does.
case_of outside_ghost 'twice(x);' "proof-failure]: call-site precondition for 'outside_ghost -> twice' is not proven" <<'CPP'
verified unsigned outside_ghost(unsigned x)
    expects (x < 2000u)
    ensures (result == x)
{
    ghost unsigned doubled = twice(x);
    return x;
}

CPP
noted 'twice(x);' 'goal: forall u32. (Eq<u1>(lt:u32(#0, 2000:u32), 1:u1) -> Eq<u1>(lt:u32(#0, 1000:u32), 1:u1))'
also 'x;' "$(unproven outside_ghost)"

# SPEC: PURE-008, RUNTIMECHECK-020
# A validation tests the predicate on any value, where the precondition of
# what it applies may not hold.
case_of validated 'validate<Small>' "unsupported-semantics]: verified function 'validated' cannot be stated to the formal core: refinement type 'Small' cannot be validated at run time: its predicate applies 'twice', whose preconditions testing some value would not meet" <<'CPP'
verified unsigned validated(unsigned x)
    ensures (result == 1u)
{
    if (validate<Small>(x)) {
        return 1u;
    }
    return 1u;
}

CPP

# A precondition is owed at the arguments in their order: only its second
# conjunct, at `x`, fails here, and `0u + x` is `x`.
case_of outside_second 'x;' "$(unproven outside_second)" <<'CPP'
verified unsigned outside_second(unsigned x)
    expects (x == 2147483648u)
    ensures (result == offset(0u, x))
{
    return x;
}

CPP
noted 'x;' 'goal: forall u32. (Eq<u32>(#0, 2147483648:u32) -> ((Eq<u1>(lt:u32(0:u32, 2000:u32), 1:u1) && Eq<u1>(lt:u32(#0, 10:u32), 1:u1)) && Eq<u32>(#0, def#1(0:u32, #0))))'

# SPEC: PURE-008, INTERACT-001
# A false claim is refused: the function's own, and one applying it.
case_of false_definition 'x + x;' "$(unproven false_definition)" <<'CPP'
verified pure unsigned false_definition(unsigned x)
    expects (x < 1000u)
    ensures (result == x + x + 1u)
{
    return x + x;
}

CPP

case_of false_application 'x + x;' "$(unproven false_application)" <<'CPP'
verified unsigned false_application(unsigned x)
    expects (x < 1000u)
    ensures (result == twice(x) + 1u)
{
    return x + x;
}

CPP

case_of false_law 'false_law(' "kernel-rejection]: law 'false_law' is not proven" <<'CPP'
law false_law(unsigned x)
    proves (x < 1000u -> twice(x) == x);

CPP

# SPEC: PURE-008, PROOF-016
# So does an argument a proof hands another, though `same(2000u)` is 2000
# whatever the argument is said to be.
case_of outside_argument 'exact same_general(twice' "proof-failure]: the arguments of 'same_general' are not shown to be defined" <<'CPP'
pure unsigned same(unsigned x) {
    return x;
}

law same_is(unsigned x)
    proves (same(x) == x);

proof same_general(unsigned x)
    proves (same_is(x))
{
    refl;
}

law same_at_2000()
    proves (same(2000u) == 2000u);

proof at_twice()
    proves (same_at_2000())
{
    exact same_general(twice(1000u));
}

CPP
noted 'exact same_general(twice' 'their application requires Eq<u1>(lt:u32(1000:u32, 1000:u32), 1:u1)'

check

# SPEC: PURE-007, PURE-008, ARITH-011, TERMINATION-005
# A definition the formal core may not unfold is refused by name where a
# specification applies it.
begin definitions

shared <<'CPP'
verified pure unsigned twice(unsigned x)
    expects (x < 1000u)
    ensures (result == x + x)
{
    return x + x;
}

CPP

# Recursion would not end: its termination is refused, and so is every
# application of it.
case_of spin 'spin(x);' "proof-failure]: the termination of verified function 'spin' is not established: it calls itself and states no measure" <<'CPP'
verified pure unsigned spin(unsigned x)
    expects (x < 1000u)
    ensures (result == 0u)
{
    return spin(x);
}

CPP

case_of use_spin 'spin(x))' "$(unstated use_spin spin)" <<'CPP'
verified unsigned use_spin(unsigned x)
    expects (x < 10u)
    ensures (result == spin(x))
{
    return 0u;
}

CPP
noted 'spin(x))' "$recursive_note"

# A precondition applying its own function would owe itself.
case_of self_applied 'self_applied(x) <' "$(unstated self_applied self_applied)" <<'CPP'
verified pure unsigned self_applied(unsigned x)
    expects (self_applied(x) < 10u)
    ensures (result == x)
{
    return x;
}

CPP
noted 'self_applied(x) <' "$recursive_note"

case_of use_self_applied 'self_applied(x))' "$(unstated use_self_applied self_applied)" <<'CPP'
verified unsigned use_self_applied(unsigned x)
    expects (x < 10u)
    ensures (result == self_applied(x))
{
    return x;
}

CPP

# A pure function nothing verifies owes nothing where it is applied, so it
# may not apply a guarded one.
case_of unverified 'quad(x) ==' "unsupported-semantics]: law 'quadrupled' cannot be stated to the formal core: 'quad' is not available to the formal core as a definition" <<'CPP'
pure unsigned quad(unsigned x) {
    return twice(twice(x));
}

law quadrupled(unsigned x)
    proves (x < 100u -> quad(x) == 4u * x);

CPP
noted 'quad(x) ==' "it applies 'twice', whose preconditions only a verified caller owes, and a pure function that is not verified is a total definition, which owes nothing where it is applied (SPEC.md ARITH-011, PURE-008)"

# A measure is defined for every argument.
case_of measured 'twice(n) -' "$(unstated measured twice)" <<'CPP'
verified unsigned measured(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (twice(n) - twice(i))
    {
        i = i + 1u;
    }
    return i;
}

CPP
noted 'twice(n) -' "$guarded_note"

# A body whose operation C++ defines only under a condition is no definition,
# precondition or not.
case_of partial_body 'inc(x))' "$(unstated use_inc inc)" <<'CPP'
verified pure int inc(int x)
    expects (x < 100)
    ensures (result == x + 1)
{
    return x + 1;
}

verified int use_inc(int x)
    expects (x < 10)
    ensures (result == inc(x))
{
    return x + 1;
}

CPP
noted 'inc(x))' "its body evaluates an operation C++ defines only under a condition (signed overflow: 'x + 1' on the signed type 'int' is not shown to stay within 'int'), and a pure function is a total definition of the formal core, which owes none"

check

# SPEC: PURE-008, CLASS-003, CLASS-008
# A member reading its implicit object owes its precondition of the object it
# is applied on.
begin members

shared <<'CPP'
struct Meter {
    unsigned reading;

    verified pure unsigned doubled() const
        expects (reading < 1000u)
        ensures (result == reading + reading)
    {
        return reading + reading;
    }
};

struct Tally {
    mutable unsigned calls;
    unsigned reading;

    verified pure unsigned counted() const
        expects (reading < 1000u && calls < 1000u)
        ensures (result == reading + reading)
    {
        calls = calls + 1u;
        return reading + reading;
    }
};

CPP

case_of outside_member '0u;' "$(unproven outside_member)" <<'CPP'
verified unsigned outside_member(Meter m)
    expects (m.reading == 2147483648u)
    ensures (result == m.doubled())
{
    return 0u;
}

CPP

case_of member_law 'member_law(' "kernel-rejection]: law 'member_law' is not proven" <<'CPP'
law member_law(Meter m)
    proves (m.doubled() == 2u * m.reading);

CPP

# A clause names no storage a reference designates.
case_of by_reference 'm.doubled())' "unsupported-semantics]: the postcondition of verified function 'by_reference' is not modeled by this implementation: a clause calls a member function only on the implicit object or on a parameter passed by value" <<'CPP'
verified unsigned by_reference(const Meter& m)
    expects (m.reading < 100u)
    ensures (result == m.doubled())
{
    return m.reading + m.reading;
}

CPP

# `counted` writes a mutable member, so a call to it changes its object.
case_of writes_mutable 't.counted())' "unsupported-semantics]: the postcondition of verified function 'writes_mutable' is not modeled by this implementation: a mutating call requires a sequenced statement, initializer or assignment" <<'CPP'
verified unsigned writes_mutable(Tally t)
    expects (t.reading < 100u && t.calls < 100u)
    ensures (result == t.counted())
{
    return t.reading + t.reading;
}

CPP

check

# SPEC: PURE-008, CLASS-003
# An explicit object parameter's precondition is owed of the object too.
begin explicit_objects

shared <<'CPP'
struct Gauge {
    unsigned level;

    verified pure unsigned tripled(this Gauge self)
        expects (self.level < 100u)
        ensures (result == 3u * self.level)
    {
        return 3u * self.level;
    }
};

CPP

case_of outside_explicit 'g.level * 3u;' "$(unproven outside_explicit)" <<'CPP'
verified unsigned outside_explicit(Gauge g)
    expects (g.level < 200u)
    ensures (result == g.tripled())
{
    return g.level * 3u;
}

CPP

check c++23

echo 'applications of verified pure functions outside their preconditions, and definitions the formal core may not unfold, are refused for the reason each is'
