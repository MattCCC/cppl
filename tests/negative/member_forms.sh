#!/usr/bin/env bash
# SPEC: WORD-015, CLASS-003, CLASS-012, CLASS-015, CONSTRUCT-056, CONSTRUCT-061, UNSAFE-005
# TRUST.md TCB-OPERATOR-001, TCB-OBJ-014
#
# Member function forms, refused (GRAMMAR.md 6, 7, SPEC.md CLASS-003,
# CLASS-012, CLASS-015). A C++L modifier written after an ordinary specifier
# that follows `verified` is refused by name, since `pure` follows `verified`
# directly and `unsafe` is never combined with it, and a return type deduced
# from `auto` after one is refused as any a template deduces is. A static member
# function called through an object whose evaluation is not modeled -- the
# result of a call, an element, a thread-local variable, a conditional -- is
# refused by name rather than read with the object dropped. A member whose
# explicit object parameter's type is deduced, or names a template parameter, is
# checked at each specialization a call makes, and refused where none does. A
# static operator and an explicit object member function are
# verified as the calls they are, so a claim their contracts do not support is
# refused like any other: an argument read at another parameter's position, a
# write through a reference, in an unsafe block too, a default argument, a
# false postcondition, a precondition the caller does not establish and a fact
# about an object the call wrote; and an untracked parameter a static operator
# may change in an unsafe block is refused. The accepted twins are in
# tests/e2e/member_forms.sh; the static operators refused for their object are
# in negative/operator_calls.sh.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/member-forms.XXXXXX")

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

# at <first> <text> [past]: the line:column of the first of the lines from
# <first> on that holds <text>, and where on it <text> starts, or with `past`
# the column just after it.
at() {
    awk -v from="$1" -v text="$2" -v past="${3:-}" \
        'NR >= from && index($0, text) { print NR ":" (index($0, text) + (past ? length(text) : 0)); exit }' \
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

# instead_past <where>: the case just read is refused just after <where>, not
# where <where> starts, as a path that runs off the end of a function is.
instead_past() {
    local last=$((${#expected[@]} - 1))
    expected[last]="$unit.cpp:$(at "$first" "$1" past):${expected[last]#*.cpp:*:*:}"
}

# check [<standard>]: the unit is refused, at C++20 unless <standard> is named,
# with exactly the errors its cases expect.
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
    for diagnostic in "${expected[@]}"; do
        grep -qxF -- "$diagnostic" "$log" || { cat "$log" >&2; fail "not refused for the stated reason: $diagnostic"; }
    done
    errors=$(grep -c 'error \[' "$log")
    [ "$errors" -eq "${#expected[@]}" ] || { cat "$log" >&2; fail "unit '$unit': $errors errors for ${#expected[@]} cases"; }
    echo "unit '$unit': ${#expected[@]} cases refused, each for its stated reason"
}

body() {
    echo "unsupported-semantics]: verified function '$1' has a body this implementation cannot state as a value: $2"
}

# static_object <function> <callee> <class>: the refusal of a static member
# called through an object whose evaluation is not modeled.
static_object() {
    body "$1" "'$2' is a static member function, and C++ evaluates the object this call names it through and discards it; that object is not a parameter, a variable that is not thread-local, a member of one named with '.', the implicit object or a temporary of an empty class, whose evaluation does nothing, so what evaluating it does is not modeled; name the function by its class instead, as in $2(...) (SPEC.md CLASS-012, CLASS-015)"
}

# SPEC: WORD-015
# `pure` follows `verified` directly (GRAMMAR.md 6): written after an ordinary
# specifier, it would modify neither. `unsafe` is never combined with
# `verified` (UNSAFE-002), wherever it is written. The projector refuses each
# before any declaration of the unit is analysed, so they stand alone.
begin specifiers

case_of pure_after_static 'pure unsigned' "cppl-syntax]: 'pure' must follow 'verified' directly" <<'CPP'
struct Scale {
    verified static pure unsigned twice(unsigned x)
        ensures (result == x + x)
    {
        return x + x;
    }
};

CPP

case_of unsafe_after_inline 'unsafe unsigned' "cppl-syntax]: 'unsafe' cannot be combined with 'verified'" <<'CPP'
verified inline unsafe unsigned same(unsigned x)
    ensures (result == x)
{
    return x;
}

CPP

# A return type deduced from `auto` after an ordinary specifier is deduced all
# the same: a member of a class template would give `result` a type of its own
# in each specialization.
case_of deduced_after_static 'auto twice' "unsupported-semantics]: a deduced return type is not supported on a verified template" <<'CPP'
template <typename T>
struct Deduced {
    verified static auto twice(T x)
        ensures (result == x + x)
    {
        return x + x;
    }
};

CPP

check

# SPEC: CLASS-012, CLASS-015
# C++ evaluates the object a static member is named through and discards it.
# Only an object whose evaluation does nothing is dropped; any other is refused
# by name rather than left unevaluated.
begin static_objects

shared <<'CPP'
struct Scale {
    unsigned factor;

    verified static unsigned twice(unsigned x)
        expects (x < 1000u)
        ensures (result == x + x)
    {
        return x + x;
    }
};

verified Scale made(unsigned& calls)
    expects (calls < 100u)
    ensures (calls == old(calls) + 1u)
{
    calls = calls + 1u;
    return Scale{calls};
}

CPP

# The call that makes the object writes `calls`, so the claim that nothing
# changed it is false; with the object dropped, it was proven.
case_of through_call 'through_call(' "$(static_object through_call Scale::twice)" <<'CPP'
verified unsigned through_call(unsigned& calls, unsigned x)
    expects (calls < 100u && x < 100u)
    ensures (calls == old(calls))
{
    return made(calls).twice(x);
}

CPP

case_of through_element 'through_element(' "$(static_object through_element Scale::twice)" <<'CPP'
verified unsigned through_element(const Scale (&s)[2], unsigned i, unsigned x)
    expects (i < 2u && x < 100u)
    ensures (result == x + x)
{
    return s[i].twice(x);
}

CPP

# Naming a thread-local variable may run its initialization.
case_of through_thread_local 'through_thread_local(' "$(static_object through_thread_local Scale::twice)" <<'CPP'
thread_local Scale local_scale{2u};

verified unsigned through_thread_local(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    return local_scale.twice(x);
}

CPP

case_of through_conditional 'through_conditional(' "$(static_object through_conditional Scale::twice)" <<'CPP'
verified unsigned through_conditional(Scale a, Scale b, bool first, unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    return (first ? a : b).twice(x);
}

CPP

check

# SPEC: CLASS-003, CLASS-015
# An explicit object parameter whose type is deduced makes the member a
# function template, whose contract is checked at each specialization a call
# makes, and these are never called.
begin deduced

case_of forwarding 'bump(this auto' "unsupported-semantics]: verified function template 'bump' is not instantiated in this translation unit" <<'CPP'
struct Counter {
    unsigned count;

    verified void bump(this auto&& self)
        expects (self.count < 100u)
        ensures (self.count == old(self.count) + 1u)
    {
        ++self.count;
    }
};

CPP

case_of by_value 'get(this auto' "unsupported-semantics]: verified function template 'get' is not instantiated in this translation unit" <<'CPP'
struct Reading {
    unsigned value;

    verified unsigned get(this auto self)
        ensures (result == self.value)
    {
        return self.value;
    }
};

CPP

check c++23

# SPEC: TEMPLATE-001, CLASS-003
# One whose type a template header names is checked at each specialization a
# call makes, and this one is never called.
begin specialized

case_of template_parameter 'get(this const Self' "unsupported-semantics]: verified function template 'get' is not instantiated in this translation unit" <<'CPP'
struct Gauge {
    unsigned level;

    template <typename Self>
    verified unsigned get(this const Self& self)
        ensures (result == self.level)
    {
        return self.level;
    }
};

CPP

check c++23

# SPEC: CONSTRUCT-061, CLASS-003, CLASS-012
# False claims: each call is verified as the call it is, its arguments past the
# object at their own parameters, and a claim the callee's contract does not
# support is not proven.
begin claims

shared <<'CPP'
struct Difference {
    static verified unsigned operator()(unsigned a, unsigned b)
        expects (b <= a)
        ensures (result == a - b)
    {
        return a - b;
    }
};

struct Store {
    static verified void operator()(unsigned& out, unsigned value)
        ensures (out == value)
    {
        out = value;
    }
};

struct Offset {
    static verified unsigned operator()(unsigned x, unsigned by = 7u)
        expects (x < 1000u && by < 1000u)
        ensures (result == x + by)
    {
        return x + by;
    }
};

struct Counter {
    unsigned count;

    verified void step(this Counter& self)
        expects (self.count < 100u)
        ensures (self.count == old(self.count) + 1u)
    {
        ++self.count;
    }

    verified void set(this Counter& self, unsigned value)
        ensures (self.count == value)
    {
        self.count = value;
    }
};

CPP

# The arguments swapped: the subtrahend exceeds the minuend.
case_of swapped 'Difference{}(y, x + y)' "proof-failure]: call-site precondition for 'swapped -> Difference::operator()' is not proven" <<'CPP'
verified unsigned swapped(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x)
{
    return Difference{}(y, x + y);
}

CPP
also 'Difference{}(y, x + y)' "proof-failure]: verified function 'swapped' does not satisfy its contract"

# The operator wrote its reference argument.
case_of stored 's;' "kernel-rejection]: return path 'stored path 1' does not satisfy its contract" <<'CPP'
verified unsigned stored(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == y)
{
    unsigned s = y;
    Store{}(s, x);
    return s;
}

CPP

# In an unsafe block the operator may write its reference argument all the
# same, past the object it is written on (TRUST.md TCB-UNSAFE-002).
case_of unsafe_store 's;' "kernel-rejection]: return path 'unsafe_store path 1' does not satisfy its contract" <<'CPP'
verified unsigned unsafe_store(unsigned x)
    ensures (result == 0u)
{
    unsigned s = 0u;
    unsafe {
        Store{}(s, x);
    }
    return s;
}

CPP

# The default argument is 7, not 8.
case_of defaulted 'Offset{}(x)' "proof-failure]: verified function 'defaulted' does not satisfy its contract" <<'CPP'
verified unsigned defaulted(unsigned x)
    expects (x < 100u)
    ensures (result == x + 8u)
{
    return Offset{}(x);
}

CPP

# A false postcondition of an explicit object member function, whose one path
# runs off the end of its body.
case_of bump '    }' "kernel-rejection]: return path 'Gauge::bump path 1' does not satisfy its contract" <<'CPP'
struct Gauge {
    unsigned level;

    verified void bump(this Gauge& self)
        expects (self.level < 100u)
        ensures (self.level == old(self.level) + 2u)
    {
        ++self.level;
    }
};

CPP
instead_past '    }'

# A false postcondition of one taking its object alone, by value.
case_of copied 'level;' "proof-failure]: verified function 'Reading::copied' does not satisfy its contract" <<'CPP'
struct Reading {
    verified unsigned copied(this Reading self)
        ensures (result == self.level + 1u)
    {
        return self.level;
    }

    unsigned level;
};

CPP

# Nothing bounds the count the caller passes as the object.
case_of unchecked 'c.step()' "kernel-rejection]: call-site precondition for 'unchecked -> Counter::step' is not proven" <<'CPP'
verified unsigned unchecked(unsigned start)
    ensures (true)
{
    Counter c{start};
    c.step();
    return c.count;
}

CPP

# The call wrote its object: the count is no longer the start.
case_of stale 'count;' "kernel-rejection]: return path 'stale path 1' does not satisfy its contract" <<'CPP'
verified unsigned stale(unsigned start)
    expects (start < 50u)
    ensures (result == start)
{
    Counter c{start};
    c.set(start + 1u);
    return c.count;
}

CPP

check c++23

# SPEC: UNSAFE-005, CONSTRUCT-061
# A static operator's arguments follow the object it is written on in an
# unsafe block too, so a parameter handed to its reference parameter there may
# be changed, and one the body does not track is refused rather than followed
# by a stale value.
begin unsafe_static

shared <<'CPP'
#include <span>

unsigned other_storage[2] = {7u, 8u};

struct Setter {
    static void operator()(std::span<const unsigned>& out) {
        out = std::span<const unsigned>(other_storage, 2);
    }
};

CPP

block=$(($(wc -l < "$run/$unit.cpp") + 5))
case_of rebound 'rebound(' "$(body rebound "the unsafe block at unsafe_static.cpp:$block may change parameter 's' itself, which this body does not track, so what it holds afterwards could not be followed")" <<'CPP'
verified unsigned rebound(std::span<const unsigned> s)
    expects (s.size() == 1u)
    ensures (result == 1u)
{
    unsafe {
        Setter{}(s);
    }
    return static_cast<unsigned>(s.size());
}

CPP

check c++23

echo "member function forms are refused for each false claim and each unmodeled form, by name"
