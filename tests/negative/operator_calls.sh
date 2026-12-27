#!/usr/bin/env bash
# SPEC: CONSTRUCT-056, CONSTRUCT-061, CONSTRUCT-063, CONSTRUCT-078, CLASS-011, CLASS-012, STDMODEL-001
# TRUST.md TCB-OPERATOR-001
#
# Member function calls written another way, refused (SPEC.md CONSTRUCT-056,
# CONSTRUCT-061, CONSTRUCT-063). A subscript, a call operator or a conversion
# function of the program's own classes is verified as the member call it runs,
# so a claim its contract does not support is refused like any other: a false
# postcondition, a precondition the caller does not establish, a fact about an
# object the call wrote, and an object a pointer designates without the
# capability to read it. Every form this implementation does not model is
# refused by name: another overloaded operator, a static operator written on
# an object whose evaluation is not modeled or a variadic one, an operator of a
# library type, a lambda's call operator, `std::function`, a reference result,
# a mutating call inside a larger expression, a temporary object, and a
# conversion to anything other than an integer, `bool` or an enumeration, or a
# virtual one.
# The accepted twins are in tests/e2e/operator_calls.sh.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/operator-calls.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# CONTRACTCOMP-012. Preserve order and check each precondition.
if "$CPPL" -std=c++20 "$FIXTURES/negative/receiver_steps.cpp" -o "$run/chain" > "$run/chain.log" 2>&1; then
    fail 'accepted a false claim on a chain of receiver calls'
fi
for name in reversed stale; do
    grep -Fq "error [kernel-rejection]: return path '$name path 1' does not satisfy its contract" "$run/chain.log"
done
for edge in 'missing_first -> Total::add' 'missing_next -> Total::scale'; do
    grep -Fq "error [kernel-rejection]: call-site precondition for '$edge' is not proven" "$run/chain.log"
done

if "$CPPL" -std=c++20 "$FIXTURES/negative/receiver_identity.cpp" -o "$run/foreign" > "$run/identity.log" 2>&1; then
    fail 'accepted an unestablished receiver identity'
fi
for name in unknown different early; do
    grep -Fq "error [unsupported-semantics]: verified function '$name'" "$run/identity.log"
done
grep -Fq "verified function 'unknown' has a body this implementation cannot state as a value: 'Foreign::unverified' returns the reference" \
    "$run/identity.log"
for name in redirect sometimes; do
    grep -Fq "error [unsupported-semantics]: 'Foreign::$name' returns the reference" "$run/identity.log"
done

# EXPR-022. The synthesized zero is owed to the postfix operator's
# contract. An explicit argument to the named method is kept as written.
if "$CPPL" -std=c++20 "$FIXTURES/negative/step_operators.cpp" -o "$run/step" > "$run/step.log" 2>&1; then
    fail 'accepted a false claim on an increment or decrement'
fi
for name in wrong_result stale_result; do
    grep -Fq "error [kernel-rejection]: return path '$name path 1' does not satisfy its contract" "$run/step.log"
done
for edge in 'missing_zero -> Step::operator++' 'missing_nonzero -> Step::operator--'; do
    grep -Fq "error [kernel-rejection]: call-site precondition for '$edge' is not proven" "$run/step.log"
done

# EXPR-022, CLASS-029. A receiver can be reached through an argument,
# a mutable member and a call returning the subject of a projection.
if "$CPPL" -std=c++20 "$FIXTURES/negative/record_operators.cpp" -o "$run/record" > "$run/refused" 2>&1; then
    fail 'accepted a false claim on a record operator'
fi
for name in changed_through_argument changed_mutable changed_by_projection; do
    grep -Fq "error [kernel-rejection]: return path '$name path 1' does not satisfy its contract" "$run/refused"
done
grep -Fq "error [kernel-rejection]: call-site precondition for 'missing_premise -> Record::operator-' is not proven" \
    "$run/refused"

unit=""
expected=()
first=0
begin() {
    unit="$1"
    expected=()
    : > "$run/$unit.cpp"
}

# at <first> <text>: the line:column of the first of the lines from <first>
# on that holds <text>, and where on it <text> starts.
at() {
    awk -v from="$1" -v text="$2" 'NR >= from && index($0, text) { print NR ":" index($0, text); exit }' \
        "$run/$unit.cpp"
}

# line_of <text>: the line of the case just read that holds <text>.
line_of() {
    at "$first" "$1" | cut -d: -f1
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

# False claims: each call is verified as the member call it runs, and a claim
# its callee's contract does not support is not proven.
begin claims

shared <<'CPP'
struct Progression {
    unsigned start;
    unsigned step;

    verified unsigned operator[](unsigned index) const
        expects (start < 1000u && step < 1000u && index < 1000u)
        ensures (result == start + step * index)
    {
        return start + step * index;
    }
};

struct Adder {
    unsigned base;

    verified unsigned operator()(unsigned x, unsigned y = 1u) const
        expects (base < 100u && x < 100u && y < 100u)
        ensures (result == base + x + y)
    {
        return base + x + y;
    }
};

struct Tally {
    unsigned count;

    verified void operator()(unsigned amount)
        expects (count < 1000u && amount < 1000u)
        ensures (count == old(count) + amount)
    {
        count = count + amount;
    }
};

struct Wrapped {
    unsigned value;

    verified operator unsigned() const
        ensures (result == value)
    {
        return value;
    }
};

struct Guarded {
    unsigned value;

    verified operator unsigned() const
        expects (value < 100u)
        ensures (result == value)
    {
        return value;
    }
};

struct Counted {
    unsigned value;
    unsigned reads;

    verified operator unsigned()
        expects (reads < 100u)
        ensures (result == value && reads == old(reads) + 1u)
    {
        reads = reads + 1u;
        return value;
    }
};

CPP

# SPEC: CONSTRUCT-056
case_of wrong_element 'p[3u];' "kernel-rejection]: return path 'wrong_element path 1' does not satisfy its contract" <<'CPP'
verified unsigned wrong_element(Progression p)
    expects (p.start < 10u && p.step < 10u)
    ensures (result == p.start + p.step * 2u)
{
    return p[3u];
}

CPP

case_of unbounded_index 'p[i];' "kernel-rejection]: call-site precondition for 'unbounded_index -> Progression::operator[]' is not proven" <<'CPP'
verified unsigned unbounded_index(Progression p, unsigned i)
    expects (p.start < 10u && p.step < 10u)
    ensures (result == p.start + p.step * i)
{
    return p[i];
}

CPP

case_of unreadable_object 'unreadable_object(' "$(body unreadable_object "reading 'p' requires 'readable(p)', which was not established; 'p != nullptr' does not imply it")" <<'CPP'
verified unsigned unreadable_object(const Progression* p)
    ensures (result == result)
{
    return (*p)[3u];
}

CPP

# SPEC: CONSTRUCT-061, R.16
case_of default_forgotten 'a(3u);' "kernel-rejection]: return path 'default_forgotten path 1' does not satisfy its contract" <<'CPP'
verified unsigned default_forgotten(Adder a)
    expects (a.base < 10u)
    ensures (result == a.base + 3u)
{
    return a(3u);
}

CPP

case_of stale_count 'count;' "kernel-rejection]: return path 'stale_count path 1' does not satisfy its contract" <<'CPP'
verified unsigned stale_count()
    ensures (result == 0u)
{
    Tally t{0u};
    t(5u);
    return t.count;
}

CPP

# SPEC: CONSTRUCT-063
case_of wrong_value 'w;' "kernel-rejection]: return path 'wrong_value path 1' does not satisfy its contract" <<'CPP'
verified unsigned wrong_value(Wrapped w)
    ensures (result == w.value + 1u)
{
    return w;
}

CPP

case_of unguarded 'g;' "kernel-rejection]: call-site precondition for 'unguarded -> Guarded::operator unsigned int' is not proven" <<'CPP'
verified unsigned unguarded(Guarded g)
    ensures (result == g.value)
{
    return g;
}

CPP

case_of stale_reads 'reads;' "kernel-rejection]: return path 'stale_reads path 1' does not satisfy its contract" <<'CPP'
verified unsigned stale_reads()
    ensures (result == 0u)
{
    Counted c{2u, 0u};
    const unsigned v = c;
    return c.reads;
}

CPP

case_of stale_loop 'reads;' "kernel-rejection]: return path 'stale_loop path 1' does not satisfy its contract" <<'CPP'
verified unsigned stale_loop(unsigned n)
    expects (n < 50u)
    ensures (result == 0u)
{
    Counted c{1u, 0u};
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && c.reads <= i)
        decreases (n - i)
    {
        const unsigned v = c;
        i = i + 1u;
    }
    return c.reads;
}

CPP

check

# Every form this implementation does not model, refused by name.
begin unmodeled

shared <<'CPP'
#include <functional>

struct Meter {
    unsigned value;

    verified unsigned operator+(unsigned x) const
        expects (value < 100u && x < 100u)
        ensures (result == value + x)
    {
        return value + x;
    }
};

struct Plain {
    unsigned first;

    unsigned operator[](unsigned) const {
        return first;
    }
};

struct Adder {
    unsigned base;

    verified unsigned operator()(unsigned x) const
        expects (base < 100u && x < 100u)
        ensures (result == base + x)
    {
        return base + x;
    }
};

struct Tally {
    unsigned count;

    verified unsigned operator()(unsigned amount)
        expects (count < 1000u && amount < 1000u)
        ensures (result == amount)
    {
        count = count + amount;
        return amount;
    }
};

struct Other {
    unsigned x;
};

struct Opaque {
    unsigned value;

    operator Other() const {
        return Other{value};
    }

    operator const unsigned*() const {
        return &value;
    }
};

struct Dynamic {
    unsigned value;

    virtual operator unsigned() const {
        return value;
    }
};

struct Counted {
    unsigned value;
    unsigned reads;

    verified operator unsigned()
        expects (reads < 100u && value < 100u)
        ensures (result == value && reads == old(reads) + 1u)
    {
        reads = reads + 1u;
        return value;
    }
};

struct Wrapped {
    unsigned value;

    verified operator unsigned() const
        ensures (result == value)
    {
        return value;
    }
};

struct Cell {
    unsigned value;

    unsigned& get() {
        return value;
    }
};

CPP

# SPEC: CONSTRUCT-056, CONSTRUCT-061
case_of other_operator 'other_operator(' "$(body other_operator "'Meter::operator+' is outside the modeled subscript, call and binary member operators of the program's own classes. Binary arithmetic and comparisons require two named objects of the same class and a const member taking a const reference (SPEC.md EXPR-022, CONSTRUCT-056, CONSTRUCT-061)")" <<'CPP'
verified unsigned other_operator(Meter m)
    expects (m.value < 10u)
    ensures (result == m.value + 1u)
{
    return m + 1u;
}

CPP

# SPEC: STDMODEL-001
case_of library_operator 'library_operator(' "$(body library_operator "'std::plus::operator()' is an operator of library type 'std::plus<unsigned int>', which this implementation does not model (SPEC.md STDMODEL-001)")" <<'CPP'
verified unsigned library_operator(std::plus<unsigned> plus, unsigned a, unsigned b)
    expects (a < 10u && b < 10u)
    ensures (result == a + b)
{
    return plus(a, b);
}

CPP

# SPEC: CONSTRUCT-078
# Each call writes the same private copy. C++ does not fix their order.
case_of lambda_call 'lambda_call(' "$(body lambda_call "a side effect inside this expression writes storage the same expression also reads or writes, and this implementation does not establish that C++ orders the two (C++ [intro.execution]); write it as a statement of its own (SPEC.md EXPR-002)")" <<'CPP'
verified unsigned lambda_call(unsigned x)
    ensures (result == x)
{
    auto step = [x]() mutable { return ++x; };
    return step() - step();
}

CPP

# SPEC: STDOBL-027
case_of type_erased 'type_erased(' "$(body type_erased "it uses 'std::function' at line LINE, a type-erased callable (SPEC.md STDOBL-027), which this implementation does not model")" <<'CPP'
verified unsigned type_erased(const std::function<unsigned(unsigned)>& f, unsigned x)
    ensures (result == x)
{
    return f(x);
}

CPP
expected[-1]="${expected[-1]/LINE/$(line_of 'return f(x);')}"

case_of unverified_subscript 'unverified_subscript(' "$(body unverified_subscript "it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'Plain::operator[]'")" <<'CPP'
verified unsigned unverified_subscript(Plain p)
    ensures (result == p.first)
{
    return p[0u];
}

CPP

# SPEC: CONTRACTCOMP-012, EDGECASE-005
case_of reference_subscript 'operator[]' "unsupported-semantics]: 'Grid::operator[]' returns the reference 'unsigned int &', which is not modeled: a reference result is an alias of storage that must outlive the call (SPEC.md CONTRACTCOMP-012, EDGECASE-005)" <<'CPP'
struct Grid {
    unsigned first;
    unsigned second;

    verified unsigned& operator[](unsigned index)
        expects (index < 2u)
        ensures (true)
    {
        return index == 0u ? first : second;
    }
};

verified unsigned reference_subscript(Grid g)
    ensures (result == g.first)
{
    return g[0u];
}

CPP
also 'reference_subscript(' "$(body reference_subscript "'Grid::operator[]' returns the reference 'unsigned int &', which is not modeled: a reference result is an alias of storage that must outlive the call (SPEC.md CONTRACTCOMP-012, EDGECASE-005)")"

case_of reference_member 'reference_member(' "$(body reference_member "'Cell::get' returns the reference 'unsigned int &', which is not modeled: a reference result is an alias of storage that must outlive the call (SPEC.md CONTRACTCOMP-012, EDGECASE-005)")" <<'CPP'
verified unsigned reference_member(Cell c)
    ensures (result == c.value)
{
    return c.get();
}

CPP

# SPEC: CLASS-011
case_of nested_mutation 'nested_mutation(' "$(body nested_mutation "a mutating call requires a sequenced statement, initializer or assignment")" <<'CPP'
verified unsigned nested_mutation()
    ensures (result == 10u)
{
    Tally t{0u};
    return t(5u) + 5u;
}

CPP

case_of temporary_object 'temporary_object(' "$(body temporary_object "the object of this call is not storage this implementation can name, such as a local, a parameter, a member of one, or what a pointer parameter designates")" <<'CPP'
verified unsigned temporary_object(unsigned x)
    expects (x < 10u)
    ensures (result == 2u + x)
{
    return Adder{2u}(x);
}

CPP

# SPEC: CONSTRUCT-063
case_of record_conversion 'record_conversion(' "$(body record_conversion "'Opaque::operator Other' converts its object to 'Other', and only a conversion to an integer, 'bool' or an enumeration type is modeled (SPEC.md CONSTRUCT-063)")" <<'CPP'
verified unsigned record_conversion(Opaque o)
    ensures (result == o.value)
{
    const Other other = o;
    return other.x;
}

CPP

case_of pointer_conversion 'pointer_conversion(' "$(body pointer_conversion "'Opaque::operator const unsigned int *' converts its object to 'const unsigned int *', and only a conversion to an integer, 'bool' or an enumeration type is modeled (SPEC.md CONSTRUCT-063)")" <<'CPP'
verified bool pointer_conversion(Opaque o)
    ensures (result == true)
{
    return o.operator const unsigned*() != nullptr;
}

CPP

case_of virtual_conversion 'virtual_conversion(' "$(body virtual_conversion "'Dynamic::operator unsigned int' is a virtual conversion function, and a call of one is not modeled: which override it runs is the dynamic type's (SPEC.md CONSTRUCT-063, CLASS-016)")" <<'CPP'
verified unsigned virtual_conversion(const Dynamic& d)
    ensures (result == result)
{
    return d;
}

CPP

case_of nested_conversion 'nested_conversion(' "$(body nested_conversion "a mutating call requires a sequenced statement, initializer or assignment")" <<'CPP'
verified unsigned nested_conversion()
    ensures (result == 3u)
{
    Counted c{2u, 0u};
    return c + 1u;
}

CPP

case_of temporary_conversion 'temporary_conversion(' "$(body temporary_conversion "the object of this call is not storage this implementation can name, such as a local, a parameter, a member of one, or what a pointer parameter designates")" <<'CPP'
verified unsigned temporary_conversion(unsigned x)
    ensures (result == x)
{
    return Wrapped{x};
}

CPP

case_of verified_record 'operator Other' "unsupported-semantics]: verified member function 'Boxed::operator Other' is not verified by this implementation: 'Boxed::operator Other' converts its object to 'Other', and only a conversion to an integer, 'bool' or an enumeration type is modeled (SPEC.md CONSTRUCT-063)" <<'CPP'
struct Boxed {
    unsigned value;

    verified operator Other() const
        ensures (result.x == value)
    {
        return Other{value};
    }
};

CPP

case_of verified_reference 'operator unsigned&' "unsupported-semantics]: verified member function 'Held::operator unsigned int &' is not verified by this implementation: 'Held::operator unsigned int &' converts its object to 'unsigned int &', and only a conversion to an integer, 'bool' or an enumeration type is modeled (SPEC.md CONSTRUCT-063)" <<'CPP'
struct Held {
    unsigned value;

    verified operator unsigned&()
        ensures (true)
    {
        return value;
    }
};

CPP

check

# SPEC: CONSTRUCT-056, CONSTRUCT-061, CLASS-012
# A static operator (C++23) has no implicit object, yet Clang passes the
# object it is written on first, as for any operator: its arguments are read
# past that object, and the object, which C++ evaluates and discards, is
# dropped only where its evaluation does nothing (`fixtures/
# member_forms_cxx23.cpp`). Any other object is refused by name rather than
# left unevaluated, and so is a call through the operator of a variadic one,
# whose arguments are not counted against its parameters, and a static
# lambda's, which is a lambda's call operator.
begin static_operator

case_of static_call 'static_call(' "$(body static_call "'Twice::operator()' is a static member function, and C++ evaluates the object this call names it through and discards it; that object is not a parameter, a variable that is not thread-local, a member of one named with '.', the implicit object or a temporary of an empty class, whose evaluation does nothing, so what evaluating it does is not modeled; name the function by its class instead, as in Twice::operator()(...) (SPEC.md CLASS-012, CLASS-015)")" <<'CPP'
struct Twice {
    pure static unsigned operator()(unsigned x) {
        return x + x;
    }
};

Twice made(unsigned& calls) {
    calls = calls + 1u;
    return Twice{};
}

verified unsigned static_call(unsigned& calls, unsigned x)
    ensures (result == x + x)
{
    return made(calls)(x);
}

CPP

case_of static_subscript 'static_subscript(' "$(body static_subscript "'Index::operator[]' is a static member function, and C++ evaluates the object this call names it through and discards it; that object is not a parameter, a variable that is not thread-local, a member of one named with '.', the implicit object or a temporary of an empty class, whose evaluation does nothing, so what evaluating it does is not modeled; name the function by its class instead, as in Index::operator[](...) (SPEC.md CLASS-012, CLASS-015)")" <<'CPP'
struct Index {
    unsigned base;

    pure static unsigned operator[](unsigned i) {
        return i;
    }
};

verified unsigned static_subscript(unsigned i)
    ensures (result == i)
{
    return Index{i}[i];
}

CPP

# A static lambda's call operator is a lambda's all the same, and a closure a
# parameter holds is not one the body creates.
case_of static_lambda 'static_lambda(' "$(body static_lambda "a lambda's call operator is not modeled here: a call of a lambda is followed only in a verified body's statements, of a closure local the body creates from a lambda expression or of a lambda called where it is written (SPEC.md CONSTRUCT-078)")" <<'CPP'
using Doubling = decltype([](unsigned v) static { return v + v; });

verified unsigned static_lambda(Doubling twice, unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    return twice(x);
}

CPP

case_of static_variadic 'static_variadic(' "$(body static_variadic "'Spread::operator()' is a variadic static operator, and a call of one through its operator is not modeled: its arguments are not counted against its parameters, so the object it is written on is not told apart from them (SPEC.md CONSTRUCT-056, CONSTRUCT-061)")" <<'CPP'
struct Spread {
    static unsigned operator()(unsigned x, ...) {
        return x;
    }
};

verified unsigned static_variadic(Spread s, unsigned x)
    ensures (true)
{
    return s(x, 1u);
}

CPP

check c++23

# A conversion function states the type it converts to, and its `result` is a
# value of that type; one of a class template whose type is deduced has another
# in each specialization. The projector refuses it, before any other declaration
# of the unit is analysed, so it stands alone.
begin deduced

case_of deduced_conversion 'auto()' "unsupported-semantics]: a deduced return type is not supported on a verified template" <<'CPP'
template <typename T>
struct Deduced {
    T value;

    verified operator auto() const
        ensures (result == value)
    {
        return value;
    }
};

CPP

check

echo "operator calls and conversion functions are refused for each false claim and each unmodeled form, by name"
