#!/usr/bin/env bash
# Whole struct values that must be refused.
#
# SPEC: STORAGE-007, STORAGE-008, CLASS-011, REFINE-010
# TRUST.md TCB-AGGREGATE-001, TCB-AGGREGATE-002, TCB-UNSAFE-004
#
# A struct a body tracks is one place per scalar leaf. A value of it that flows
# out is assembled from those places, and only the member values it was
# assembled from are supposed of it; a value that flows in is taken member by
# member, each at its member's declared type. A false claim through any of these
# flows is refused, as is a member a call may have written that the claim keeps,
# a refined member no proof establishes, and every copy that runs code of the
# program. The accepted twins at the end show the refusals are about those, not
# about structs.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/struct-values-negative.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# refuse <name> <diagnostic>: the program is refused for that reason, produces
# no program, and nothing is reported proven.
refuse() {
    local name="$1" diagnostic="$2"
    { printf '%s\n' "$common"; cat; echo 'int main() { return 0; }'; } > "$run/$name.cpp"
    if "$CPPL" -std=c++20 "$run/$name.cpp" -o "$run/$name" --cppl-trust-report > "$run/$name.log" 2>&1; then
        cat "$run/$name.log" >&2
        fail "accepted what must be refused: $name"
    fi
    [ ! -e "$run/$name" ] || fail "$name produced a program"
    if grep -q 'C++L Trust Report' "$run/$name.log"; then
        cat "$run/$name.log" >&2
        fail "$name was reported"
    fi
    grep -qF -- "$diagnostic" "$run/$name.log" || {
        cat "$run/$name.log" >&2
        fail "$name was not refused for the stated reason: $diagnostic"
    }
    # Refused in the case itself: an error in the shared declarations would
    # refuse every case for a reason none of them states.
    if ! awk -v file="$run/$name.cpp:" -v shared="$shared_lines" '
        index($0, file) == 1 && index($0, ": error") > 0 {
            split(substr($0, length(file) + 1), position, ":")
            if (position[1] + 0 <= shared) refused_early = 1
        }
        END { exit refused_early }' "$run/$name.log"; then
        cat "$run/$name.log" >&2
        fail "$name was refused in the declarations every case shares"
    fi
}

# accept <name>: the program verifies with nothing unresolved.
accept() {
    local name="$1"
    { printf '%s\n' "$common"; cat; echo 'int main() { return 0; }'; } > "$run/$name.cpp"
    if ! "$CPPL" -std=c++20 "$run/$name.cpp" -o "$run/$name" --cppl-trust-report > "$run/$name.log" 2>&1; then
        cat "$run/$name.log" >&2
        fail "refused what should verify: $name"
    fi
    grep -Eq '^Unresolved obligations: +0$' "$run/$name.log" || fail "$name left an obligation unresolved"
}

common='type Percent = unsigned where (self <= 100u);
struct Config { unsigned limit; unsigned step; };
struct Outer { Config inner; unsigned tag; };
struct Buffer { unsigned items[3]; unsigned count; };
struct Gauge { Percent level; unsigned id; };
verified unsigned peek(const Config& c) ensures (result == c.limit) { return c.limit; }
verified unsigned by_value(Config c) ensures (result == c.step) { return c.step; }
verified unsigned level_of(Gauge g) ensures (result <= 100u) { return g.level; }
verified void advance(const Config& c, unsigned& s) expects (s < 1000u && c.step < 1000u) ensures (true) {
    s = s + c.step;
}
verified unsigned look(Config& c) ensures (result == c.limit) { return c.limit; }
verified unsigned touch(const Config& c) ensures (true) {
    unsafe { const_cast<Config&>(c).limit = 9u; }
    return 0u;
}'

shared_lines=$(printf '%s\n' "$common" | wc -l)
contract="does not satisfy its contract"

# --- A false claim through each flow -----------------------------------------

refuse copied_from_a_parameter "$contract" <<'CPP'
verified unsigned f(const Config& c) ensures (result == c.step) { Config d = c; return d.limit; }
CPP

refuse returned_local "$contract" <<'CPP'
verified Config f(unsigned l) ensures (result.step == 2u) { Config c{l, 1u}; return c; }
CPP

refuse handed_by_reference "$contract" <<'CPP'
verified unsigned f() ensures (result == 101u) { Config c{100u, 5u}; return peek(c); }
CPP

refuse handed_by_value "$contract" <<'CPP'
verified unsigned f() ensures (result == 100u) { Config c{100u, 5u}; return by_value(c); }
CPP

refuse initialized_from_a_call "$contract" <<'CPP'
verified Config make(unsigned l) ensures (result.limit == l && result.step == 1u) { Config c{l, 1u}; return c; }
verified unsigned f() ensures (result == 8u) { Config d = make(7u); return d.limit; }
CPP

# Each member of an assembled value is the member at its own position.
refuse members_kept_in_order "$contract" <<'CPP'
verified Config f(const Config& c) ensures (result.limit == c.step) { Config d = c; return d; }
CPP

# The library compares the components of a pair by the program's own operator.
refuse pair_compared_by_the_program "a component of type 'Tone' is compared, which is modeled only for integers, 'bool' and enumerations the program declares no 'operator==' of" <<'CPP'
#include <utility>
enum class Tone { low, high };
constexpr bool operator==(Tone, Tone) { return true; }
verified bool f(std::pair<int, Tone> a, std::pair<int, Tone> b) ensures (!result || a.first == b.first) { return a == b; }
CPP

refuse nested_member "$contract" <<'CPP'
verified unsigned f(const Outer& o) ensures (result == o.tag) { Config d = o.inner; return d.step; }
CPP

refuse array_member "$contract" <<'CPP'
verified unsigned f() ensures (result == 5u) { Buffer b{{5u, 6u, 7u}, 3u}; Buffer c = b; return c.items[1]; }
CPP

refuse assigned_whole "$contract" <<'CPP'
verified unsigned f(const Config& c) ensures (result == c.step) { Config d{0u, 0u}; d = c; return d.limit; }
CPP

refuse returned_and_passed_on "$contract" <<'CPP'
verified Config make(unsigned l) ensures (result.limit == l && result.step == 1u) { Config c{l, 1u}; return c; }
verified Config pass_through(const Config& c) ensures (result.limit == c.limit && result.step == c.step) { return c; }
verified unsigned f() ensures (result == 7u) { return peek(pass_through(make(6u))); }
CPP

refuse member_of_the_implicit_object "$contract" <<'CPP'
struct Holder {
    Config cfg;
    verified Config config() const ensures (result.limit == cfg.step) { return cfg; }
};
CPP

refuse by_value_parameter_written "$contract" <<'CPP'
verified unsigned f(Config c) ensures (result == 6u) { c.limit = 5u; return peek(c); }
CPP

# SPEC: STORAGE-009
# --- What a call may have written is not kept --------------------------------

# A member handed by mutable reference beside its own struct is what the callee
# left there, not what it was.
refuse aliased_member_not_kept "$contract" <<'CPP'
verified unsigned f() ensures (result == 5u) { Config c{100u, 5u}; advance(c, c.step); return c.step; }
CPP

# A struct a callee may write is what its contract states afterwards, and no
# more: this one states nothing of its members' preservation.
refuse written_struct_not_kept "$contract" <<'CPP'
verified unsigned f() ensures (result == 11u) { Config c{11u, 2u}; unsigned seen = look(c); return c.limit; }
CPP

# Each member of a written struct is afterwards its own member of the value the
# callee's contract states, not another one.
refuse members_rebound_in_order "$contract" <<'CPP'
verified void hold(Config& c) expects (c.limit == 1u && c.step == 2u) ensures (c.limit == 1u && c.step == 2u) {}
verified unsigned f() ensures (result == 2u) { Config c{1u, 2u}; hold(c); return c.limit; }
CPP

# A callee whose unsafe code may write what it is handed writes every member of
# a struct it gets by `const` reference.
refuse unsafe_callee_struct_not_kept "$contract" <<'CPP'
verified unsigned f() ensures (result == 100u) { Config c{100u, 5u}; unsigned t = touch(c); return c.limit; }
CPP

refuse unsafe_callee_nested_member_not_kept "$contract" <<'CPP'
verified unsigned f() ensures (result == 2u) {
    Outer o{{1u, 2u}, 3u};
    unsigned t = touch(o.inner);
    return o.inner.step;
}
CPP

# Every member a call may write must be followed, and a member of a by-value
# parameter this body never writes is not: it would keep the value it arrived
# with.
refuse untracked_member_of_a_written_struct "would keep reading the value it held before the call" <<'CPP'
verified unsigned f(Config c) ensures (result == c.step) { c.limit = 5u; unsigned t = touch(c); return c.step; }
CPP

# A write to any member of a struct reaches whatever may be that member: here a
# reference parameter, which may designate a member of the implicit object.
refuse reference_parameter_beside_a_written_member "$contract" <<'CPP'
struct Holder {
    Config cfg;
    verified unsigned m(unsigned& x) expects (x < 10u) ensures (result == 0u) {
        unsigned before = x;
        unsigned seen = look(cfg);
        return x - before;
    }
};
CPP

# --- A refined member no proof establishes ------------------------------------

# SPEC: REFINE-046
refuse refined_member_violated_through_a_copy "is not shown to satisfy refinement type 'Percent'" <<'CPP'
verified unsigned f() ensures (true) { Gauge g{50u, 1u}; unsafe { g.level = 300u; } Gauge h = g; return h.level; }
CPP

refuse refined_member_violated_through_an_assignment "is not shown to satisfy refinement type 'Percent'" <<'CPP'
verified unsigned f() ensures (true) {
    Gauge g{50u, 1u};
    Gauge h{10u, 2u};
    unsafe { g.level = 300u; }
    h = g;
    return h.level;
}
CPP

# SPEC: REFINE-031, REFINE-041, REFINE-053, REFINE-055
refuse refined_member_owed_where_passed "call-site precondition for 'f -> level_of' is not proven" <<'CPP'
verified unsigned f() ensures (true) { Gauge g{50u, 1u}; unsafe { g.level = 300u; } return level_of(g); }
CPP

refuse refined_member_owed_where_returned "$contract" <<'CPP'
verified Gauge f() ensures (true) { Gauge g{50u, 1u}; unsafe { g.level = 300u; } return g; }
CPP

refuse refined_member_of_a_constructed_result "is not shown to satisfy refinement type 'Percent'" <<'CPP'
verified Gauge f(unsigned v) ensures (true) { Gauge g{v, 1u}; return g; }
CPP

# SPEC: COVERAGE-057, COVERAGE-058
# --- A copy that runs code of the program -------------------------------------

refuse user_provided_copy_constructor "the copy constructor of 'Meter' is user-provided" <<'CPP'
struct Meter {
    unsigned reading;
    Meter(unsigned value) : reading(value) {}
    Meter(const Meter& other) : reading(other.reading + 1u) {}
};
verified unsigned read(Meter m) ensures (result == m.reading) { return m.reading; }
verified unsigned f(const Meter& m) ensures (result == m.reading) { return read(m); }
CPP

# The copy C++ defines for a struct copies each member with that member's own
# copy constructor, which runs the program's code where it provides one.
refuse user_provided_copy_constructor_of_a_member "the copy constructor of 'Meter' is user-provided" <<'CPP'
struct Meter {
    unsigned reading;
    Meter(unsigned value) : reading(value) {}
    Meter(const Meter& other) : reading(other.reading + 1u) {}
};
struct Panel { Meter meter; unsigned id; };
verified unsigned read(Panel p) ensures (result == p.meter.reading) { return p.meter.reading; }
verified unsigned f(const Panel& p) ensures (result == p.meter.reading) { return read(p); }
CPP

refuse user_provided_move_constructor "the move constructor of 'Mover' is user-provided" <<'CPP'
struct Mover {
    unsigned value;
    Mover(unsigned v) : value(v) {}
    Mover(const Mover&) = default;
    Mover(Mover&& other) : value(other.value + 1u) {}
};
verified unsigned f(Mover m) ensures (result == m.value) { Mover d = static_cast<Mover&&>(m); return d.value; }
CPP

refuse user_provided_copy_assignment "the copy assignment operator of 'Pair' is user-provided" <<'CPP'
struct Pair {
    unsigned first;
    unsigned second;
    Pair& operator=(const Pair& other) { first = other.second; second = other.first; return *this; }
};
verified unsigned f(const Pair& p) ensures (result == p.first) { Pair q{0u, 0u}; q = p; return q.first; }
CPP

# --- What is not modeled, named --------------------------------------------------

# SPEC: EDGECASE-042
refuse constructed_by_a_constructor_of_its_own "constructing 'Made' runs a constructor that is not modeled" <<'CPP'
struct Made {
    unsigned v;
    Made(unsigned x) : v(x + 1u) {}
};
verified unsigned get(Made m) ensures (result == m.v) { return m.v; }
verified unsigned f() ensures (result == 3u) { return get(3u); }
CPP

refuse member_of_an_unmodeled_type "component 'scale' has an unmodeled type 'double'" <<'CPP'
struct Reading { unsigned raw; double scale; };
verified Reading make_reading() ensures (true) { Reading r{1u, 2.0}; return r; }
verified unsigned f() ensures (true) { Reading r = make_reading(); return r.raw; }
CPP

refuse conditional_between_two_structs "return path 'f path" <<'CPP'
verified Config made(unsigned l) ensures (result.limit == l) { Config c{l, 1u}; return c; }
verified unsigned f(const Config& a, bool first) ensures (result == a.limit) {
    Config d = first ? a : made(1u);
    return d.limit;
}
CPP

refuse conditional_call_unmet "call-site precondition for 'f -> made' is not proven" <<'CPP'
verified Config made(unsigned l) expects (l < 8u) ensures (result.limit == l) { Config c{l, 1u}; return c; }
verified Config f(unsigned x) ensures (true) {
    return x < 8u ? Config{0u, 1u} : made(x);
}
CPP

refuse conditional_assigned_other "return path 'f path" <<'CPP'
verified unsigned f(const Config& a, unsigned x) ensures (result == a.limit) {
    Config d{0u, 1u};
    d = x == 0u ? a : Config{x, 1u};
    return d.limit;
}
CPP

refuse conditional_copy_runs_code "the copy constructor of 'const Counted' is user-provided" <<'CPP'
struct Counted {
    unsigned value;
    explicit Counted(unsigned v) : value(v) {}
    Counted(const Counted& other) : value(other.value + 1u) {}
};
verified unsigned f(const Counted& a, const Counted& b, bool first) ensures (true) {
    const Counted c = first ? a : b;
    return c.value;
}
CPP

refuse conditional_member_of_the_other "return path 'f path" <<'CPP'
verified unsigned f(const Config& a, const Config& b, bool first) ensures (result == a.limit) {
    const Config d = first ? a : b;
    return d.limit;
}
CPP

# SPEC: CLASS-015, CLASS-020
# --- A parameter whose destruction runs a destructor of the program's ----------
# Its function owes the destructor's precondition wherever it ends, whether or
# not it names the parameter: an unmet one is refused by proof, named or not,
# through a member, an array, a base, a template or a member function, on each
# path and where an exception leaves. One whose effects are not verified, or
# that a standard wrapper runs, is refused by name.
guard='struct Guard { unsigned held; verified ~Guard() expects (held == 0u) {} };'
destroyed() {
    echo "$1 is passed by value, and destroying its type '$2' may run a destructor the program provides, which is not modeled for it: $3"
}
owed() {
    echo "call-site precondition for '$1 -> $2' is not proven"
}

refuse parameter_destroyed "$(owed f Guard::~Guard)" <<CPP
$guard
verified unsigned f(Guard g) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_unnamed "$(owed f Guard::~Guard)" <<CPP
$guard
verified unsigned f(unsigned x, Guard) ensures (result == x) { return x; }
CPP

refuse parameter_destroyed_contradiction "$(owed f Never::~Never)" <<'CPP'
struct Never { verified ~Never() expects (false) {} };
verified unsigned f(Never n) ensures (result == 1u) { return 1u; }
CPP

# What it was passed with holds of it only until the body writes it.
refuse parameter_destroyed_written "$(owed f Guard::~Guard)" <<CPP
$guard
verified unsigned f(Guard g) expects (g.held == 0u) ensures (result == 1u) { g.held = 1u; return 1u; }
CPP

refuse parameter_destroyed_one_path "$(owed f Guard::~Guard)" <<CPP
$guard
verified unsigned f(Guard g, bool early) ensures (result <= 1u) {
    if (early) { return 1u; }
    g.held = 0u;
    return 0u;
}
CPP

refuse parameter_destroyed_past_the_end "$(owed f Guard::~Guard)" <<CPP
$guard
verified void f(Guard g) ensures (true) { const unsigned seen = g.held; }
CPP

refuse parameter_destroyed_by_exception "$(owed f Guard::~Guard)" <<CPP
$guard
verified unsigned may_throw(unsigned v) ensures (result <= 8u) { if (v > 8u) { throw 1; } return v; }
verified unsigned f(Guard g, unsigned v) ensures (result <= 8u) {
    const unsigned seen = may_throw(v);
    g.held = 0u;
    return seen;
}
CPP

refuse parameter_destroyed_member "$(owed f Guard::~Guard)" <<CPP
$guard
struct Pair { unsigned id; Guard guards[2]; };
verified unsigned f(Pair p) expects (p.guards[0].held == 0u) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_base "$(owed f Guard::~Guard)" <<CPP
$guard
struct Derived : Guard { unsigned id; };
verified unsigned f(Derived d) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_private "$(owed f Slot::~Slot)" <<'CPP'
class Slot { unsigned taken; public: verified ~Slot() expects (taken == 0u) {} };
verified unsigned f(Slot s) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_template "$(owed 'f' Guard::~Guard)" <<CPP
$guard
template <class T> verified unsigned f(T t) ensures (result == 1u) { return 1u; }
void use(Guard& g) { f<Guard>(g); }
CPP

refuse parameter_destroyed_method "$(owed Desk::take Guard::~Guard)" <<CPP
$guard
struct Desk { unsigned id; verified unsigned take(Guard g) const ensures (result == id) { return id; } };
CPP

refuse parameter_destroyed_unverified "$(destroyed "parameter 'l'" 'const Logged' "destructor 'Logged::~Logged' runs where the object's lifetime ends, and its effects are not modeled: it is not verified")" <<'CPP'
extern unsigned* sink;
struct Logged { unsigned held; ~Logged() { *sink = held; } };
verified unsigned f(const Logged l) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_unmodeled_member "$(destroyed "parameter 'g'" Guard 'it has destruction but no tracked receiver representation')" <<'CPP'
struct Guard { unsigned held; double scale; verified ~Guard() {} };
verified unsigned f(Guard g) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_optional "$(destroyed "parameter 'o'" 'std::optional<Guard>' "its class is the standard library's")" <<CPP
#include <optional>
$guard
verified unsigned f(std::optional<Guard> o) ensures (result == 1u) { return 1u; }
CPP

# CLASS-020, STDMODEL-004. The active alternative can be the second one.
refuse parameter_destroyed_variant "$(destroyed "parameter 'o'" 'std::variant<int, Guard>' "its class is the standard library's")" <<CPP
#include <variant>
$guard
verified unsigned f(std::variant<int, Guard> o) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_vector "$(destroyed "parameter 'o'" 'std::pair<int, std::vector<Guard>>' "its class is the standard library's")" <<CPP
#include <utility>
#include <vector>
$guard
verified unsigned f(std::pair<int, std::vector<Guard>> o) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_list "parameter 'o' is passed by value, and destroying its type 'std::list<Guard>' may run a destructor the program provides" <<CPP
#include <list>
$guard
verified unsigned f(std::list<Guard> o) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_owned "parameter 'o' is passed by value, and destroying its type 'std::unique_ptr<Guard>' may run a destructor the program provides" <<CPP
#include <memory>
$guard
verified unsigned f(std::unique_ptr<Guard> o) ensures (result == 1u) { return 1u; }
CPP

# What the pointer owns may be of a class derived from the one it names.
refuse parameter_destroyed_overridden "parameter 'o' is passed by value, and destroying its type 'std::unique_ptr<Base>' may run a destructor the program provides" <<'CPP'
#include <memory>
struct Base { unsigned held; virtual ~Base() = default; };
verified unsigned f(std::unique_ptr<Base> o) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_deleter "parameter 'o' is passed by value, and destroying its type 'std::unique_ptr<int, Release>' may run a destructor the program provides" <<'CPP'
#include <memory>
struct Release { void operator()(int* held) const { *held = 0; } };
verified unsigned f(std::unique_ptr<int, Release> o) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_deallocation "parameter 'o' is passed by value, and destroying its type 'std::unique_ptr<Own>' may run a destructor the program provides" <<'CPP'
#include <memory>
#include <cstdlib>
struct Own { unsigned held; static void operator delete(void* storage) { std::free(storage); } };
verified unsigned f(std::unique_ptr<Own> o) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_allocator "parameter 'o' is passed by value, and destroying its type 'std::list<int, Pool<int>>' may run a destructor the program provides" <<'CPP'
#include <list>
#include <memory>
template <class T> struct Pool : std::allocator<T> {
    template <class U> struct rebind { using other = Pool<U>; };
    Pool() = default;
    template <class U> Pool(const Pool<U>&) {}
};
verified unsigned f(std::list<int, Pool<int>> o) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_erased "parameter 'o' is passed by value, and destroying its type 'std::shared_ptr<int>' may run a destructor the program provides" <<'CPP'
#include <memory>
verified unsigned f(std::shared_ptr<int> o) ensures (result == 1u) { return 1u; }
CPP

refuse parameter_destroyed_class_template "$(destroyed "parameter 't'" 'Box<Guard>' 'destruction subobject is incomplete, a union or a template specialization')" <<CPP
$guard
template <class T> struct Box { T held; };
verified unsigned f(Box<Guard> t) ensures (result == 1u) { return 1u; }
CPP

# A caller passes one by a copy of an object it follows or from a braced list,
# to a verified function alone, and evaluates nothing beside it that may end by
# an exception: that would destroy the parameter before its function ran.
refuse argument_destroyed_copy "copying 'Guard' is not modeled from an object this body does not track member by member" <<CPP
$guard
verified unsigned take(Guard g) expects (g.held == 0u) ensures (result == 1u) { return 1u; }
verified unsigned f(const Guard& g) ensures (result == 1u) { return take(g); }
CPP

refuse argument_destroyed_original_kept "$(owed f Guard::~Guard)" <<CPP
$guard
verified unsigned take(Guard g) ensures (result == 1u) { g.held = 0u; return 1u; }
verified unsigned f() ensures (result == 1u) { Guard g{3u}; return take(g); }
CPP

refuse argument_destroyed_false_claim "$contract" <<CPP
$guard
verified unsigned take(Guard g) expects (g.held == 0u) ensures (result == g.held) { return g.held; }
verified unsigned f() ensures (result == 1u) { return take(Guard{0u}); }
CPP

refuse argument_destroyed_precondition "$(owed f take)" <<CPP
$guard
verified unsigned take(Guard g) expects (g.held == 0u) ensures (result == 1u) { return 1u; }
verified unsigned f() ensures (result == 1u) { return take(Guard{2u}); }
CPP

refuse argument_destroyed_unverified "parameter 'g' of 'take' is passed by value, and destroying its type 'Guard' runs a destructor the program provides, which only a verified function shows what it is handed" <<CPP
$guard
unsigned take(Guard g);
verified unsigned f() ensures (result == 1u) { Guard g{0u}; take(g); return 1u; }
CPP

refuse argument_destroyed_copied_by_program "is user-provided, so a copy of it runs code of the program" <<'CPP'
struct Guard {
    unsigned held;
    verified explicit Guard(unsigned start) ensures (held == start) : held(start) {}
    Guard(const Guard& other) : held(other.held + 1u) {}
    verified ~Guard() {}
};
verified unsigned take(Guard g) ensures (result == 1u) { return 1u; }
verified unsigned f() ensures (result == 1u) { Guard g(0u); return take(g); }
CPP

refuse argument_destroyed_before_the_call "it calls 'may_throw' at line" <<CPP
$guard
verified unsigned may_throw(unsigned v) ensures (result <= 8u) { if (v > 8u) { throw 1; } return v; }
verified unsigned take(Guard g, unsigned v) ensures (result == v) { g.held = 0u; return v; }
verified unsigned f(unsigned v) ensures (result <= 8u) { return take(Guard{3u}, may_throw(v)); }
CPP
grep -qF "where parameter 'g' of 'take' may already be initialized, and that call is not shown not to end by an exception" \
    "$run/argument_destroyed_before_the_call.log" || fail "the exposed argument is not named"

# Inside a 'try' block the statement has a continuation for the exception, and
# the parameter is destroyed on the way to it all the same.
refuse argument_destroyed_before_the_handler "where parameter 'g' of 'take' may already be initialized" <<CPP
$guard
verified unsigned may_throw(unsigned v) ensures (result <= 8u) { if (v > 8u) { throw 1; } return v; }
verified unsigned take(Guard g, unsigned v) ensures (result == v) { g.held = 0u; return v; }
verified unsigned f(unsigned v) ensures (true) {
    unsigned seen = 0u;
    try { seen = take(Guard{3u}, may_throw(v)); } catch (...) { seen = 1u; }
    return seen;
}
CPP

# Of two objects one argument initializes, the first is destroyed where the
# second's initialization ends by an exception.
refuse argument_destroyed_in_part "where a part of the 'Pair' initialized at" <<CPP
$guard
struct Pair { Guard first; Guard second; };
verified unsigned may_throw(unsigned v) ensures (result <= 8u) { if (v > 8u) { throw 1; } return v; }
verified unsigned take(Pair p) ensures (result == 1u) { p.first.held = 0u; p.second.held = 0u; return 1u; }
verified unsigned f(unsigned v) ensures (result == 1u) { return take(Pair{{3u}, {may_throw(v)}}); }
CPP

# So is every part of a local built from a list, whatever the later part is:
# a member, a base, an element or a scalar, and whether or not a handler is
# entered afterwards.
build_refused() {
    refuse "$1" "where a part of the '$2' initialized at" <<CPP
$guard
struct Pair { Guard first; Guard second; };
struct Tail { Guard first; unsigned second; };
struct Based : Guard { unsigned second; };
struct Enclosing { unsigned id; Pair pair; unsigned last; };
verified unsigned may_throw(unsigned v) ensures (result <= 8u) { if (v > 8u) { throw 1; } return v; }
verified unsigned f(unsigned v) ensures (result <= 1u) { $3 return 1u; }
CPP
}
build_refused built_member_destroyed Pair \
    "Pair p{{1u}, {may_throw(v)}}; p.first.held = 0u; p.second.held = 0u;"
build_refused built_member_destroyed_copied Pair \
    "Pair p = Pair{Guard{1u}, Guard{may_throw(v)}}; p.first.held = 0u; p.second.held = 0u;"
build_refused built_member_destroyed_elided Pair \
    "Pair p{1u, may_throw(v)}; p.first.held = 0u; p.second.held = 0u;"
build_refused built_member_destroyed_by_scalar Tail \
    "Tail p{{1u}, may_throw(v)}; p.first.held = 0u;"
build_refused built_base_destroyed Based \
    "Based p{{1u}, may_throw(v)}; p.held = 0u;"
build_refused built_element_destroyed "Guard[2]" \
    "Guard p[2]{{1u}, {may_throw(v)}}; p[0].held = 0u; p[1].held = 0u;"
build_refused built_nested_destroyed Enclosing \
    "Enclosing p{v, {{1u}, {1u}}, may_throw(v)}; p.pair.first.held = 0u; p.pair.second.held = 0u;"
build_refused built_member_destroyed_handled Pair \
    "try { Pair p{{1u}, {may_throw(v)}}; p.first.held = 0u; p.second.held = 0u; } catch (...) { return 0u; }"

# A temporary bound to a reference is destroyed by the caller where the
# full-expression ends, which nothing here models.
refuse argument_destroyed_temporary "verified function 'f' has a body this implementation cannot state as a value" <<CPP
$guard
verified unsigned look(const Guard& g) ensures (result == 1u) { return 1u; }
verified unsigned f() ensures (result == 1u) { return look(Guard{3u}); }
CPP

refuse argument_destroyed_temporary_statement "verified function 'f' has a body this implementation cannot state as a value" <<CPP
$guard
verified unsigned look(const Guard& g) ensures (result == 1u) { return 1u; }
verified unsigned f() ensures (result == 1u) { look(Guard{3u}); return 1u; }
CPP

refuse closure_parameter_destroyed "the lambda at line" <<CPP
$guard
verified unsigned f(const Guard& g) ensures (result == 1u) { auto take = [](Guard) { return 1u; }; return take(g); }
CPP

# --- The twins: a struct whose copies C++ defines, proven ----------------------

accept defaulted_copy_constructor <<'CPP'
struct Meter {
    unsigned reading;
    Meter(const Meter&) = default;
};
verified unsigned read(Meter m) ensures (result == m.reading) { return m.reading; }
verified unsigned f(const Meter& m) ensures (result == m.reading) { return read(m); }
CPP

accept refined_member_kept_through_a_copy <<'CPP'
verified unsigned f() ensures (result <= 100u) { Gauge g{50u, 1u}; Gauge h = g; return level_of(h); }
CPP

accept members_rebound_to_what_the_callee_states <<'CPP'
verified void hold(Config& c) expects (c.limit == 1u && c.step == 2u) ensures (c.limit == 1u && c.step == 2u) {}
verified unsigned f() ensures (result == 2u) { Config c{1u, 2u}; hold(c); return c.step; }
CPP

accept sibling_of_an_aliased_member_kept <<'CPP'
verified unsigned f() ensures (result == 100u) { Config c{100u, 5u}; advance(c, c.step); return c.limit; }
CPP

# A parameter whose destruction runs no destructor of the program's: trivial,
# defaulted, or a standard class's, modeled or not, alone, as a member or as a
# base. An array parameter is a pointer, and a reference ends no lifetime.
accept parameter_destroyed_silently <<'CPP'
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <variant>
#include <vector>
struct Meter { unsigned reading; ~Meter() = default; };
struct Last final { unsigned held; virtual ~Last() = default; };
struct Named : Meter { std::string name; std::optional<Meter> last; };
struct Guard { unsigned held; verified ~Guard() expects (held == 0u) {} };
verified unsigned f(Meter m, Meter) ensures (result == m.reading) { return m.reading; }
verified unsigned g(std::vector<unsigned> v, std::string s, std::optional<std::vector<unsigned>> o, std::variant<int, Meter> w) ensures (result == 1u) { return 1u; }
verified unsigned h(Named n) ensures (result == 1u) { return 1u; }
verified unsigned i(std::list<Meter> l, std::map<int, std::string, std::greater<int>> m, std::unordered_map<int, Named> u) ensures (result == 1u) { return 1u; }
verified unsigned j(std::unique_ptr<Meter> p, std::unique_ptr<Last> q, std::unique_ptr<int[]> a, std::out_of_range e) ensures (result == 1u) { return 1u; }
verified unsigned k(const Guard& a, Guard* b, Guard c[2]) ensures (result == 1u) { return 1u; }
verified unsigned scoped() ensures (result == 1u) { Guard g{0u}; return 1u; }
CPP

echo 'every false claim, unkept member, unestablished refinement, unmet destruction and copy running program code is refused'
