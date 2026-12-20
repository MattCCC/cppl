#!/usr/bin/env bash
# SPEC: DEP-002, DEP-006, DEP-007
# What a parameter or a result refined by an earlier parameter cannot let
# through: a membership the caller does not establish, a claim the membership
# does not imply, an index that is not an earlier parameter the body cannot
# modify, and a definition that drops or changes what its declaration states.
# The accepted counterpart is `fixtures/dependent_signatures.cpp`, driven by
# `e2e/dependent_signatures.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/dependent-signatures.XXXXXX")

fail() {
    echo "$1" >&2
    cat "$2" >&2
    exit 1
}

# program: the families every case uses, then the case on standard input.
program() {
    printf '%s\n' 'type Index(unsigned n) = unsigned where (self < n);' \
        'type Window(unsigned lo, unsigned hi) = unsigned where (lo <= self && self < hi);'
    cat
    printf 'int main() { return 0; }\n'
}

# refuse <name> <diagnostic>...: the case, refused in C++17 and C++23 with every
# diagnostic, producing no program and no report, and never by an internal error.
refuse() {
    local name="$1"
    shift
    program > "$run/$name.cpp"
    refused "$run/$name.cpp" "$@"
}

# refused <file> <diagnostic>...
refused() {
    local name
    name=$(basename "$1" .cpp)
    local file="$1"
    shift
    local standard status diagnostic log
    for standard in c++17 c++23 c++26; do
        log="$run/$name.$standard.log"
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$file" -o "$run/$name.$standard" > "$log" 2>&1 ||
            status=$?
        [ "$status" -ne 0 ] || fail "$name was accepted in $standard" "$log"
        [ ! -e "$run/$name.$standard" ] || fail "a program was produced for $name in $standard" "$log"
        if grep -qE "PROVEN|C\+\+L Trust Report|\[internal\]" "$log"; then
            fail "$name was described as proven, or failed internally, in $standard" "$log"
        fi
        for diagnostic in "$@"; do
            grep -qF -- "$diagnostic" "$log" || fail "$name was not refused in $standard with: $diagnostic" "$log"
        done
    done
}

refused "$FIXTURES/dependent_signatures_claims.cpp" \
    "dependent_signatures_claims.cpp:8:5: error [kernel-rejection]: law 'beyond' is not proven" \
    "dependent_signatures_claims.cpp:14:12: error [proof-failure]: verified function 'past' does not satisfy its contract" \
    "dependent_signatures_claims.cpp:20:12: error [proof-failure]: verified function 'reaches' does not satisfy its contract" \
    "dependent_signatures_claims.cpp:28:12: error [proof-failure]: verified function 'hides' does not satisfy its contract" \
    "dependent_signatures_claims.cpp:40:12: error [proof-failure]: call-site precondition for 'outside_the_first -> upper' is not proven" \
    "dependent_signatures_claims.cpp:46:12: error [proof-failure]: call-site precondition for 'outside_the_second -> upper' is not proven"

# SPEC: DEP-006
# The membership says what it says and no more.
refuse proof_without_the_membership "does not establish law 'same'" <<'CPP'
law same(unsigned n, Index<n> i) proves (i < n);
proof same_holds(unsigned n, unsigned i) proves (same(n, i)) { refl; }
CPP
refuse another_parameter "verified function 'other' does not satisfy its contract" <<'CPP'
verified unsigned other(const unsigned n, const Index<n> i, const unsigned m) ensures (result < m) { return i + 0u * n; }
CPP

# SPEC: DEP-003, DEP-006, DEP-007, REFINE-003, REFINE-011, REFINE-015.
# Neither branch may strengthen the bound. The universal and the equality
# keep their own binder even when the index reads an outer one.
refuse conditional_bound "law 'wrong' is not proven" <<'CPP'
pure unsigned cap(unsigned x) { if (x <= 10u) return x; return 10u; }
type Bound(unsigned n) = unsigned where (self <= n);
law wrong(unsigned n, Bound<cap(n)> i) proves (i < 10u);
CPP
refuse conditional_capture "law 'wrong' is not proven" <<'CPP'
pure unsigned cap(unsigned x) { if (x <= 10u) return x; return 10u; }
law wrong(unsigned n) proves (forall (unsigned m) { forall (Index<cap(m)> i) { i < n } });
CPP
refuse index_requires_membership "law 'wrong' is not proven" <<'CPP'
type Small = unsigned where (self <= 10u);
type Bound(Small n) = unsigned where (self <= n);
law wrong(unsigned n) proves (Eq<Bound<n>>(0u, 0u));
CPP
refuse conditional_result "verified function 'wrong' does not satisfy its contract" <<'CPP'
pure unsigned cap(unsigned x) { if (x <= 10u) return x; return 10u; }
verified auto wrong(const unsigned n) -> Index<cap(n)> { return cap(n); }
CPP
refuse lost_parent "verified function 'wrong' does not satisfy its contract" <<'CPP'
type Low = unsigned where (self < 10u);
type Both = Low where (self > 0u);
verified Both wrong() { return 12u; }
CPP
refuse parity_mask "verified function 'wrong' does not satisfy its contract" <<'CPP'
type Even = unsigned where ((self & 1u) == 0u);
verified Even wrong(unsigned x) { return x & ~2u; }
CPP
refuse unchecked_subtype "verified function 'wrong' does not satisfy its contract" <<'CPP'
pure unsigned cap(unsigned x) { if (x <= 10u) return x; return 10u; }
type Upper = unsigned where (self <= 100u);
type Stable = unsigned where (cap(self) == self);
verified Stable wrong(Upper x) { return x; }
CPP
# SPEC: DEP-006, DEP-007
# A caller owes each membership for the arguments it passes.
refuse suffix_caller "call-site precondition for 'outside -> held' is not proven" <<'CPP'
verified unsigned held(unsigned const n, Index<n> const i) ensures (result < n) { return i; }
verified unsigned outside() ensures (true) { return held(4u, 4u); }
CPP
refuse suffix_mutable_index "a dependent signature index must read a by-value parameter the body cannot modify" <<'CPP'
verified unsigned held(unsigned n, Index<n> const i) ensures (result < n) { return i; }
CPP
refuse recursive_caller "call-site precondition for 'down -> down' is not proven" <<'CPP'
verified unsigned down(const unsigned n, const Index<n> i) ensures (result == 0u) decreases (i) {
    if (i == 0u) { return 0u; }
    return down(i, i);
}
CPP
refuse template_caller "call-site precondition for 'caller -> within" <<'CPP'
template <class T> verified unsigned within(const unsigned n, const Index<n> i, T) ensures (result < n) { return i; }
verified unsigned caller() ensures (true) { return within(4u, 4u, 1); }
CPP
refuse template_argument_caller "call-site precondition for 'caller -> shifted" <<'CPP'
template <unsigned Extra>
verified unsigned shifted(const unsigned n, const Index<n + Extra> i) ensures (true) { return i + 0u * n; }
verified unsigned held() ensures (true) { return shifted<3u>(4u, 6u); }
verified unsigned caller() ensures (true) { return shifted<2u>(4u, 6u); }
CPP

# SPEC: DEP-002, DEP-006
# An index reads a parameter before its own, one whose value the body cannot
# change, and is defined wherever the parameter is.
refuse later_parameter "use of undeclared identifier 'n'" <<'CPP'
verified unsigned early(const Index<n> i, const unsigned n) ensures (true) { return i + 0u * n; }
CPP
refuse itself "use of undeclared identifier 'i'" <<'CPP'
verified unsigned own(const Index<i> i) ensures (true) { return i; }
CPP
refuse law_later_parameter "use of undeclared identifier 'n'" <<'CPP'
law early(Index<n> i, unsigned n) proves (true);
CPP
by_value="a dependent signature index must read a by-value parameter the body cannot modify: declare it const"
refuse modified_index "$by_value" <<'CPP'
verified auto changed(unsigned n, const unsigned i) -> Index<n> expects (i < n) { n = 0u; return i; }
CPP
refuse mutable_record_index "a dependent signature index reads a parameter with a mutable member" <<'CPP'
struct Range { mutable unsigned bound; };
verified unsigned carry(const Range n, const Index<n.bound> i) ensures (result == i) {
    n.bound = 0u;
    return i;
}
CPP
refuse mutable_nested_result "a dependent signature index reads a parameter with a mutable member" <<'CPP'
struct Field { mutable unsigned bound; };
struct Range { Field field; };
verified auto carry(const Range n) -> Index<n.field.bound> expects (n.field.bound > 0u) {
    n.field.bound = 0u;
    return 0u;
}
CPP
refused "$FIXTURES/dependent_records.cpp" "return path 'bad path 1' does not satisfy its contract" "value < 4"
refuse proof_instantiation "proof-only text may instantiate 'Next'" "ERASE-019" <<'CPP'
struct Item { unsigned value; };
type Within(unsigned n) = Item where (self.value < n);
template <unsigned N> using Next = Within<N + 1u>;
law forwarded() proves (forall (Next<4u> x) { x.value < 5u });
CPP
refuse wrong_record_argument "call-site precondition for 'outside -> carry' is not proven" <<'CPP'
struct Item { unsigned value; };
type Within(unsigned n) = Item where (self.value < n);
verified unsigned carry(const unsigned n, const Within<n> item) ensures (result < n) { return item.value; }
verified unsigned outside() ensures (true) { Item i{4u}; return carry(4u, i); }
CPP
refuse record_alias_write "this value is not shown to satisfy refinement type 'Within'" "value < 4" <<'CPP'
struct Item { unsigned value; };
type Within(unsigned n) = Item where (self.value < n);
template<unsigned N> using Next = Within<N + 1u>;
verified unsigned wrong() ensures (true) {
    Next<3u> x{3u};
    Item& alias = x;
    alias.value = 4u;
    return x.value;
}
CPP
refuse record_member "this value is not shown to satisfy refinement type 'Within'" "value < 4" <<'CPP'
struct Item { unsigned value; };
type Within(unsigned n) = Item where (self.value < n);
struct Wrapper { Within<4u> item; };
verified unsigned wrong() ensures (true) { Wrapper w{{4u}}; return w.item.value; }
CPP
refuse different_record_families "return path 'bad path 1' does not satisfy its contract" "value < 4" <<'CPP'
struct Item { unsigned value; };
namespace a { type Within(unsigned n) = Item where (self.value < n); }
namespace b { type Within(unsigned n) = Item where (self.value > n); }
verified a::Within<4u> bad(b::Within<4u> x) ensures (true) { return x; }
CPP
refuse shadowed_bound "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned n) expects (n == 3u) proves (forall (Index<n> n) { n < 2u });
CPP
refuse shadowed_existential "law 'wrong' is not proven" <<'CPP'
law wrong(unsigned n) expects (n == 3u) proves (exists (Index<n> n) { n == 3u });
CPP
refuse pointer_index "$by_value" <<'CPP'
verified auto pointed(const unsigned* const p, const unsigned i) -> Index<*p> expects (readable(p) && i < 1u) { return i; }
CPP
refuse reference_index "$by_value" <<'CPP'
verified unsigned through(const unsigned& n, const Index<n> i) ensures (result < n) { return i; }
CPP
refuse undefined_index "law 'quotient' is not proven" "counterexample: the goal is false when n = 0, d = 0, i = 0" <<'CPP'
law quotient(unsigned n, unsigned d, Index<(n / d)> i) proves (i <= n);
CPP
refuse undefined_result_index "verified function 'quotient' does not satisfy its contract" \
    "counterexample: the goal is false when n = 1, d = 0" <<'CPP'
verified auto quotient(const unsigned n, const unsigned d) -> Index<(n / d)> expects (n > 0u) { return 0u * d; }
CPP

# SPEC: DEP-006, TU-003
# A definition states the memberships its declaration does.
refuse definition_drops \
    "this verified declaration of 'held' states a different contract from its earlier one" <<'CPP'
verified unsigned held(const unsigned n, const Index<n> i) ensures (result < n);
verified unsigned held(const unsigned n, const unsigned i) ensures (result < n) { return i + 0u * n; }
CPP
refuse definition_changes \
    "this verified declaration of 'held' states a different contract from its earlier one" <<'CPP'
verified unsigned held(const unsigned n, const Index<n + 1u> i) ensures (true);
verified unsigned held(const unsigned n, const Index<n> i) ensures (true) { return i + 0u * n; }
CPP

# SPEC: DEP-006
# The family is the declaration Clang resolves, never one of equal spelling.
refuse hidden_family "dependent binder resolves to a different source refinement family" <<'CPP'
namespace inner {
template <unsigned n> using Index = unsigned;
verified unsigned held(const unsigned n, const Index<n> i) ensures (true) { return i + 0u * n; }
}
CPP

# SPEC: DEP-006, CLASS-008
# SPEC: DEP-008
# A member function's object may change under its body, so no index reads it.
by_object="a dependent signature index must read a by-value parameter the body cannot modify, never the object"
refuse member_index "$by_object" <<'CPP'
struct Table {
    unsigned width;
    verified unsigned held(const Index<width> i) const ensures (result < width) { return i; }
};
CPP
refuse this_index "$by_object" <<'CPP'
struct Table {
    unsigned width;
    verified auto held(const unsigned i) const -> Index<this->width> expects (i < width) { return i; }
};
CPP
refuse member_caller "call-site precondition for" "is not proven" <<'CPP'
struct Table {
    unsigned width;
    verified unsigned held(const unsigned n, const Index<n> i) const ensures (result < n) { return i; }
};
verified unsigned caller(const Table& table) ensures (true) { return table.held(4u, 4u); }
CPP
refuse member_result "does not satisfy its contract" <<'CPP'
struct Table {
    unsigned width;
    verified auto held(const unsigned n) const -> Index<n> { return n; }
};
CPP
refuse constructor_claim "does not satisfy its contract" <<'CPP'
struct Table {
    unsigned width;
    verified Table(const unsigned n, const Index<n> i) ensures (width + 1u < n) : width(i) {}
};
CPP

# SPEC: DEP-006, R.16
# The call relying on a default argument owes the membership for it.
refuse default_outside "call-site precondition for 'caller -> held' is not proven" <<'CPP'
verified unsigned held(const unsigned n = 4u, const Index<n> i = 3u) ensures (result < n) { return i; }
verified unsigned caller() ensures (true) { return held(3u); }
CPP

# SPEC: DEP-006
# The nearest family, and no other of its name, states the membership.
refuse nearest_family "verified function 'inner::held' does not satisfy its contract" <<'CPP'
namespace inner {
type Index(unsigned n) = unsigned where (self <= n);
verified unsigned held(const unsigned n, const Index<n> i) ensures (result < n) { return i; }
}
CPP
refuse enclosing_family "verified function 'inner::held' does not satisfy its contract" <<'CPP'
namespace inner {
type Index(unsigned n) = unsigned where (self <= 0u * n);
verified unsigned held(const unsigned n, const ::Index<n> i) ensures (result == 0u) { return i; }
}
CPP
refuse hiding_between "dependent binder resolves to a different source refinement family" <<'CPP'
namespace outer {
type Index(unsigned n) = unsigned where (self <= n);
namespace inner {
template <unsigned n> using Index = unsigned;
verified unsigned held(const unsigned n, const Index<n> i) ensures (true) { return i + 0u * n; }
}
}
CPP

# SPEC: DEP-006
# An index past a later parameter is the global it names, never that parameter,
# and a global the program may write is no index.
refuse hidden_global "verified function 'early' does not satisfy its contract" <<'CPP'
constexpr unsigned bound = 8u;
verified unsigned early(const Index<bound> i, const unsigned bound) ensures (result < bound) { return i; }
CPP
refuse hidden_global_caller "call-site precondition for 'caller -> early' is not proven" <<'CPP'
constexpr unsigned bound = 8u;
verified unsigned early(const Index<bound> i, const unsigned bound) ensures (true) { return i + 0u * bound; }
verified unsigned caller() ensures (true) { return early(9u, 10u); }
CPP
refuse written_global "a dependent index or its bound value has no modeled expression" <<'CPP'
unsigned bound = 8u;
verified unsigned early(const Index<bound> i, const unsigned bound) ensures (true) { return i + 0u * bound; }
CPP

echo 'refused where a membership is not established, not implied, or read from what the body may change'
