#!/usr/bin/env bash
# Refinement types that must be refused.
#
# SPEC: REFINE-008, REFINE-010, REFINEOBL-002, REFINEOBL-004, REFINEOBL-005,
# SPEC: REFINEOBL-007
#
# A refinement declaration asserts nothing. Every value that enters the type owes
# a proof of its predicate, and nothing here is accepted on the strength of the
# declaration. The contextual words the syntax uses keep their ordinary C++
# meaning everywhere else.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/refinement-negative.XXXXXX")

reject() {
    local name="$1"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "an invalid refinement was accepted: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if grep -q PROVEN "$run/$name.log"; then
        echo "an invalid refinement was described as proven: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    grep -q error "$run/$name.log"
}

accept() {
    local name="$1"
    cat > "$run/$name.cpp"
    if ! "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "valid source was refused: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    "$run/$name"
}

# SPEC: CORPUS-008
# Nothing bounds the value, so its membership is unproven. It is not assumed.
reject unproven_introduction <<'CPP'
type Percentage = int where (self >= 0 && self <= 100);
verified int wrong(int x) ensures (result == x) {
    Percentage p = x;
    return p;
}
CPP

# A value that provably fails the predicate.
reject false_introduction <<'CPP'
type Small = unsigned where (self < 10u);
verified unsigned wrong(unsigned x) ensures (result == 20u) {
    Small s = 20u;
    return s;
}
CPP

# The predicate a refinement inherits is not discarded: 5 is below 10 and not
# below 3.
reject inherited_predicate <<'CPP'
type Small = unsigned where (self < 10u);
type Tiny = Small where (self < 3u);
verified unsigned wrong(unsigned x) ensures (result == 5u) {
    Tiny t = 5u;
    return t;
}
CPP

# SPEC: REFINE-020, REFINE-021, REFINE-030, REFINE-011
reject inherited_predicate_through_alias <<'CPP'
type Positive = int where (self > 0);
using Base = Positive;
type Bounded = Base where (self <= 100);
verified int wrong() ensures (result == 0) {
    Bounded value = 0;
    return value;
}
CPP
# SPEC: REFINEOBL-001, EDGECASE-067, DECLCOVER-006
reject ordinary_alias_cannot_drop_membership <<'CPP'
type Positive = int where (self > 0);
typedef Positive First;
using Second = First;
verified int wrong() ensures (result == 0) {
    Second value = 0;
    return value;
}
CPP
reject indexed_alias_cannot_drop_membership <<'CPP'
type Index(unsigned n) = unsigned where (self < n);
using Four = Index<4>;
verified unsigned wrong() ensures (result == 4u) {
    Four value = 4u;
    return value;
}
CPP
reject same_spelling_does_not_select_another_refinement <<'CPP'
namespace first { type Range = unsigned where (self < 10u); }
namespace second { type Range = unsigned where (self < 3u); }
verified unsigned wrong() ensures (result == 5u) {
    second::Range value = 5u;
    return value;
}
CPP

# SPEC: STMT-008, COVERAGE-039
# A refined result must hold on the path that returns.
reject false_refined_result <<'CPP'
type Small = unsigned where (self < 10u);
verified Small wrong(unsigned x) ensures (result == 20u) {
    return 20u;
}
CPP
reject ordinary_refined_return <<'CPP'
type Positive = int where (self > 0);
Positive manufacture();
CPP
reject ordinary_refined_return_definition <<'CPP'
type Positive = int where (self > 0);
Positive manufacture() { return 0; }
CPP
reject pure_does_not_prove_refined_return <<'CPP'
type Positive = int where (self > 0);
pure Positive manufacture() { return 0; }
CPP
reject ordinary_refined_reference_return <<'CPP'
type Positive = int where (self > 0);
Positive& manufacture();
CPP
reject ordinary_refined_reference_alias_return <<'CPP'
type Positive = int where (self > 0);
using Reference = Positive&;
Reference manufacture();
CPP
reject unverified_refined_storage <<'CPP'
type Positive = int where (self > 0);
int wrong() { Positive value = 0; return value; }
CPP
# A record built outside a verified body establishes its members without any
# obligation, exactly as a refined variable would, so naming the refinement at
# that boundary is refused (SPEC.md 17.6).
reject unchecked_refined_member_storage <<'CPP'
type Positive = int where (self > 0);
struct S { Positive value; };
S global{0};
CPP
# SPEC: REFINE-012, REFINE-043, BOUNDARYEX-005, COVERAGE-002
# Construction inside a verified body owes the member's predicate at the
# member's own place. The declaration is legal; this value is not.
reject refined_member_construction_is_checked <<'CPP'
type Positive = int where (self > 0);
struct S { Positive p; };
verified int f() ensures (result > 0) { S s{0}; return s.p; }
CPP
# SPEC: REFINE-048, DECLCOVER-009
# A write to a member crosses into the member's declared type through the same
# write path as every other write.
reject refined_member_write_is_checked <<'CPP'
type Positive = int where (self > 0);
struct S { Positive p; };
verified int f() ensures (result > 0) { S s{1}; s.p = 0; return s.p; }
CPP
# A member does not borrow a sibling's predicate: proving `a` says nothing
# about `b`.
reject a_member_does_not_borrow_a_sibling_predicate <<'CPP'
type Positive = int where (self > 0);
struct S { Positive a; int b; };
verified int f() ensures (result > 0) { S s{1, 0}; return s.b; }
CPP
# A reference denotes the member's storage, so writing through it crosses into
# the member's declared type. The obligation is owed at the write, not deferred
# to the read (SPEC.md 17.6, Annex I REFINEOBL-007).
reject a_reference_write_cannot_bypass_a_member_predicate <<'CPP'
type Positive = int where (self > 0);
struct S { Positive x; };
verified int f() ensures (result > 0) {
    S s{3};
    int& r = s.x;
    r = 0;
    return s.x;
}
CPP
reject unchecked_refined_array <<'CPP'
type Positive = int where (self > 0);
Positive values[2] = {0, 0};
CPP
reject mutable_reference_cannot_bypass_membership <<'CPP'
type Positive = int where (self > 0);
verified int wrong() ensures (result == 0) {
    Positive x = 1;
    int& r = x;
    r = 0;
    return x;
}
CPP
# SPEC: REFINE-022, REFINE-034, INTERACT-010, INTERACT-011
reject refined_reference_does_not_keep_a_stale_fact <<'CPP'
type Positive = int where (self > 0);
verified int wrong() ensures (result > 0) {
    int x = 1;
    const Positive& r = x;
    x = 0;
    return r;
}
CPP
reject refined_reference_binding_requires_membership <<'CPP'
type Positive = int where (self > 0);
verified int wrong() ensures (result == 0) {
    int x = 0;
    const Positive& r = x;
    return x;
}
CPP
reject refined_reference_write_requires_membership <<'CPP'
type Positive = int where (self > 0);
verified int wrong() ensures (result == 0) {
    int x = 1;
    Positive& r = x;
    r = 0;
    return x;
}
CPP
reject reference_update_observes_current_version <<'CPP'
verified unsigned wrong() ensures (result == 2u) {
    unsigned x = 1u;
    unsigned& r = x;
    x = 8u;
    ++r;
    return x;
}
CPP
# SPEC: VERIFIED-033
# A reference bound to a temporary names a new object of its type, so the
# temporary owes the refinement where it is bound (C++ [class.temporary]).
reject reference_to_a_temporary_owes_its_refinement <<'CPP'
type Positive = int where (self > 0);
verified int wrong() ensures (result > 0) {
    const Positive& r = 1 - 1;
    return r;
}
CPP
reject reference_to_parameter_tracks_mutation <<'CPP'
verified int wrong(int x) ensures (result == x) {
    int& r = x;
    r = 0;
    return r;
}
CPP
# SPEC: REFINE-009, REFINEOBL-006
reject implicit_refined_postcondition <<'CPP'
type Positive = int where (self > 0);
verified Positive wrong() { return 0; }
CPP
reject implicit_refined_postcondition_on_every_path <<'CPP'
type Positive = int where (self > 0);
verified Positive wrong(bool b) {
    if (b) return 1;
    return 0;
}
CPP

# A branch that does not establish the predicate does not discharge it.
reject wrong_branch_fact <<'CPP'
type NonNegative = int where (self >= 0);
verified int wrong(int x) ensures (result == x) {
    if (x <= 0) {
        NonNegative n = x;
        return n;
    }
    return x;
}
CPP

# SPEC: DEP-001
# An index the value does not satisfy.
reject index_out_of_range <<'CPP'
type Index(unsigned n) = unsigned where (self < n);
verified unsigned wrong(unsigned x) ensures (result == 9u) {
    Index<8> i = 9u;
    return i;
}
CPP

# An assignment into a refined local owes the predicate exactly as the
# declaration did. A write is not a way around the obligation.
reject unproven_assignment <<'CPP'
type NonNegative = int where (self >= 0);
verified int wrong(int x) ensures (result == x) {
    NonNegative n = 0;
    n = x;
    return n;
}
CPP

# An update is the assignment it means, so it owes the predicate too.
reject unproven_update <<'CPP'
type Small = unsigned where (self < 10u);
verified unsigned wrong(unsigned x) ensures (result == 20u) {
    Small s = 0u;
    s += 20u;
    return s;
}
CPP

# The stricter direction of the subset relation needs the implication proven.
# `NonNegative` does not imply `Percentage`.
reject narrowing_without_proof <<'CPP'
type NonNegative = int where (self >= 0);
type Percentage = NonNegative where (self <= 100);
verified int wrong(NonNegative n) ensures (result == n) {
    Percentage p = n;
    return p;
}
CPP

# SPEC: DECL-001, EDGECASE-066
# Two refinements of one base type erase to the same C++ signature, so two
# overloads distinguished only by them are one function. That is reported where
# the author wrote it, not discovered later in the emitted program.
reject erased_overload_collision <<'CPP'
type NonNegative = int where (self >= 0);
type Percentage = NonNegative where (self <= 100);
int f(NonNegative x) { return x; }
int f(Percentage x) { return x; }
CPP

# A refined parameter supposes its own predicate, not a stronger one.
reject stronger_than_the_parameter <<'CPP'
type NonNegative = int where (self >= 0);
verified int wrong(NonNegative n) ensures (result >= 1) {
    return n;
}
CPP

# Loop verification and callers of partial contracts use the same membership
# checks as straight-line paths, including values that are never read.
reject loop_does_not_skip_introduction <<'CPP'
type Small = unsigned where (self < 10u);
verified unsigned wrong(unsigned n) ensures (result == 0u) {
    Small bad = 20u;
    unsigned i = 0u;
    while (i < n) invariant (i <= n) { ++i; }
    return 0u;
}
CPP
reject loop_does_not_skip_update <<'CPP'
type Small = unsigned where (self < 10u);
verified unsigned wrong(unsigned n) ensures (result == 0u) {
    Small bad = 0u;
    unsigned i = 0u;
    while (i < n) invariant (i <= n) {
        bad = 20u;
        ++i;
    }
    return 0u;
}
CPP
reject partial_call_does_not_skip_introduction <<'CPP'
type Small = unsigned where (self < 10u);
verified unsigned count(unsigned n) ensures (result == n) {
    unsigned i = 0u;
    while (i < n) invariant (i <= n) { ++i; }
    return i;
}
verified unsigned wrong(unsigned n) ensures (result == n) {
    Small bad = 20u;
    return count(n);
}
CPP

# Malformed declarations, each reported as what it is.
reject no_base_type <<'CPP'
type Positive = where (self > 0);
CPP
reject no_predicate <<'CPP'
type Positive = int where ();
CPP
reject empty_index_list <<'CPP'
type Positive() = int where (self > 0);
CPP
reject unterminated_predicate <<'CPP'
type Positive = int where (self > 0;
CPP
reject missing_semicolon <<'CPP'
type Positive = int where (self > 0)
CPP

# A predicate outside the modeled fragment is refused, not approximated.
reject unmodeled_base <<'CPP'
type Odd = double where (self > 0.0);
CPP
reject effectful_predicate <<'CPP'
int counter = 0;
int bump() { return ++counter; }
type Odd = int where (self > bump());
CPP

# A refinement declared where this implementation does not recognize one.
reject inside_a_function <<'CPP'
int f() {
    type Positive = int where (self > 0);
    return 0;
}
CPP

grep -q 'not shown to satisfy refinement type' "$run/unproven_introduction.log"
grep -q 'ordinary function.*return cannot establish refinement' "$run/ordinary_refined_return.log"
grep -q 'ordinary function.*return cannot establish refinement' "$run/ordinary_refined_return_definition.log"
grep -q 'ordinary function.*return cannot establish refinement' "$run/pure_does_not_prove_refined_return.log"
grep -q 'ordinary function.*return cannot establish refinement' "$run/ordinary_refined_reference_return.log"
grep -q 'not shown to satisfy refinement type' "$run/reference_to_a_temporary_owes_its_refinement.log"
grep -q 'does not satisfy its contract' "$run/reference_to_parameter_tracks_mutation.log"
# SPEC: REFINE-063. Read back the current value after a write.
# A write through an alias is a write to the storage: the refinement is owed
# there, and no fact about an earlier version survives it.
grep -q 'not shown to satisfy refinement type' "$run/mutable_reference_cannot_bypass_membership.log"
grep -q 'not shown to satisfy refinement type' "$run/refined_reference_binding_requires_membership.log"
grep -q 'not shown to satisfy refinement type' "$run/refined_reference_write_requires_membership.log"
grep -q 'does not satisfy its contract' "$run/refined_reference_does_not_keep_a_stale_fact.log"
grep -q 'does not satisfy its contract' "$run/reference_update_observes_current_version.log"
grep -q 'not shown to satisfy refinement type' "$run/index_out_of_range.log"
grep -q 'not shown to satisfy refinement type' "$run/unproven_assignment.log"
grep -q 'not shown to satisfy refinement type' "$run/unproven_update.log"
grep -q 'not shown to satisfy refinement type' "$run/narrowing_without_proof.log"
grep -q 'not shown to satisfy refinement type' "$run/loop_does_not_skip_introduction.log"
grep -q 'not shown to satisfy refinement type' "$run/loop_does_not_skip_update.log"
grep -q 'not shown to satisfy refinement type' "$run/partial_call_does_not_skip_introduction.log"
grep -q "redefinition of 'f'" "$run/erased_overload_collision.log"
grep -q 'declares no base type' "$run/no_base_type.log"
grep -q 'states no predicate' "$run/no_predicate.log"
grep -q 'empty index list' "$run/empty_index_list.log"
grep -q "ends with ';'" "$run/missing_semicolon.log"
grep -q 'outside namespace scope' "$run/inside_a_function.log"

# `type` and `where` are contextual (SPEC.md 3): anything that is not the complete
# declaration form is ordinary C++ and keeps its own meaning.
accept type_is_a_member <<'CPP'
struct S {
    int type;
};
int main() {
    S s{0};
    return s.type;
}
CPP
accept type_is_an_alias <<'CPP'
using type = int;
int main() {
    type value = 0;
    return value;
}
CPP
accept where_is_a_function <<'CPP'
int where (int x) {
    return x;
}
int main() {
    return where (0);
}
CPP
accept type_returned_by_a_function <<'CPP'
using type = int;
type f(int x) {
    return x;
}
int main() {
    return f(0);
}
CPP
accept where_inside_a_base_type <<'CPP'
template <class T>
struct where {
    T value;
};
int main() {
    where<int> w{0};
    return w.value;
}
CPP

accept ordinary_alias_same_spelling_is_not_refined <<'CPP'
namespace first { type Positive = int where (self > 0); }
namespace second { using Positive = int; }
verified int zero() ensures (result == 0) {
    second::Positive value = 0;
    return value;
}
int main() { return zero(); }
CPP
accept indexed_alias_preserves_arguments <<'CPP'
type Index(unsigned n) = unsigned where (self < n);
using Four = Index<4>;
using Again = Four;
verified unsigned three() ensures (result == 3u) {
    Again value = 3u;
    return value;
}
int main() { return three() == 3u ? 0 : 1; }
CPP
accept nested_alias_preserves_all_predicates <<'CPP'
type Positive = int where (self > 0);
using Base = Positive;
type Bounded = Base where (self <= 100);
verified int identity(Bounded value) ensures (result > 0 && result <= 100) {
    return value;
}
int main() { return identity(1) == 1 ? 0 : 1; }
CPP
accept refined_return_is_a_postcondition <<'CPP'
type Positive = int where (self > 0);
verified Positive one() { return 1; }
verified Positive choose(bool b) {
    if (b) return 1;
    return 2;
}
verified Positive from_path(int x) expects (x > 0) { return x; }
verified int caller() ensures (result > 0) { return one(); }
int main() { return caller() == 1 && choose(false) == 2 && from_path(3) == 3 ? 0 : 1; }
CPP
accept local_reference_tracks_storage <<'CPP'
type Small = unsigned where (self < 10u);
using SmallReference = const Small&;
verified unsigned forwarding(unsigned x) ensures (result == x) {
    unsigned y = x;
    auto&& r = y;
    return r;
}
verified unsigned write_alias() ensures (result == 3u) {
    Small x = 1u;
    unsigned& r = x;
    unsigned& s = r;
    r = 2u;
    ++s;
    return x;
}
verified unsigned read_alias() ensures (result == 3u) {
    unsigned x = 1u;
    SmallReference r = x;
    x = 3u;
    return r;
}
verified unsigned invalidate_view() ensures (result == 20u) {
    unsigned x = 1u;
    const Small& r = x;
    x = 20u;
    return r;
}
verified unsigned loop_alias() ensures (result == 9u) {
    Small x = 0u;
    unsigned& r = x;
    while (r < 9u) invariant (x <= 9u) { ++r; }
    return x;
}
int main() {
    return forwarding(4u) == 4u && write_alias() == 3u && read_alias() == 3u && invalidate_view() == 20u && loop_alias() == 9u ? 0 : 1;
}
CPP

# SPEC: REFINE-025, REFINE-035, REFINE-044, REFINE-045, REFINE-047, REFINE-058
# Refined members are ordinary refined storage (SPEC.md 17.6). Construction and
# every later write cross into the member's declared type through the same
# machinery a refined local uses; a verified parameter supplies the validity of
# its refined subobjects as an entry premise, exactly as a refined parameter
# does (SPEC.md 17.2).
accept refined_members_construct_mutate_and_enter <<'CPP'
type Positive = int where (self > 0);
type Percentage = int where (self >= 0 && self <= 100);
struct S { Positive a; Percentage b; };

verified int constructed() ensures (result > 0) {
    S s{3, 50};
    return s.a;
}
verified int written() ensures (result > 0) {
    S s{1, 0};
    s.a = 9;
    return s.a;
}
// Writing one member leaves its sibling's version, and its fact, standing.
verified int sibling_survives_a_write() ensures (result > 0) {
    S s{1, 7};
    s.a = 4;
    return s.b;
}
// A refined member of a parameter is valid on entry, so the body may rely on
// it without reproving it here (SPEC.md 17.2).
verified int from_a_parameter(S s) ensures (result > 0) {
    return s.a;
}
// A reference denotes the member's own storage, so a write through it is a
// write to that place and proves the member's predicate there.
verified int written_through_a_reference() ensures (result > 0) {
    S s{1, 0};
    int& r = s.a;
    r = 8;
    return s.a;
}
// Writing a sibling through a reference reaches only that sibling.
verified int a_sibling_reference_leaves_the_member_alone() ensures (result > 0) {
    S s{4, 0};
    int& r = s.b;
    r = 11;
    return s.a;
}
int main() {
    return constructed() == 3 && written() == 9 && sibling_survives_a_write() == 7 &&
                   written_through_a_reference() == 8 && a_sibling_reference_leaves_the_member_alone() == 4
               ? 0
               : 1;
}
CPP

# A value crossing from one refinement into another owes the target's predicate
# like any other crossing. The implication is proved from the predicates, never
# assumed from the names, so a true one is admitted and a false one is refused.
# SPEC: REFINEOBL-002, REFINEOBL-004

# `self > 0` implies `self >= 0`, so this crossing is discharged.
accept a_stronger_refinement_enters_a_weaker_one <<'CPP'
type Positive = int where (self > 0);
type NonNegative = int where (self >= 0);
verified NonNegative widen(Positive p) ensures (result >= 0) {
    return p;
}
int main() { return widen(3) >= 0 ? 0 : 1; }
CPP

# The converse does not hold: zero satisfies `self >= 0` and not `self > 0`.
# Nothing about the declaration order or the names makes this admissible.
reject a_weaker_refinement_does_not_enter_a_stronger_one <<'CPP'
type Positive = int where (self > 0);
type NonNegative = int where (self >= 0);
verified Positive narrow(NonNegative n) ensures (result > 0) {
    return n;
}
CPP

# The relation is arithmetic, not lexical: nothing declares Tiny and Small to be
# related, and the kernel relates `self < 5` to `self < 10` on its own.
accept an_unrelated_pair_crosses_when_arithmetic_proves_it <<'CPP'
type Small = unsigned where (self < 10u);
type Tiny = unsigned where (self < 5u);
verified Small from_tiny(Tiny t) ensures (result < 10u) {
    return t;
}
int main() { return from_tiny(3u) < 10u ? 0 : 1; }
CPP

# Two names for one predicate. The crossing holds because the predicate is
# proved, not because the two declarations were identified with each other:
# verification identity is what a refinement means, not how it is spelled.
accept distinct_names_with_one_predicate_cross <<'CPP'
type Positive = int where (self > 0);
type Count = int where (self > 0);
verified Count relabel(Positive p) ensures (result > 0) {
    return p;
}
int main() { return relabel(2) > 0 ? 0 : 1; }
CPP

# A refinement crosses a translation unit the same way it crosses anything else:
# the predicate is proved where the value enters, never trusted because a
# declaration elsewhere named the type. A header is the realistic way an
# unverified definition in another unit would reach a caller, so the boundary is
# checked through one rather than only within a single file.
# SPEC: REFINEOBL-004
cat > "$run/supplied.hpp" <<'HPP'
#pragma once
type Positive = int where (self > 0);
Positive supplied(int x);
HPP
reject a_header_declaration_does_not_carry_evidence <<'CPP'
#include "supplied.hpp"
verified int use(int x) expects (x > 0) ensures (result > 0) {
    Positive p = supplied(x);
    return p;
}
CPP
grep -q 'ordinary function.*return cannot establish refinement' \
    "$run/a_header_declaration_does_not_carry_evidence.log"

# A record with a base subobject whose members it does not hold as its own
# (RFC 0029) -- here a base that is a base subobject of it twice -- is not
# decomposed by its own members: the base carries state no member names, so
# modelling the record as its members alone would identify values that differ
# in the part left out. The member is refused by name rather than read out of
# an incomplete decomposition.
# SPEC: REFINE-008
reject a_base_subobject_is_not_decomposed <<'CPP'
type Positive = int where (self > 0);
struct Base { Positive b; };
struct Other : Base { Positive o; };
struct Derived : Base, Other { Positive p; };
verified int read_it(Derived d) ensures (result > 0) {
    return d.p;
}
CPP
grep -q "its base subobject is not modeled: its base 'Base' is a base subobject of it more than once" \
    "$run/a_base_subobject_is_not_decomposed.log"

# Each base's members are the record's, a second base's and a virtual base's
# too (TRUST.md TCB-OBJ-013): a refined member of any base read through a
# derived object carries its refinement, and one written through it owes it.
# SPEC: REFINE-008, CLASS-015
accept refined_members_of_every_base_are_read_through_a_derived_object <<'CPP'
type Positive = int where (self > 0);
struct Base { Positive b; };
struct Other { Positive o; };
struct Derived : Base, Other { Positive p; };
struct Shared : virtual Base { Positive s; };
verified int read_other(const Derived& d) ensures (result > 0) {
    return d.o;
}
verified int read_shared(const Shared& s) ensures (result > 0) {
    return s.b;
}
verified int first() ensures (result > 0) {
    const Derived d{{1}, {2}, 3};
    return read_other(d);
}
int main() {
    return first() == 2 ? 0 : 1;
}
CPP
reject a_refined_second_base_member_written_through_a_derived_object_owes_it <<'CPP'
type Positive = int where (self > 0);
struct Base { Positive b; };
struct Other { Positive o; };
struct Derived : Base, Other { Positive p; };
verified void zero(Derived& d) ensures (true) {
    d.o = 0;
}
CPP
grep -q "6:11: error \[kernel-rejection\]: this value is not shown to satisfy refinement type 'Positive'" \
    "$run/a_refined_second_base_member_written_through_a_derived_object_owes_it.log"

# The same holds for a class template: a specialization is decomposed from the
# instantiated type, and a base there is a base here (SPEC.md 42 TEMPLATE-001).
# SPEC: REFINE-008
reject a_base_subobject_of_a_specialization_is_not_decomposed <<'CPP'
type Positive = int where (self > 0);
struct Base { Positive b; };
template <typename T> struct Derived : Base { Positive p; };
verified int read_it(Derived<int> d) ensures (result > 0) {
    return d.p;
}
CPP
grep -q 'its base subobject is not modeled: it is a template specialization' \
    "$run/a_base_subobject_of_a_specialization_is_not_decomposed.log"

# A prefix base's members are the record's first ones (RFC 0029, TRUST.md
# TCB-OBJ-013): a refined base member read through a derived object carries its
# refinement, and one written through it owes it.
# SPEC: REFINE-008, CLASS-015
accept a_refined_prefix_base_member_is_read_through_a_derived_object <<'CPP'
type Positive = int where (self > 0);
struct Base { Positive b; };
struct Derived : Base { Positive p; };
verified int read_base(const Derived& d) ensures (result > 0) {
    return d.b;
}
verified int read_value(Derived d) ensures (result > 0) {
    return d.b;
}
verified int first() ensures (result > 0) {
    Derived d{{1}, 2};
    return read_base(d);
}
verified int second() ensures (result > 0) {
    Derived d{{3}, 2};
    return read_value(d);
}
int main() {
    return first() == 1 && second() == 3 ? 0 : 1;
}
CPP
reject a_refined_prefix_base_member_written_through_a_derived_object_owes_it <<'CPP'
type Positive = int where (self > 0);
struct Base { Positive b; };
struct Derived : Base { Positive p; };
verified void zero(Derived& d) ensures (true) {
    d.b = 0;
}
CPP
grep -q "5:11: error \[kernel-rejection\]: this value is not shown to satisfy refinement type 'Positive'" \
    "$run/a_refined_prefix_base_member_written_through_a_derived_object_owes_it.log"

# SPEC: REFINE-033, EDGECASE-068
# A union needs an active-member model before any member of it can be read, in a
# specialization exactly as in an ordinary union.
reject a_union_specialization_has_no_active_member_model <<'CPP'
type Positive = int where (self > 0);
template <typename T> union U { Positive p; int q; };
verified int read_it(U<int> u) ensures (result > 0) {
    return u.p;
}
CPP

# Access control is C++'s, and it applies to a specialization's members too. A
# private member is not readable, so no predicate of it is available either.
reject a_private_member_of_a_specialization_is_not_readable <<'CPP'
type Positive = int where (self > 0);
template <typename T> class Box {
    Positive hidden;
public:
    Positive open;
};
verified int read_it(Box<int> b) ensures (result > 0) {
    return b.hidden;
}
CPP

# A refinement erases to its base type, so it is that type as a template
# argument: `Box<Positive>` and `Box<int>` are one specialization with one
# member type, and no predicate travels with the argument. Formal identity is
# semantic rather than spelling-only (SPEC.md 43), so this must fail to prove
# rather than quietly read a predicate that is not there.
reject a_refinement_as_a_template_argument_carries_no_predicate <<'CPP'
type Positive = int where (self > 0);
template <typename T> struct Box { T p; };
verified int read_it(Box<Positive> b) ensures (result > 0) {
    return b.p;
}
CPP

# SPEC: STDMODEL-020
# Nor may a refinement be written where it would be read as its base type while
# it is still written: a verified function template's explicit argument, even
# from an unverified caller, whose instantiation would hold -5 in a `Positive`
# local, and a user class template's argument in a verified body, directly or
# through an alias. Each is refused, naming the refinement and the template.
refined_argument() {
    reject "$1"
    grep -qF "refinement 'Positive' is written as a template argument of '$2'" "$run/$1.log" ||
        { cat "$run/$1.log" >&2; echo "$1 was not refused for its refined template argument" >&2; exit 1; }
}
refined_argument a_function_template_at_a_refinement hold <<'CPP'
type Positive = int where (self > 0);
template <class R>
verified int hold(int raw) ensures (result == raw) {
    R p = raw;
    return p;
}
int caller() { return hold<Positive>(-5); }
CPP

refined_argument a_class_template_local_at_a_refinement Box <<'CPP'
type Positive = int where (self > 0);
template <class T> struct Box { T value; };
verified int boxed(int raw) ensures (result == raw) {
    Box<Positive> box{raw};
    return box.value;
}
CPP

refined_argument a_class_template_alias_at_a_refinement Box <<'CPP'
type Positive = int where (self > 0);
template <class T> struct Box { T value; };
using PositiveBox = Box<Positive>;
verified int boxed(int raw) ensures (result == raw) {
    PositiveBox box{raw};
    return box.value;
}
CPP

# Nor by a default template argument, or through `decltype` of a refined name.
refined_argument a_class_template_defaulting_to_a_refinement Dflt <<'CPP'
type Positive = int where (self > 0);
template <class T = Positive> struct Dflt { T value; };
verified int boxed(int raw) ensures (result == raw) {
    Dflt<> box{raw};
    return box.value;
}
CPP

refined_argument a_class_template_at_decltype_of_a_refined_name Box <<'CPP'
type Positive = int where (self > 0);
template <class T> struct Box { T value; };
verified int boxed(Positive p, int raw) ensures (result == raw) {
    Box<decltype(p)> box{raw};
    return box.value;
}
CPP

# SPEC: FORALL-001, STDMODEL-020
# A type spelled so that its refinement cannot be followed -- through
# `decltype`, or an alias template such as `std::type_identity_t` or
# `std::remove_cv_t` -- is refused wherever it is read, rather than read as its
# base type: as a quantifier's binder, a law's or trusted law's parameter, the
# type of a formal equality, or a local.
hidden_refinement() {
    reject "$1"
    grep -qF "which may name a refinement through a spelling this implementation does not follow" "$run/$1.log" ||
        { cat "$run/$1.log" >&2; echo "$1 was not refused for its hidden refinement" >&2; exit 1; }
}
hidden_refinement a_binder_through_an_alias_template <<'CPP'
#include <type_traits>
type Small = unsigned where (self < 10u);
law small_premise(unsigned n)
    expects (forall (std::remove_cv_t<Small> s) { s < 10u })
    proves (n == n);
CPP

hidden_refinement a_binder_through_decltype <<'CPP'
type Small = unsigned where (self < 10u);
verified Small make_small() ensures (result == 3u) { return 3u; }
law small_premise(unsigned n)
    expects (forall (decltype(make_small()) s) { s < 10u })
    proves (n == n);
CPP

hidden_refinement a_trusted_parameter_through_remove_cv <<'CPP'
#include <type_traits>
type Small = unsigned where (self < 10u);
trusted law small_below(std::remove_cv_t<Small> s) proves (s < 10u);
CPP

hidden_refinement a_local_through_an_alias_template <<'CPP'
#include <type_traits>
type Positive = int where (self > 0);
verified int hold(int raw) ensures (result == raw) {
    std::remove_cv_t<Positive> p = raw;
    return p;
}
CPP

# SPEC: 17.6, REFINE-061
# A write that may alias a refined member reached through a reference owes the
# member's predicate: the obligation is named after the member's refinement, and
# the verifier neither aborts on it nor drops it.
accept a_write_that_may_alias_a_refined_member <<'CPP'
type Cap = unsigned where (self <= 100u);
struct Account { Cap balance; };
verified unsigned touch(const Account& other, unsigned& r) ensures (result == 0u) {
    r = 50u;
    return 0u;
}
int main() { return 0; }
CPP

# A callee writing through a plain reference owes nothing itself; a caller that
# hands it refined storage owes the predicate of what the callee may leave there.
reject a_refined_member_handed_to_a_plain_writing_call <<'CPP'
type Cap = unsigned where (self <= 100u);
struct Account { Cap balance; };
verified void put(unsigned& r) ensures (r == 150u) { r = 150u; }
verified unsigned hand(const Account& other) ensures (result == 0u) {
    Account a{7u};
    put(a.balance);
    return 0u;
}
CPP
grep -qF "this value is not shown to satisfy refinement type 'Cap'" \
    "$run/a_refined_member_handed_to_a_plain_writing_call.log" ||
    { cat "$run/a_refined_member_handed_to_a_plain_writing_call.log" >&2; echo "the member's predicate was not owed at the call" >&2; exit 1; }

# A refined member's default initializer is not one of its index arguments.
accept a_refined_member_with_a_default_initializer <<'CPP'
type Pct = int where (self >= 0 && self <= 100);
struct Gauge { Pct level = 10; };
verified int read_level() ensures (result >= 0 && result <= 100) {
    Gauge g{20};
    return g.level;
}
int main() { return read_level() == 20 ? 0 : 1; }
CPP

accept an_indexed_refined_member_with_a_default_initializer <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
struct Slot { Below<4> index = 2u; };
verified unsigned read_index() ensures (result < 4u) {
    Slot s{3u};
    return s.index;
}
int main() { return read_index() == 3u ? 0 : 1; }
CPP

# SPEC: CONTRACTCOMP-002, EDGECASE-038, REFINEOBL-002
# A refined parameter's default enters the type where a verified call relies on
# it, and owes the predicate there exactly as the value written out would
# (SPEC.md R.16). The declaration alone evaluates nothing and owes nothing.
accept a_refined_parameter_default_inside_its_refinement <<'CPP'
type Small = int where (self >= 0 && self < 100);
verified int narrow(Small s = 7) ensures (result == s) { return s; }
verified int relies() ensures (result == 7) { return narrow(); }
int main() { return relies() == 7 ? 0 : 1; }
CPP
reject a_refined_parameter_default_outside_its_refinement <<'CPP'
type Small = int where (self >= 0 && self < 100);
verified int narrow(Small s = 700) ensures (result == s) { return s; }
verified int relies() ensures (result == 700) { return narrow(); }
CPP
grep -qF "call-site precondition for 'relies -> narrow' is not proven" \
    "$run/a_refined_parameter_default_outside_its_refinement.log" ||
    { cat "$run/a_refined_parameter_default_outside_its_refinement.log" >&2; echo "the default's membership was not owed at the call" >&2; exit 1; }
accept a_refined_parameter_default_no_verified_call_relies_on <<'CPP'
type Small = int where (self >= 0 && self < 100);
verified int narrow(Small s = 700) ensures (result == s) { return s; }
verified int writes_it_out() ensures (result == 5) { return narrow(5); }
int main() { return writes_it_out() == 5 ? 0 : 1; }
CPP

# SPEC: REFINE-029
# The twin at the base type states nothing to charge, and is proven.
accept a_class_template_local_at_the_base_type <<'CPP'
template <class T> struct Box { T value; };
verified int boxed(int raw) ensures (result == raw) {
    Box<int> box{raw};
    return box.value;
}
int main() { return boxed(0); }
CPP

echo "refinement membership is proven or refused; contextual words keep their C++ meaning"
