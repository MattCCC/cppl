#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/quantified-propositions-negative.XXXXXX")
reject() {
    local name="$1"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++17 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "invalid quantified proposition accepted: $name" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    if grep -q 'PROVEN' "$run/$name.log"; then
        echo "invalid quantified proposition described as proven: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    grep -q 'error' "$run/$name.log"
}

# SPEC: FORALL-001
# The excluded endpoint is unavailable. An empty machine range has no
# last or first element to use at the opposite end of the type.
reject endpoint <<'CPP'
law outside(unsigned n)
    expects (forall (unsigned x) { x < 10u ==> x < n })
    proves (n >= 11u);
CPP
reject no_predecessor <<'CPP'
law below_zero(unsigned n)
    expects (forall (unsigned x) { x < 0u ==> x < n })
    proves (n > 0u);
CPP
reject no_successor <<'CPP'
law above_max(unsigned long long n)
    expects (forall (unsigned long long x) { x > 18446744073709551615ull ==> n < x })
    proves (n == 0ull);
CPP

# Inspecting just the first field still requires a model for the entire domain.
reject incomplete_record <<'CPP'
struct Outer {
    unsigned known;
    unsigned* address;
};
law incomplete() proves (forall (Outer r) { Eq<unsigned>(r.known, r.known) });
CPP
grep -Fq "quantifier binder type 'Outer' is not modeled" "$run/incomplete_record.log"

reject nested_record_false <<'CPP'
struct Inner { bool ready; unsigned count; };
struct Outer { unsigned expected; Inner value; };
law different() proves (forall (Outer r) { Eq<unsigned>(r.value.count, r.expected) });
CPP
grep -Fq "law 'different' is not proven" "$run/nested_record_false.log"

# SPEC: FORALL-001, EXISTS-001, SPECEXPR-002
reject zero_member <<'CPP'
type Small = unsigned where (self < 10u);
struct Inner { Small value; };
struct Outer { Inner inner; };
law divide() proves (forall (Outer r) { r.inner.value / r.inner.value == 1u });
CPP
grep -Fq "law 'divide' is not proven" "$run/zero_member.log"

reject wrong_projection <<'CPP'
type Small = unsigned where (self < 10u);
struct Inner { Small value; };
struct Pair { Inner x; Inner y; };
law same() proves (forall (Pair p) { exists (Inner i) { i.value == p.x.value && i.value == p.y.value } });
CPP
grep -Fq "law 'same' is not proven" "$run/wrong_projection.log"

reject incomplete_existential <<'CPP'
struct Outer { unsigned known; unsigned* address; };
law incomplete() proves (exists (Outer r) { Eq<unsigned>(r.known, r.known) });
CPP
grep -Fq "quantifier binder type 'Outer' is not modeled" "$run/incomplete_existential.log"

# False propositions, stated with a quantifier or an implication.
reject false_universal <<'CPP'
proof wrong(unsigned x) proves (forall (unsigned y) { Eq<unsigned>(y, x) }) { refl; }
CPP
reject false_implication <<'CPP'
law wrong(unsigned x) proves (Eq<unsigned>(x, 0u) ==> Eq<unsigned>(x, 1u));
CPP
reject false_under_a_binder <<'CPP'
law wrong(unsigned x) proves (forall (unsigned y) { Eq<unsigned>(y, 0u) ==> Eq<unsigned>(y, 1u) });
CPP

# SPEC: SCOPE-001
# A binder shadows the parameter, so a premise about the parameter says nothing
# about the variable the goal quantifies over.
reject shadowed_premise <<'CPP'
law wrong(unsigned x)
    expects (Eq<unsigned>(x, 0u))
    proves (forall (unsigned x) { Eq<unsigned>(x, 0u) });
proof wrong_holds(unsigned x) proves (wrong(x)) {
    assume h : Eq<unsigned>(x, 0u);
    rewrite h;
    refl;
}
CPP

# A binder a proposition writes for itself has no name a statement can use.
reject binder_named_in_a_statement <<'CPP'
law l(unsigned x) proves (forall (unsigned y) { Eq<unsigned>(y, y) });
proof l_holds(unsigned x) proves (l(x)) {
    assume h : Eq<unsigned>(y, y);
    exact h;
}
CPP

# Evidence that stays quantified cannot be instantiated at the goal's binder.
reject quantified_evidence <<'CPP'
pure unsigned identity(unsigned x) { return x; }
proof everywhere (unsigned x) proves (forall (unsigned y) { Eq<unsigned>(identity(y), y) }) { refl; }
proof wrong(unsigned x) proves (Eq<unsigned>(identity(x), x)) { exact everywhere (x); }
CPP

# Wrong evidence, and evidence at the wrong quantifier prefix.
reject wrong_evidence <<'CPP'
proof first(unsigned x) proves (Eq<unsigned>(x, x)) { refl; }
proof wrong(unsigned x) proves (forall (unsigned y) { Eq<unsigned>(y, y) }) { exact first(x); }
CPP

# Binder types the formal core does not model.
reject unmodeled_binder <<'CPP'
law wrong(unsigned x) proves (forall (double y) { Eq<unsigned>(x, x) });
CPP
reject unmodeled_binder_class <<'CPP'
struct S {};
law wrong(unsigned x) proves (forall (S y) { Eq<unsigned>(x, x) });
CPP
reject reference_binder <<'CPP'
law wrong(unsigned x) proves (forall (unsigned& y) { Eq<unsigned>(y, y) });
CPP

# Malformed quantifier and implication syntax. None of it is guessed at.
reject no_binders <<'CPP'
law wrong(unsigned x) proves (forall () { Eq<unsigned>(x, x) });
CPP
reject no_block <<'CPP'
law wrong(unsigned x) proves (forall (unsigned y) Eq<unsigned>(y, y));
CPP
reject empty_block <<'CPP'
law wrong(unsigned x) proves (forall (unsigned y) { });
CPP
reject missing_conclusion <<'CPP'
law wrong(unsigned x) proves (Eq<unsigned>(x, 0u) ==>);
CPP
reject missing_premise <<'CPP'
law wrong(unsigned x) proves (==> Eq<unsigned>(x, 0u));
CPP
reject nested_in_an_argument <<'CPP'
pure unsigned g(unsigned x) { return x; }
law wrong(unsigned x) proves (g(forall (unsigned y) { Eq<unsigned>(y, y) }) == x);
CPP

# An existential with no witness (negative/existential.sh has the rest).
reject existential <<'CPP'
law wrong(unsigned x) proves (exists (unsigned y) { Eq<unsigned>(y + 1u, y) });
CPP

# A false quantified invariant is an entry obligation, not a syntax refusal.
reject invariant <<'CPP'
verified unsigned wrong(unsigned x) ensures (result == x) {
    while (x == 1u) invariant (forall (unsigned y) { Eq<unsigned>(y, x) }) { }
    return x;
}
CPP

# Nesting beyond what the projection carries is refused, not truncated.
{
    printf 'law wrong(unsigned x) proves ('
    for _ in $(seq 1 200); do printf 'Eq<unsigned>(x, x) ==> '; done
    printf 'Eq<unsigned>(x, x));\n'
} > "$run/deep.in"
reject deep_nesting < "$run/deep.in"

# So is a parenthesized proposition nested past that depth beside `&&`: reading
# whether each operand states formal syntax is bounded as the reading is.
{
    printf 'verified unsigned wrong(unsigned x) ensures ('
    for _ in $(seq 1 300); do printf '(x == 0u ==> result == 0u) && ('; done
    printf 'x == 0u ==> result == 0u'
    for _ in $(seq 1 300); do printf ')'; done
    printf ') { return x; }\n'
} > "$run/deep_operands.in"
reject deep_operands < "$run/deep_operands.in"

grep -q "law 'wrong' is not proven" "$run/existential.log"
grep -q 'does not hold on entry' "$run/invariant.log"
grep -q 'unsupported-semantics' "$run/no_block.log"
grep -q 'forall requires at least one binder' "$run/no_binders.log"
grep -q 'nested or malformed formal syntax' "$run/nested_in_an_argument.log"
grep -q 'binder type' "$run/unmodeled_binder.log"
grep -q 'no statement here can name' "$run/quantified_evidence.log"
grep -qE 'nesting|deeply' "$run/deep_nesting.log"
grep -qE 'nesting|deeply' "$run/deep_operands.log"
grep -q 'kernel-rejection' "$run/false_universal.log"
grep -q 'undeclared identifier' "$run/binder_named_in_a_statement.log"

# Both conjuncts require evidence. A true side cannot hide a false one.
reject false_left_conjunct <<'CPP'
law wrong(unsigned x) proves (x != x && x == x);
CPP
reject false_right_conjunct <<'CPP'
law wrong(unsigned x) proves (x == x && x != x);
CPP
reject false_nested_conjunct <<'CPP'
law wrong(unsigned x) proves (x == x && (x == x && x != x));
CPP
reject unrelated_conjunct <<'CPP'
law wrong(unsigned x, unsigned y) expects (x == 0u && y == 1u) proves (x == 1u);
CPP
reject conjunction_capture <<'CPP'
law wrong(unsigned x) expects (x == 0u && x != 1u)
    proves (forall (unsigned x) { x == 0u && x != 1u });
CPP
reject wrong_conjunction_evidence <<'CPP'
proof pair(unsigned x) proves (x == x && x + 1u == x + 1u) { refl; }
proof wrong(unsigned x) proves (x == x && x != x) { exact pair(x); }
CPP
reject equality_for_conjunction <<'CPP'
proof single(unsigned x) proves (x == x) { refl; }
proof wrong(unsigned x) proves (x == x && x == x) { exact single(x); }
CPP
reject wrong_written_conjunction <<'CPP'
law valid(unsigned x) proves (x == x && x == x);
proof wrong(unsigned x) proves (valid(x)) { exact missing; }
CPP
reject conjunction_cycle <<'CPP'
proof wrong(unsigned x) proves (x != x && x != x) { exact wrong(x); }
CPP
reject conjunction_wrong_type <<'CPP'
struct S {};
law wrong(S x) proves (x && x);
CPP
reject malformed_conjunction <<'CPP'
law wrong(unsigned x) proves (x == x &&);
CPP
reject false_conjunctive_contract <<'CPP'
verified unsigned wrong(unsigned x) ensures (result == x && result != x) { return x; }
CPP
reject unproved_conjunctive_precondition <<'CPP'
verified unsigned f(unsigned x) expects (x == 0u && x == 1u) ensures (result == x) { return x; }
verified unsigned wrong(unsigned x) ensures (result == x) { return f(x); }
CPP

# As a value, a connective is what C++ evaluates: `x && y` is false where
# either operand is, so the law does not hold.
reject conjunction_as_value <<'CPP'
pure bool wrong(bool x, bool y) { return x && y; }
law use(bool x, bool y) proves (wrong(x, y));
CPP
# A condition is not a value position: `&&` there is elaborated into the routes
# it selects between, so a conjunction is refused as a value and modeled as a
# condition. What it must not do is prove more than the routes state.
reject conjunction_as_condition_proves_no_more <<'CPP'
verified unsigned wrong(unsigned x) ensures (result == 0u) {
    if (x == 0u && x != 1u) return x;
    return x;
}
CPP
# A conjunctive invariant is each conjunct's own entry and preservation
# obligation, so every conjunct must hold. Here the second does not on entry.
reject false_conjunct_in_invariant <<'CPP'
verified unsigned wrong(unsigned n) ensures (result == n) {
    unsigned i = 0u;
    while (i < n) invariant (i <= n && i == 1u) { ++i; }
    return i;
}
CPP

grep -q 'kernel-rejection' "$run/false_right_conjunct.log"
grep -q 'kernel-rejection' "$run/conjunction_capture.log"
grep -q "kernel-rejection.*law 'use' is not proven" "$run/conjunction_as_value.log"

# SPEC: FORALL-001, REFINE-003
# A binder of a refinement type ranges over the refinement's values, never over
# its whole base type, and instantiating it at a term owes that the term is one
# of them. Each premise below is true and each conclusion false at 10u, so each
# was a false PROVEN while the binder ranged over every unsigned.
reject refined_binder_instantiated_outside <<'CPP'
type Small = unsigned where (self < 10u);
pure unsigned twice(unsigned x) { return x + x; }
law twice_bounded_everywhere(unsigned n)
    expects (forall (Small s) { twice(s) < 20u })
    proves (twice(n) < 20u)
{
    assume bounded : forall (Small s) { twice(s) < 20u };
    exact bounded(n);
}
CPP
reject refined_binder_every_unsigned <<'CPP'
type Small = unsigned where (self < 10u);
law every_unsigned_is_small(unsigned n)
    expects (forall (Small s) { s < 10u })
    proves (n < 10u)
{
    assume all_small : forall (Small s) { s < 10u };
    exact all_small(n);
}
CPP
reject refined_binder_contradiction <<'CPP'
type Small = unsigned where (self < 10u);
law small_premise()
    expects (forall (Small s) { s < 10u })
    proves (1u == 2u)
{
    assume h : forall (Small s) { s < 10u };
    contradiction h(10u);
}
CPP
reject refined_binder_contradiction_in_implication <<'CPP'
type Small = unsigned where (self < 10u);
proof small_implication()
    proves ((forall (Small s) { s < 10u }) ==> 1u == 2u)
{
    assume h : forall (Small s) { s < 10u };
    contradiction h(10u);
}
CPP
# The membership an application owes is a goal like any other: left open, or
# closed by a premise that does not establish it, the proof is refused.
reject refined_binder_membership_left_open <<'CPP'
type Small = unsigned where (self < 10u);
pure unsigned twice(unsigned x) { return x + x; }
law left_open(unsigned n)
    proves ((forall (Small s) { twice(s) < 20u }) ==> twice(n) < 20u)
{
    assume bounded : forall (Small s) { twice(s) < 20u };
    apply bounded(n);
}
CPP
reject refined_binder_membership_not_established <<'CPP'
type Small = unsigned where (self < 10u);
pure unsigned twice(unsigned x) { return x + x; }
law near(unsigned n)
    expects (n < 11u)
    proves ((forall (Small s) { twice(s) < 20u }) ==> twice(n) < 20u)
{
    assume near : n < 11u;
    assume bounded : forall (Small s) { twice(s) < 20u };
    apply bounded(n);
    exact near;
}
CPP
reject refined_binder_membership_false_literal <<'CPP'
type Small = unsigned where (self < 10u);
pure unsigned twice(unsigned x) { return x + x; }
proof at_ten()
    proves ((forall (Small s) { twice(s) < 20u }) ==> twice(10u) < 20u)
{
    assume bounded : forall (Small s) { twice(s) < 20u };
    apply bounded(10u);
    refl;
}
CPP
# Every predicate of a refinement of a refinement, and an index's value, is part
# of the range.
reject refined_binder_nested_refinement <<'CPP'
type Small = unsigned where (self < 10u);
type Tiny = Small where (self < 4u);
law tiny_outside(unsigned n)
    expects (forall (Tiny t) { t < 4u })
    proves (n < 10u ==> n < 4u)
{
    assume all_tiny : forall (Tiny t) { t < 4u };
    assume small : n < 10u;
    apply all_tiny(n);
    exact small;
}
CPP
reject refined_binder_indexed <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
law below_outside(unsigned n)
    expects (forall (Below<4> b) { b < 4u })
    proves (n < 4u)
{
    assume all_below : forall (Below<4> b) { b < 4u };
    exact all_below(n);
}
CPP
# A law's own refined parameter ranges over the refinement too: proven or
# trusted, the law is used at a term only once the term's membership is shown.
reject refined_parameter_proven_law_outside <<'CPP'
type Small = unsigned where (self < 10u);
proof small_below(Small s) proves (s < 10u) {
    assume small : s < 10u;
    exact small;
}
proof every_unsigned(unsigned n) proves (n < 10u) {
    exact small_below(n);
}
CPP
reject refined_parameter_trusted_law_outside <<'CPP'
type Small = unsigned where (self < 10u);
trusted law small_below(Small s) proves (s < 10u);
proof every_unsigned(unsigned n) proves (n < 10u) {
    exact small_below(n);
}
CPP
reject refined_parameter_trusted_law_contradiction <<'CPP'
type Small = unsigned where (self < 10u);
trusted law small_below(Small s) proves (s < 10u);
proof one_is_two() proves (1u == 2u) {
    contradiction small_below(10u);
}
CPP
# A path a verified body claims cannot occur, by a proof over a refined
# parameter instantiated at a value the path does not show to be a member: the
# path `x >= 10u` occurs, so the contract below is false.
reject refined_parameter_path_claim <<'CPP'
type Small = unsigned where (self < 10u);
trusted law small_below(Small s) proves (s < 10u);
proof below(Small s) proves (s < 10u) {
    exact small_below(s);
}
verified unsigned below_ten(unsigned x)
    ensures (result < 10u)
{
    if (x >= 10u) {
        contradiction below(x);
    }
    return x;
}
CPP
# `Eq<R>` equates two values of `R`. Its operands are not shown to be values of
# it, so it is refused rather than stated of values outside the type.
reject refined_formal_equality <<'CPP'
type Small = unsigned where (self < 10u);
proof eq_small() proves (Eq<Small>(20u, 20u)) { refl; }
CPP
reject refined_formal_equality_of_an_unrestricted_parameter <<'CPP'
type Small = unsigned where (self < 10u);
law eq_self(unsigned s) proves (Eq<Small>(s, s));
CPP
reject refined_equality_in_false_disjunct <<'CPP'
type Small = unsigned where (self < 10u);
law wrong() proves (Eq<Small>(20u, 20u) || true);
CPP

# SPEC: DEP-007, DEP-009, CONTRACT-009, VERIFIED-010. In each claim
# the second binder supplies the bound. The first can be zero while
# the second is one and the sequence contains zero.
reject void_collection_position <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
verified void separate()
    ensures (forall (unsigned n, unsigned k, @Seq<Below<k>> s) { size(s) > 0 ==> at(s, 0) < n })
{}
CPP
reject snapshot_collection_position <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
verified unsigned preserve(unsigned& x)
    ensures (result == old(x) && (forall (unsigned n, unsigned k, @Seq<Below<k>> s) {
        size(s) > 0 ==> at(s, 0) < n
    }))
{
    return x;
}
CPP
reject nested_collection_position <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
verified void nested()
    ensures (forall (unsigned n, unsigned k, @Map<unsigned, @Seq<Below<k + 1u>>> m) {
        contains(m, 0u) && size(at(m, 0u)) > 0 ==> at(at(m, 0u), 0) < n + 1u
    })
{}
CPP
reject equality_collection_position <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
verified void eq_bound()
    ensures (forall (unsigned n, unsigned k, @Seq<Below<n>> s) { Eq<@Seq<Below<k>>>(s, s) })
{}
CPP
for name in void_collection_position snapshot_collection_position nested_collection_position equality_collection_position; do
    grep -Fq 'does not satisfy its contract' "$run/$name.log"
done

# SPEC: INDUCT-005, DEP-009. The index is the only use of the hidden
# subject. An ordinary value reference would already be rejected.
reject hidden_induction_index <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
law indexed_fact(unsigned n) proves (forall (@Seq<Below<n>> s) { size(s) > 0 ==> at(s, 0) < n });
proof hidden(unsigned n) proves (Eq<unsigned>(n, n)) {
    induction n {
        zero => { refl; }
        successor(pred) => {
            let h : forall (@Seq<Below<n>> s) { size(s) > 0 ==> at(s, 0) < pred } = indexed_fact(pred);
            refl;
        }
    }
}
CPP
grep -Fq "'n' is not in scope inside the arms of its own induction" "$run/hidden_induction_index.log"

# A void function's postcondition names no `result`, so a quantifier's binder
# in it ranges over its type, never only over the one value a void result has.
reject void_result_binder <<'CPP'
verified void ignore(int x)
    ensures (forall (bool k) { k == false })
{
}
CPP
reject void_result_binder_through_reference <<'CPP'
verified void bump(int& x)
    expects (x >= 0 && x < 1000)
    ensures (forall (bool k) { k == false })
{
    x = x + 1;
}
CPP

for name in refined_binder_instantiated_outside refined_binder_every_unsigned refined_parameter_proven_law_outside \
    refined_parameter_trusted_law_outside refined_binder_indexed; do
    # The membership premise of the evidence is not proven where 'exact' stands.
    grep -q 'establishes the goal only under premises not proven here' "$run/$name.log"
done
for name in refined_binder_contradiction refined_binder_contradiction_in_implication \
    refined_parameter_trusted_law_contradiction refined_parameter_path_claim; do
    grep -q 'does not establish an equality, so it cannot state a contradiction' "$run/$name.log"
done
grep -q "leaves a goal open" "$run/refined_binder_membership_left_open.log"
grep -q "'near' does not prove what law 'near' claims" "$run/refined_binder_membership_not_established.log"
grep -q "kernel-rejection" "$run/refined_binder_membership_false_literal.log"
grep -q "'small' does not prove what law 'tiny_outside' claims" "$run/refined_binder_nested_refinement.log"
for name in refined_formal_equality refined_formal_equality_of_an_unrestricted_parameter refined_equality_in_false_disjunct; do
    grep -qE 'kernel-rejection|proof-failure' "$run/$name.log"
done
grep -q "return path 'ignore path 1' does not satisfy its contract" "$run/void_result_binder.log"
grep -q "return path 'bump path 1' does not satisfy its contract" "$run/void_result_binder_through_reference.log"

reject rewrite_outside_refinement <<'CPP'
type SmallEvidence = unsigned where (self < 10u);
pure unsigned identity(unsigned x) { return x; }
proof member_identity(SmallEvidence x) proves (Eq<unsigned>(identity(x), x)) {
    assume member : x < 10u;
    refl;
}
proof invalid_application() proves (Eq<unsigned>(identity(10u), 10u)) {
    rewrite member_identity(10u);
    refl;
}
CPP
grep -q 'every application premise must be proven here' "$run/rewrite_outside_refinement.log"

reject undefined_proof_argument <<'CPP'
proof constant_claim(unsigned x) proves (1u == 1u) { refl; }
proof invalid_application(unsigned d) proves (1u == 1u) {
    exact constant_claim(1u / d);
}
CPP
grep -q "arguments of 'constant_claim' are not shown to be defined" "$run/undefined_proof_argument.log"

reject unproved_let_membership <<'CPP'
type SmallEvidence = unsigned where (self < 10u);
pure unsigned identity(unsigned x) { return x; }
proof member_identity(SmallEvidence x) proves (Eq<unsigned>(identity(x), x)) {
    assume member : x < 10u;
    refl;
}
proof invalid_let() proves (Eq<unsigned>(identity(10u), 10u)) {
    let h : Eq<unsigned>(identity(10u), 10u) = member_identity(10u);
    exact h;
}
CPP
grep -q 'every application premise must be proven here' "$run/unproved_let_membership.log"
