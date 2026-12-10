// Existential quantification, the kernel's sixteenth and seventeenth rules
// (SPEC.md 9, EXISTS-001, EXISTS-003; RFC 0023).
//
//     t : T      e : P[t]                e1 : exists x : T. P(x)
//     -------------------                e2 : forall x : T. P(x) -> Q
//     exists x : T. P(x)                 -----------------------------
//                                                     Q
//
// Every test calls the real kernel API and builds its evidence by hand. The
// rules are exercised with valid evidence that must be accepted, evidence that
// must be refused, among it a false witness and a witness escaping its scope,
// and malformed evidence; a property test sets every witness of a small type
// against a brute force evaluation of the instance.

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>

namespace {

namespace k = cppl::kernel;

const k::IntType kU4{4, k::Signedness::Unsigned};
const k::IntType kU8{8, k::Signedness::Unsigned};
const k::IntType kI8{8, k::Signedness::Signed};

k::Type u8() {
    return k::Type{kU8};
}

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term lit(const k::IntType& type, k::Wide value) {
    return k::Term::literal(type, value);
}

k::Term add(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Term::primitive(k::PrimOp::AddWrap, type, {std::move(lhs), std::move(rhs)});
}

k::Term mul(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Term::primitive(k::PrimOp::MulWrap, type, {std::move(lhs), std::move(rhs)});
}

k::Proposition eq(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Proposition::equality(k::Type{type}, std::move(lhs), std::move(rhs));
}

k::ProofTerm hyp(std::uint32_t index) {
    return k::ProofTerm::hypothesis(k::HypothesisIndex{index});
}

k::ProofTerm refl() {
    return k::ProofTerm::reflexivity();
}

bool accepted(const k::Proposition& goal, const k::ProofTerm& proof) {
    return k::check({}, goal, proof, k::CoreLimits{}).has_value();
}

std::optional<k::RejectionKind> rejection(const k::Proposition& goal, const k::ProofTerm& proof) {
    const auto result = k::check({}, goal, proof, k::CoreLimits{});
    if (result.has_value())
        return std::nullopt;
    return result.error().kind;
}

// exists x : u8. x == 3, its body stated under the binder.
k::Proposition is_three() {
    return eq(kU8, var(0), lit(kU8, 3));
}

k::Proposition some_three() {
    return k::Proposition::exists(u8(), is_three());
}

} // namespace

CPPL_TEST(a_witness_whose_instance_holds_establishes_the_existential) {
    CPPL_CHECK(accepted(some_three(), k::ProofTerm::existential_introduction(u8(), lit(kU8, 3), is_three(), refl())));
}

CPPL_TEST(a_witness_may_be_any_term_in_scope) {
    // forall a : u8. exists x : u8. x == a + 1, witnessed by a + 1.
    const k::Proposition body = eq(kU8, var(0), add(kU8, var(1), lit(kU8, 1)));
    const k::Proposition goal = k::Proposition::for_all(u8(), k::Proposition::exists(u8(), body));
    const k::ProofTerm proof = k::ProofTerm::forall_introduction(
        u8(), k::ProofTerm::existential_introduction(u8(), add(kU8, var(0), lit(kU8, 1)), body, refl()));
    CPPL_CHECK(accepted(goal, proof));
}

CPPL_TEST(a_false_witness_is_refused) {
    const auto refused =
        rejection(some_three(), k::ProofTerm::existential_introduction(u8(), lit(kU8, 4), is_three(), refl()));
    CPPL_CHECK(refused.has_value());
    CPPL_CHECK(*refused == k::RejectionKind::NotDefinitionallyEqual);
}

CPPL_TEST(a_witness_of_another_type_is_refused) {
    const auto refused =
        rejection(some_three(), k::ProofTerm::existential_introduction(u8(), lit(kI8, 3), is_three(), refl()));
    CPPL_CHECK(refused.has_value());
    CPPL_CHECK(*refused == k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(an_introduction_restating_another_existential_is_refused) {
    // The binder restated as another type.
    const auto other_binder =
        rejection(some_three(), k::ProofTerm::existential_introduction(k::Type{kI8}, lit(kI8, 3),
                                                                       eq(kI8, var(0), lit(kI8, 3)), refl()));
    CPPL_CHECK(other_binder == k::RejectionKind::ProofShapeMismatch);
    // The body restated as one the witness does satisfy, which is not the
    // goal's: the witness 4 for `x == 4` does not establish `x == 3`.
    const auto other_body = rejection(
        some_three(), k::ProofTerm::existential_introduction(u8(), lit(kU8, 4), eq(kU8, var(0), lit(kU8, 4)), refl()));
    CPPL_CHECK(other_body == k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(an_existential_goal_has_no_other_introduction) {
    CPPL_CHECK(rejection(some_three(), refl()) == k::RejectionKind::ProofShapeMismatch);
    CPPL_CHECK(rejection(some_three(), k::ProofTerm::forall_introduction(u8(), refl())) ==
               k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(an_existential_premise_is_used_by_opening_it) {
    // (exists x : u8. x == 3) -> exists y : u8. y == 3: the witness is opened
    // and introduced again inside the scope that names it.
    const k::Proposition goal = k::Proposition::implication(some_three(), some_three());
    const k::ProofTerm reintroduced = k::ProofTerm::existential_introduction(u8(), var(0), is_three(), hyp(0));
    const k::ProofTerm proof = k::ProofTerm::implication_introduction(
        some_three(),
        k::ProofTerm::existential_elimination(
            some_three(), hyp(0),
            k::ProofTerm::forall_introduction(u8(), k::ProofTerm::implication_introduction(is_three(), reintroduced))));
    CPPL_CHECK(accepted(goal, proof));
}

CPPL_TEST(the_kernel_states_the_consequence_premise_itself) {
    const k::Proposition existential = some_three();
    const k::Exists& opened = std::get<k::Exists>(existential.node);
    const k::Proposition goal = eq(kU8, var(4), lit(kU8, 0));
    const k::Proposition premise = k::existential_premise(opened, goal);
    CPPL_CHECK(premise ==
               k::Proposition::for_all(u8(), k::Proposition::implication(is_three(), eq(kU8, var(5), lit(kU8, 0)))));
}

CPPL_TEST(a_witness_cannot_escape_its_scope) {
    // forall a : u8. (exists x : u8. x == 3) -> a == 3 is false. Its evidence
    // would conclude `x == 3` of the opened witness and offer that for `a`;
    // the kernel states the consequence's goal lifted past the witness, so the
    // hypothesis about the witness is not a hypothesis about `a`.
    const k::Proposition goal =
        k::Proposition::for_all(u8(), k::Proposition::implication(some_three(), eq(kU8, var(0), lit(kU8, 3))));
    const k::ProofTerm proof = k::ProofTerm::forall_introduction(
        u8(),
        k::ProofTerm::implication_introduction(
            some_three(),
            k::ProofTerm::existential_elimination(
                some_three(), hyp(0),
                k::ProofTerm::forall_introduction(u8(), k::ProofTerm::implication_introduction(is_three(), hyp(0))))));
    CPPL_CHECK(rejection(goal, proof) == k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(an_existential_is_not_eliminated_as_a_universal) {
    const k::Proposition universal = k::Proposition::for_all(u8(), is_three());
    const k::Proposition goal = k::Proposition::implication(some_three(), eq(kU8, lit(kU8, 3), lit(kU8, 3)));
    // Restating the existential as the universal with the same body.
    const k::ProofTerm restated = k::ProofTerm::implication_introduction(
        some_three(),
        k::ProofTerm::existential_elimination(
            universal, hyp(0),
            k::ProofTerm::forall_introduction(u8(), k::ProofTerm::implication_introduction(is_three(), refl()))));
    CPPL_CHECK(rejection(goal, restated) == k::RejectionKind::ProofShapeMismatch);
    // A universal premise opened as though it were an existential.
    const k::Proposition from_universal = k::Proposition::implication(universal, eq(kU8, lit(kU8, 3), lit(kU8, 3)));
    const k::ProofTerm misused = k::ProofTerm::implication_introduction(
        universal,
        k::ProofTerm::existential_elimination(
            some_three(), hyp(0),
            k::ProofTerm::forall_introduction(u8(), k::ProofTerm::implication_introduction(is_three(), refl()))));
    CPPL_CHECK(rejection(from_universal, misused) == k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(an_existential_eliminated_without_evidence_for_it_is_refused) {
    // Nothing establishes `exists x. x == 3` here but reflexivity, which does
    // not.
    const k::Proposition goal = eq(kU8, lit(kU8, 1), lit(kU8, 1));
    const k::ProofTerm proof = k::ProofTerm::existential_elimination(
        some_three(), refl(),
        k::ProofTerm::forall_introduction(u8(), k::ProofTerm::implication_introduction(is_three(), refl())));
    CPPL_CHECK(rejection(goal, proof) == k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(a_consequence_for_another_premise_is_refused) {
    const k::Proposition goal = k::Proposition::implication(some_three(), eq(kU8, lit(kU8, 1), lit(kU8, 1)));
    const k::ProofTerm proof = k::ProofTerm::implication_introduction(
        some_three(), k::ProofTerm::existential_elimination(
                          some_three(), hyp(0),
                          k::ProofTerm::forall_introduction(
                              u8(), k::ProofTerm::implication_introduction(eq(kU8, var(0), lit(kU8, 4)), refl()))));
    CPPL_CHECK(rejection(goal, proof) == k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(malformed_existentials_are_refused) {
    // A binder of no supported type.
    const k::Proposition unsupported =
        k::Proposition::exists(k::Type{k::IntType{0, k::Signedness::Unsigned}}, eq(kU8, lit(kU8, 0), lit(kU8, 0)));
    CPPL_CHECK(rejection(unsupported, refl()) == k::RejectionKind::MalformedProposition);
    // A body naming a variable no binder introduces.
    const k::Proposition unbound = k::Proposition::exists(u8(), eq(kU8, var(1), lit(kU8, 0)));
    CPPL_CHECK(rejection(unbound, k::ProofTerm::existential_introduction(u8(), lit(kU8, 0),
                                                                         eq(kU8, var(1), lit(kU8, 0)), refl())) ==
               k::RejectionKind::MalformedProposition);
    // A witness naming a variable no binder introduces.
    CPPL_CHECK(rejection(some_three(), k::ProofTerm::existential_introduction(u8(), var(7), is_three(), refl())) ==
               k::RejectionKind::MalformedProofTerm);
    // An elimination restating a malformed existential.
    CPPL_CHECK(
        rejection(eq(kU8, lit(kU8, 0), lit(kU8, 0)), k::ProofTerm::existential_elimination(unbound, refl(), refl())) ==
        k::RejectionKind::MalformedProposition);
}

CPPL_TEST(substitution_and_shifting_pass_under_an_existential_binder) {
    // exists x. x == #1, with #1 free: shifting moves only the free variable,
    // and instantiating the free variable leaves the bound one in place.
    const k::Proposition open = k::Proposition::exists(u8(), eq(kU8, var(0), var(1)));
    CPPL_CHECK(k::shift(open, 1) == k::Proposition::exists(u8(), eq(kU8, var(0), var(2))));
    CPPL_CHECK(k::instantiate(open, lit(kU8, 9)) == k::Proposition::exists(u8(), eq(kU8, var(0), lit(kU8, 9))));
    CPPL_CHECK(k::describe(open).starts_with("exists "));
}

CPPL_TEST(every_witness_is_accepted_exactly_when_its_instance_holds) {
    // exists x : u4. x * x == c, for every c and every witness: reflexivity
    // closes the instance exactly when the witness squares to c.
    std::uint32_t acceptances = 0;
    for (k::Wide target = 0; target < 16; ++target) {
        const k::Proposition body = eq(kU4, mul(kU4, var(0), var(0)), lit(kU4, target));
        const k::Proposition goal = k::Proposition::exists(k::Type{kU4}, body);
        bool witnessed = false;
        for (k::Wide witness = 0; witness < 16; ++witness) {
            const bool holds = (witness * witness) % 16 == target;
            const bool proven =
                accepted(goal, k::ProofTerm::existential_introduction(k::Type{kU4}, lit(kU4, witness), body, refl()));
            CPPL_CHECK(proven == holds);
            witnessed = witnessed || proven;
            acceptances += proven ? 1 : 0;
        }
        // 2, 3, 5, ... are squares of nothing modulo 16: no witness, no proof.
        if (target == 2 || target == 3 || target == 5)
            CPPL_CHECK(!witnessed);
    }
    CPPL_CHECK(acceptances == 16);
}
