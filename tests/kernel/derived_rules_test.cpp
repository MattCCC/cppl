// The derived rules proof statements elaborate to, put to the kernel itself
// (formal/coq/Derived.v; docs/KERNEL.md 17).
//
// A proof statement adds no rule: the obligations generator composes the
// kernel's own rules, and Derived.v proves of the model's checker that each
// composition is accepted exactly when its parts are. These properties state
// the same of the kernel, over the derivations tests/support/kernel generates:
// built rule by rule, mostly valid, with deliberate defects. Each derivation,
// accepted or not, is put in every place a composition has, the kernel's
// verdict on the whole is compared with its verdicts on the parts, and whatever
// it accepts is put to the independent model as well. A fixed seed makes every
// run the same run.

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/kernel_generator.hpp"
#include "cppl/testing/kernel_oracle.hpp"
#include "cppl/testing/test.hpp"

#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace gen = cppl::testing::kernel_generator;
namespace oracle = cppl::testing::kernel_oracle;

bool accepts(const k::Context& context, const k::Proposition& goal, const k::ProofTerm& proof) {
    return k::check(context, goal, proof, k::CoreLimits{}).has_value();
}

// `let h : fact = evidence; rest` for `goal` (establish in
// compiler/obligations/src/generate_proofs.cpp; elet in Derived.v).
k::ProofTerm let(const k::Proposition& fact, const k::Proposition& goal, k::ProofTerm rest, k::ProofTerm evidence) {
    return k::ProofTerm::implication_elimination(k::Proposition::implication(fact, goal),
                                                 k::ProofTerm::implication_introduction(fact, std::move(rest)),
                                                 std::move(evidence));
}

// One split of `cases` on `condition` (prove_cases in
// compiler/obligations/src/generate_cases.cpp; esplit in Derived.v).
k::ProofTerm split(const k::Term& condition, const k::Proposition& goal, k::ProofTerm when_true,
                   k::ProofTerm when_false) {
    const k::Term one = k::Term::literal(k::kBoolean, 1);
    return k::ProofTerm::conditional_elimination(
        k::Type{k::kBoolean}, condition, one, one, k::shift(goal, 1),
        k::ProofTerm::implication_introduction(k::predicate(condition, true), std::move(when_true)),
        k::ProofTerm::implication_introduction(k::predicate(condition, false), std::move(when_false)));
}

// Evidence for `available` offered for `goal`, two equalities whose sides have
// the same normal forms (convert_equality in
// compiler/obligations/src/generate_evidence.cpp; econvert in Derived.v).
k::ProofTerm convert(const k::Eq& available, const k::Eq& goal, k::ProofTerm evidence) {
    const k::Term hole = k::Term::variable(k::VarIndex{0});
    k::ProofTerm right = k::ProofTerm::equality_elimination(
        goal.type, goal.rhs, available.rhs, k::Proposition::equality(goal.type, k::shift(available.lhs, 1), hole),
        k::ProofTerm::reflexivity(), std::move(evidence));
    return k::ProofTerm::equality_elimination(goal.type, goal.lhs, available.lhs,
                                              k::Proposition::equality(goal.type, hole, k::shift(goal.rhs, 1)),
                                              k::ProofTerm::reflexivity(), std::move(right));
}

// What the composed evidence is accepted for must be true in the model too.
void examine(const k::Context& context, const k::Proposition& goal, const k::ProofTerm& proof,
             oracle::Statistics& statistics) {
    const gen::Sample composed{context, goal, proof, gen::Mode::Derivation};
    if (const auto violation = oracle::examine(composed, statistics)) {
        std::cerr << *violation << '\n';
        CPPL_CHECK(!violation.has_value());
    }
}

} // namespace

// SPEC: PROOF-012 PROOF-013 PROOF-014
// check_let: the let is accepted exactly when its evidence proves the fact and
// its rest proves the goal with the fact supposed. Each generated derivation is
// the evidence, and the rest uses it three ways: names h, which is the fact; is
// the derivation again, under one more premise it does not use; and pairs the
// two. No rest closes the goal unless the evidence holds, so a let accepted
// for a false fact is a soundness failure the model reports.
CPPL_TEST(a_let_is_accepted_exactly_when_its_evidence_and_its_rest_are) {
    oracle::Statistics statistics;
    unsigned composed = 0;
    unsigned accepted = 0;
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0x1e70024u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition& fact = generated.goal;
        const k::ProofTerm& evidence = generated.proof;
        const k::ProofTerm named = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
        const k::ProofTerm unused = gen::lift(evidence, 1);

        const std::vector<std::pair<k::Proposition, k::ProofTerm>> uses{
            {fact, named},
            {fact, unused},
            {k::Proposition::conjunction(fact, fact), k::ProofTerm::conjunction_introduction(named, unused)},
        };
        for (const auto& [goal, rest] : uses) {
            const k::ProofTerm whole = let(fact, goal, rest, evidence);
            const bool parts = accepts(context, fact, evidence) &&
                               accepts(context, k::Proposition::implication(fact, goal),
                                       k::ProofTerm::implication_introduction(fact, rest));
            const bool verdict = accepts(context, goal, whole);
            if (verdict != parts) {
                std::cerr << "sample " << sample << ": the let is " << (verdict ? "accepted" : "refused")
                          << " and its parts are " << (parts ? "accepted" : "refused") << "\n  fact: "
                          << k::describe(fact) << "\n  goal: " << k::describe(goal) << '\n';
            }
            CPPL_CHECK(verdict == parts);
            ++composed;
            accepted += verdict ? 1u : 0u;
            examine(context, goal, whole, statistics);
        }
    }
    std::cout << composed << " lets composed, " << accepted << " accepted\n";
    // The property means something only if both verdicts occur, acceptance
    // often.
    CPPL_CHECK(accepted * 5 >= composed);
    CPPL_CHECK(accepted < composed);
}

// SPEC: PROOF-014 PROOF-015
// The let manufactures nothing: h is not in scope in its own evidence, where
// at the top of a proof no premise stands, and the composition establishes the
// goal it restates and no other.
CPPL_TEST(a_let_cannot_name_itself_or_establish_another_goal) {
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0x1e70025u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition& fact = generated.goal;
        const k::ProofTerm named = k::ProofTerm::hypothesis(k::HypothesisIndex{0});

        CPPL_CHECK(!accepts(context, fact, let(fact, fact, named, named)));

        // The rest proves the restated goal, and the evidence may prove the
        // fact: only the restatement differs from the goal.
        const k::Proposition other = k::Proposition::conjunction(fact, fact);
        const k::ProofTerm restated = k::ProofTerm::implication_elimination(
            k::Proposition::implication(fact, other),
            k::ProofTerm::implication_introduction(fact, k::ProofTerm::conjunction_introduction(named, named)),
            generated.proof);
        CPPL_CHECK(!accepts(context, fact, restated));
        CPPL_CHECK(accepts(context, other, restated) == accepts(context, fact, generated.proof));
    }
}

// SPEC: CASE-006 CASE-010
// chk_split: one split of `cases` is accepted exactly when its discriminator is
// a boolean and each case proves the goal with the discriminator's truth, or
// its falsity, supposed. The goal is each generated fact; the discriminator
// compares two literals, so either case may be the one at hand; and the cases
// are the generated evidence, which ignores the premise, or the premise itself,
// which proves the goal only where it is the goal. A discriminator of another
// type splits nothing.
CPPL_TEST(a_case_split_is_accepted_exactly_when_its_cases_are) {
    oracle::Statistics statistics;
    unsigned composed = 0;
    unsigned accepted = 0;
    const k::IntType byte{8, k::Signedness::Unsigned};
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0xca5e5u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition& goal = generated.goal;
        const k::ProofTerm unused = gen::lift(generated.proof, 1);
        const k::ProofTerm named = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
        const k::Term condition =
            k::Term::primitive(k::PrimOp::Less, byte,
                               {k::Term::literal(byte, sample % 7), k::Term::literal(byte, (sample / 7) % 7)});

        const std::vector<std::pair<k::ProofTerm, k::ProofTerm>> cases{
            {unused, unused},
            {unused, named},
            {named, unused},
        };
        for (const auto& [when_true, when_false] : cases) {
            const k::ProofTerm whole = split(condition, goal, when_true, when_false);
            const bool parts =
                accepts(context, k::Proposition::implication(k::predicate(condition, true), goal),
                        k::ProofTerm::implication_introduction(k::predicate(condition, true), when_true)) &&
                accepts(context, k::Proposition::implication(k::predicate(condition, false), goal),
                        k::ProofTerm::implication_introduction(k::predicate(condition, false), when_false));
            const bool verdict = accepts(context, goal, whole);
            if (verdict != parts) {
                std::cerr << "sample " << sample << ": the split is " << (verdict ? "accepted" : "refused")
                          << " and its cases are " << (parts ? "accepted" : "refused") << "\n  goal: "
                          << k::describe(goal) << '\n';
            }
            CPPL_CHECK(verdict == parts);
            ++composed;
            accepted += verdict ? 1u : 0u;
            examine(context, goal, whole, statistics);
        }

        const k::Term not_boolean = k::Term::literal(byte, 1);
        CPPL_CHECK(!accepts(context, goal, split(not_boolean, goal, unused, unused)));
    }
    std::cout << composed << " splits composed, " << accepted << " accepted\n";
    CPPL_CHECK(accepted * 5 >= composed);
    CPPL_CHECK(accepted < composed);
}

// SPEC: CASE-013 CASE-014
// contradiction_goal_free: a contradiction closes its goal by falsity
// elimination from a refutation the goal takes no part in, so the same
// evidence closes every well-formed goal or none. Each generated fact stands
// beside a premise refuting it, and the refutation closes the fact, its
// conjunction with itself and False alike: all three or none of them.
CPPL_TEST(a_contradiction_closes_every_goal_or_none) {
    unsigned refuted = 0;
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0xc0de11u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition& fact = generated.goal;
        const k::Proposition refuting = k::Proposition::implication(fact, k::Proposition::falsity());
        const auto standing = [&](const k::Proposition& goal) {
            return k::Proposition::implication(fact, k::Proposition::implication(refuting, goal));
        };
        const k::ProofTerm absurd = k::ProofTerm::implication_elimination(
            refuting, k::ProofTerm::hypothesis(k::HypothesisIndex{0}), k::ProofTerm::hypothesis(k::HypothesisIndex{1}));
        const k::ProofTerm closed = k::ProofTerm::implication_introduction(
            fact, k::ProofTerm::implication_introduction(refuting, k::ProofTerm::falsity_elimination(absurd)));

        const bool closes = accepts(context, standing(k::Proposition::falsity()), closed);
        CPPL_CHECK(accepts(context, standing(fact), closed) == closes);
        CPPL_CHECK(accepts(context, standing(k::Proposition::conjunction(fact, fact)), closed) == closes);
        refuted += closes ? 1u : 0u;

        // Evidence for the fact is no refutation: it closes no goal this way.
        CPPL_CHECK(!accepts(context, fact, k::ProofTerm::falsity_elimination(generated.proof)));
    }
    std::cout << refuted << " of 1500 contradictions close their goals\n";
    CPPL_CHECK(refuted > 1000);
}

// SPEC: PROOF-007
// chk_instantiate: instantiating evidence for a universal at an argument is
// accepted exactly when the evidence is and the argument has the binder's
// type. Each generated fact that quantifies over an integer is instantiated at
// zero of that type, and at zero of another, which instantiates nothing.
CPPL_TEST(an_instantiation_is_accepted_exactly_when_its_evidence_and_argument_are) {
    oracle::Statistics statistics;
    unsigned instantiated = 0;
    unsigned accepted = 0;
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0x1a57u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const auto* quantified = std::get_if<k::Forall>(&generated.goal.node);
        if (quantified == nullptr) {
            continue;
        }
        const auto* integer = std::get_if<k::IntType>(&quantified->binder.node);
        if (integer == nullptr) {
            continue;
        }

        const k::Term argument = k::Term::literal(*integer, 0);
        const k::Proposition conclusion = k::instantiate(*quantified->body, argument);
        const k::ProofTerm whole = k::ProofTerm::forall_elimination(generated.goal, generated.proof, argument);
        const bool verdict = accepts(context, conclusion, whole);
        if (verdict != accepts(context, generated.goal, generated.proof)) {
            std::cerr << "sample " << sample << ": the instantiation is " << (verdict ? "accepted" : "refused")
                      << " and its evidence is not\n  goal: " << k::describe(generated.goal) << '\n';
        }
        CPPL_CHECK(verdict == accepts(context, generated.goal, generated.proof));
        ++instantiated;
        accepted += verdict ? 1u : 0u;
        examine(context, conclusion, whole, statistics);

        const k::IntType other{static_cast<std::uint16_t>(integer->width == 8 ? 16 : 8), integer->signedness};
        const k::Term mistyped = k::Term::literal(other, 0);
        CPPL_CHECK(!accepts(context, k::instantiate(*quantified->body, mistyped),
                            k::ProofTerm::forall_elimination(generated.goal, generated.proof, mistyped)));
    }
    std::cout << instantiated << " instantiations, " << accepted << " accepted\n";
    CPPL_CHECK(instantiated >= 100);
    CPPL_CHECK(accepted < instantiated);
}

// SPEC: PROOF-007
// chk_convert: evidence for one equality offered for another is accepted
// exactly when the evidence is and each side of the goal has the normal form of
// the evidence's side. Each generated equality at an integer type is offered
// for itself with zero added to its left side, which normalizes away, and with
// one added, which does not.
CPPL_TEST(a_conversion_is_accepted_exactly_when_its_evidence_and_normal_forms_are) {
    oracle::Statistics statistics;
    unsigned converted = 0;
    unsigned accepted = 0;
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0xc0e7u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const auto* equality = std::get_if<k::Eq>(&generated.goal.node);
        if (equality == nullptr) {
            continue;
        }
        const auto* integer = std::get_if<k::IntType>(&equality->type.node);
        if (integer == nullptr) {
            continue;
        }

        for (const k::Wide added : {k::Wide{0}, k::Wide{1}}) {
            const k::Eq goal{equality->type,
                             k::Term::primitive(k::PrimOp::AddWrap, *integer,
                                                {equality->lhs, k::Term::literal(*integer, added)}),
                             equality->rhs};
            const k::Proposition stated = k::Proposition::equality(goal.type, goal.lhs, goal.rhs);
            const k::ProofTerm whole = convert(*equality, goal, generated.proof);
            const bool verdict = accepts(context, stated, whole);

            const auto same = [&](const k::Term& left, const k::Term& right) {
                const auto first = k::normalize(context, left, k::CoreLimits{});
                const auto second = k::normalize(context, right, k::CoreLimits{});
                return first.has_value() && second.has_value() && *first == *second;
            };
            const bool parts = accepts(context, generated.goal, generated.proof) &&
                               same(goal.lhs, equality->lhs) && same(goal.rhs, equality->rhs);
            if (verdict != parts) {
                std::cerr << "sample " << sample << ": the conversion is " << (verdict ? "accepted" : "refused")
                          << " and its parts are " << (parts ? "accepted" : "refused") << "\n  goal: "
                          << k::describe(stated) << '\n';
            }
            CPPL_CHECK(verdict == parts);
            ++converted;
            accepted += verdict ? 1u : 0u;
            examine(context, stated, whole, statistics);
        }
    }
    std::cout << converted << " conversions, " << accepted << " accepted\n";
    CPPL_CHECK(converted >= 100);
    CPPL_CHECK(accepted * 4 >= converted);
    CPPL_CHECK(accepted < converted);
}

// SPEC: PROOF-011
// chk_symmetry: evidence for a = b rewritten into evidence for b = a at
// reflexivity, as automation rewrites with an available equality in the
// opposite direction, is accepted exactly when the evidence is.
CPPL_TEST(symmetry_is_accepted_exactly_when_its_evidence_is) {
    oracle::Statistics statistics;
    unsigned reversed = 0;
    unsigned accepted = 0;
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0x5e77u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const auto* equality = std::get_if<k::Eq>(&generated.goal.node);
        if (equality == nullptr) {
            continue;
        }
        const k::Proposition swapped = k::Proposition::equality(equality->type, equality->rhs, equality->lhs);
        const k::ProofTerm whole = k::ProofTerm::equality_elimination(
            equality->type, equality->lhs, equality->rhs,
            k::Proposition::equality(equality->type, k::shift(equality->rhs, 1), k::Term::variable(k::VarIndex{0})),
            generated.proof, k::ProofTerm::reflexivity());
        const bool verdict = accepts(context, swapped, whole);
        CPPL_CHECK(verdict == accepts(context, generated.goal, generated.proof));
        ++reversed;
        accepted += verdict ? 1u : 0u;
        examine(context, swapped, whole, statistics);
    }
    std::cout << reversed << " equalities reversed, " << accepted << " accepted\n";
    CPPL_CHECK(reversed >= 100);
    CPPL_CHECK(accepted < reversed);
}
