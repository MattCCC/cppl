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

#include <cstddef>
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

// Automation's case analysis on a boolean (cases_on in
// compiler/automation/src/arithmetic.cpp; ecases_on in Derived.v): the split
// between one and zero, the motive ignoring the value.
k::ProofTerm cases_on(const k::Term& condition, const k::Proposition& goal, k::ProofTerm when_true,
                      k::ProofTerm when_false) {
    return k::ProofTerm::conditional_elimination(
        k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1), k::Term::literal(k::kBoolean, 0),
        k::shift(goal, 1), k::ProofTerm::implication_introduction(k::predicate(condition, true), std::move(when_true)),
        k::ProofTerm::implication_introduction(k::predicate(condition, false), std::move(when_false)));
}

// Automation's split on a selection a premise states something about
// (by_premise_selection in compiler/automation/src/arithmetic.cpp;
// epremise_split in Derived.v): `stated` is the premise with the hole for the
// selection, and `premise` its own evidence.
k::ProofTerm premise_split(const k::IntType& type, const k::Term& condition, const k::Term& when_true_value,
                           const k::Term& when_false_value, const k::Proposition& stated, const k::Proposition& goal,
                           k::ProofTerm when_true, k::ProofTerm when_false, k::ProofTerm premise) {
    const k::Term selection =
        k::Term::primitive(k::PrimOp::Select, type, {condition, when_true_value, when_false_value});
    const auto arm = [&](bool taken, const k::Term& value, k::ProofTerm body) {
        return k::ProofTerm::implication_introduction(
            k::predicate(condition, taken),
            k::ProofTerm::implication_introduction(k::instantiate(stated, value), std::move(body)));
    };
    k::ProofTerm cases = k::ProofTerm::conditional_elimination(
        k::Type{type}, condition, when_true_value, when_false_value,
        k::Proposition::implication(stated, k::shift(goal, 1)), arm(true, when_true_value, std::move(when_true)),
        arm(false, when_false_value, std::move(when_false)));
    return k::ProofTerm::implication_elimination(
        k::Proposition::implication(k::instantiate(stated, selection), goal), std::move(cases), std::move(premise));
}

// Evidence closed over the laws it rests on, the first outermost (lower_proofs
// in compiler/obligations/src/generate.cpp; eimps in Derived.v).
k::ProofTerm relative(const std::vector<k::Proposition>& laws, k::ProofTerm evidence) {
    for (auto law = laws.rbegin(); law != laws.rend(); ++law) {
        evidence = k::ProofTerm::implication_introduction(*law, std::move(evidence));
    }
    return evidence;
}

k::Proposition relative_goal(const std::vector<k::Proposition>& laws, k::Proposition goal) {
    for (auto law = laws.rbegin(); law != laws.rend(); ++law) {
        goal = k::Proposition::implication(*law, std::move(goal));
    }
    return goal;
}

// A relative proof used where the same laws are supposed, each discharged by
// the hypothesis naming it, the first outermost (named_evidence in
// compiler/obligations/src/generate_proofs.cpp; edischarge in Derived.v).
k::ProofTerm discharge(const std::vector<k::Proposition>& laws, const std::vector<std::uint32_t>& hypotheses,
                       const k::Proposition& goal, k::ProofTerm evidence) {
    k::Proposition current = relative_goal(laws, goal);
    for (std::size_t index = 0; index < laws.size(); ++index) {
        k::Proposition conclusion = *std::get<k::Implies>(current.node).conclusion;
        evidence = k::ProofTerm::implication_elimination(std::move(current), std::move(evidence),
                                                         k::ProofTerm::hypothesis(k::HypothesisIndex{hypotheses[index]}));
        current = std::move(conclusion);
    }
    return evidence;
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

// SPEC: LAW-001
// chk_cases_on: automation's case analysis on a boolean is accepted exactly
// when the condition is a boolean and each case proves the goal with the
// condition's truth, or its falsity, supposed. As for `cases`, the goal is each
// generated fact, the condition compares two literals, and the cases are the
// generated evidence or the supposition itself; the arms are one and zero.
CPPL_TEST(a_boolean_case_analysis_is_accepted_exactly_when_its_cases_are) {
    oracle::Statistics statistics;
    unsigned composed = 0;
    unsigned accepted = 0;
    const k::IntType byte{8, k::Signedness::Unsigned};
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0xca5e0u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition& goal = generated.goal;
        const k::ProofTerm unused = gen::lift(generated.proof, 1);
        const k::ProofTerm named = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
        const k::Term condition =
            k::Term::primitive(k::PrimOp::LessEqual, byte,
                               {k::Term::literal(byte, sample % 5), k::Term::literal(byte, (sample / 5) % 5)});

        const std::vector<std::pair<k::ProofTerm, k::ProofTerm>> cases{
            {unused, unused},
            {unused, named},
            {named, unused},
        };
        for (const auto& [when_true, when_false] : cases) {
            const k::ProofTerm whole = cases_on(condition, goal, when_true, when_false);
            const bool parts =
                accepts(context, k::Proposition::implication(k::predicate(condition, true), goal),
                        k::ProofTerm::implication_introduction(k::predicate(condition, true), when_true)) &&
                accepts(context, k::Proposition::implication(k::predicate(condition, false), goal),
                        k::ProofTerm::implication_introduction(k::predicate(condition, false), when_false));
            const bool verdict = accepts(context, goal, whole);
            if (verdict != parts) {
                std::cerr << "sample " << sample << ": the case analysis is " << (verdict ? "accepted" : "refused")
                          << " and its cases are " << (parts ? "accepted" : "refused") << "\n  goal: "
                          << k::describe(goal) << '\n';
            }
            CPPL_CHECK(verdict == parts);
            ++composed;
            accepted += verdict ? 1u : 0u;
            examine(context, goal, whole, statistics);
        }

        const k::Term not_boolean = k::Term::literal(byte, 1);
        CPPL_CHECK(!accepts(context, goal, cases_on(not_boolean, goal, unused, unused)));
    }
    std::cout << composed << " case analyses composed, " << accepted << " accepted\n";
    CPPL_CHECK(accepted * 5 >= composed);
    CPPL_CHECK(accepted < composed);
}

// SPEC: LAW-001
// chk_premise_split: a split on a selection a premise states something about
// is accepted exactly when the premise and goal are well formed, the
// selection is typed, and each case proves the goal with the condition's
// outcome and the premise at that case's value supposed. The premise states
// of a selection between 3 and 5 that it is 3, 4 or 5; the goal is each
// generated fact; the cases are the generated evidence, or the premise at the
// case's value, which proves the goal only where it is that statement.
CPPL_TEST(a_split_on_a_premise_selection_is_accepted_exactly_when_its_parts_are) {
    oracle::Statistics statistics;
    unsigned composed = 0;
    unsigned accepted = 0;
    const k::IntType byte{8, k::Signedness::Unsigned};
    const k::Term three = k::Term::literal(byte, 3);
    const k::Term five = k::Term::literal(byte, 5);
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0x5e1ecu * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition& goal = generated.goal;
        const k::Term condition =
            k::Term::primitive(k::PrimOp::Less, byte,
                               {k::Term::literal(byte, sample % 7), k::Term::literal(byte, (sample / 7) % 7)});
        const k::Proposition stated = k::Proposition::equality(k::Type{byte}, k::Term::variable(k::VarIndex{0}),
                                                               k::Term::literal(byte, 3 + sample % 3));
        const k::Term selection = k::Term::primitive(k::PrimOp::Select, byte, {condition, three, five});
        const k::Proposition premise = k::instantiate(stated, selection);
        const k::Proposition whole_goal = k::Proposition::implication(premise, goal);
        const k::ProofTerm unused = gen::lift(generated.proof, 3);
        const k::ProofTerm named = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
        const k::ProofTerm own = k::ProofTerm::hypothesis(k::HypothesisIndex{0});

        const std::vector<std::pair<k::ProofTerm, k::ProofTerm>> cases{
            {unused, unused},
            {unused, named},
            {named, unused},
        };
        for (const auto& [when_true, when_false] : cases) {
            const k::ProofTerm whole = k::ProofTerm::implication_introduction(
                premise, premise_split(byte, condition, three, five, stated, goal, when_true, when_false, own));
            const auto arm = [&](bool taken, const k::Term& value, const k::ProofTerm& body) {
                const k::Proposition supposed = k::instantiate(stated, value);
                return accepts(
                    context,
                    k::Proposition::implication(
                        premise, k::Proposition::implication(k::predicate(condition, taken),
                                                             k::Proposition::implication(supposed, goal))),
                    k::ProofTerm::implication_introduction(
                        premise, k::ProofTerm::implication_introduction(
                                     k::predicate(condition, taken),
                                     k::ProofTerm::implication_introduction(supposed, body))));
            };
            const bool parts = arm(true, three, when_true) && arm(false, five, when_false);
            const bool verdict = accepts(context, whole_goal, whole);
            if (verdict != parts) {
                std::cerr << "sample " << sample << ": the premise split is " << (verdict ? "accepted" : "refused")
                          << " and its parts are " << (parts ? "accepted" : "refused") << "\n  goal: "
                          << k::describe(goal) << '\n';
            }
            CPPL_CHECK(verdict == parts);
            ++composed;
            accepted += verdict ? 1u : 0u;
            examine(context, whole_goal, whole, statistics);
        }

    }
    std::cout << composed << " premise splits composed, " << accepted << " accepted\n";
    CPPL_CHECK(accepted * 5 >= composed);
    CPPL_CHECK(accepted < composed);
}

// SPEC: TRUSTED-002
// chk_relative and chk_discharge: evidence closed over the trusted laws it
// rests on is accepted exactly when it proves the goal with the laws supposed,
// the first outermost; and a proof so closed, used where the same laws are
// supposed, each discharged at the hypothesis naming it, is accepted exactly
// when the closed proof is. The laws are the generated fact and a reflexive
// equality; the evidence is the generated evidence, which uses neither, or a
// hypothesis naming one of them.
CPPL_TEST(a_proof_relative_to_trusted_laws_is_accepted_exactly_when_its_evidence_is) {
    oracle::Statistics statistics;
    unsigned closed = 0;
    unsigned accepted = 0;
    const k::IntType byte{8, k::Signedness::Unsigned};
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0x7a57u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition& goal = generated.goal;
        const k::Proposition reflexive =
            k::Proposition::equality(k::Type{byte}, k::Term::literal(byte, sample % 256), k::Term::literal(byte, sample % 256));
        const std::vector<k::Proposition> laws{goal, reflexive};
        const k::Proposition stated = relative_goal(laws, goal);

        const bool alone = accepts(context, goal, generated.proof);
        const bool goal_well_formed = accepts(context, k::Proposition::implication(goal, goal),
                                              k::ProofTerm::implication_introduction(goal, k::ProofTerm::hypothesis(k::HypothesisIndex{0})));
        const std::vector<std::pair<k::ProofTerm, bool>> bodies{
            {gen::lift(generated.proof, 2), alone},
            {k::ProofTerm::hypothesis(k::HypothesisIndex{1}), goal_well_formed},
            {k::ProofTerm::hypothesis(k::HypothesisIndex{0}), goal_well_formed && goal == reflexive},
        };
        for (const auto& [body, expected] : bodies) {
            const k::ProofTerm whole = relative(laws, body);
            const bool verdict = accepts(context, stated, whole);
            if (verdict != expected) {
                std::cerr << "sample " << sample << ": the closure is " << (verdict ? "accepted" : "refused")
                          << " and its evidence is " << (expected ? "accepted" : "refused") << "\n  goal: "
                          << k::describe(goal) << '\n';
            }
            CPPL_CHECK(verdict == expected);
            ++closed;
            accepted += verdict ? 1u : 0u;
            examine(context, stated, whole, statistics);

            // Used by another proof resting on the same laws: discharged at
            // the hypotheses naming them, outermost first, and not at them
            // traded unless they state the same.
            const k::ProofTerm used =
                relative(laws, discharge(laws, {1, 0}, goal, gen::lift(whole, 2)));
            CPPL_CHECK(accepts(context, stated, used) == verdict);
            const k::ProofTerm traded =
                relative(laws, discharge(laws, {0, 1}, goal, gen::lift(whole, 2)));
            if (!(goal == reflexive)) {
                CPPL_CHECK(!accepts(context, stated, traded));
            }
        }
        // Closed in the other order, the laws are not those the goal names.
        if (!(goal == reflexive)) {
            CPPL_CHECK(
                !accepts(context, stated, relative({reflexive, goal}, k::ProofTerm::hypothesis(k::HypothesisIndex{0}))));
        }
    }
    std::cout << closed << " closures over trusted laws, " << accepted << " accepted\n";
    CPPL_CHECK(accepted * 3 >= closed);
    CPPL_CHECK(accepted < closed);
}

// SPEC: CASE-013 CASE-014
// chk_omitted_case: an omitted case is its refutation closed over the path's
// introductions, a binder and two premises, then over a trusted law. It is
// accepted exactly when the refutation is, beneath them, and whatever the
// goal: the generated fact and a premise refuting it, refuted into False,
// close False, the fact and their conjunction alike.
CPPL_TEST(an_omitted_case_is_closed_exactly_when_its_refutation_is_whatever_the_goal) {
    unsigned closed = 0;
    const k::IntType byte{8, k::Signedness::Unsigned};
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0x0b17u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition fact = k::shift(generated.goal, 1);
        const k::Proposition refuting = k::Proposition::implication(fact, k::Proposition::falsity());
        const k::Proposition law = k::Proposition::equality(k::Type{byte}, k::Term::literal(byte, 1),
                                                            k::Term::literal(byte, 1));
        const k::ProofTerm absurd = k::ProofTerm::implication_elimination(
            refuting, k::ProofTerm::hypothesis(k::HypothesisIndex{0}), k::ProofTerm::hypothesis(k::HypothesisIndex{1}));
        const auto path = [&](const k::Proposition& goal) {
            return relative_goal(
                {law}, k::Proposition::for_all(
                           k::Type{byte},
                           k::Proposition::implication(fact, k::Proposition::implication(refuting, goal))));
        };
        const k::ProofTerm whole = relative(
            {law}, k::ProofTerm::forall_introduction(
                       k::Type{byte}, k::ProofTerm::implication_introduction(
                                          fact, k::ProofTerm::implication_introduction(
                                                    refuting, k::ProofTerm::falsity_elimination(absurd)))));

        // The refutation on its own, with no binder, premise order or law
        // around it.
        const k::Proposition bare = k::Proposition::implication(generated.goal, k::Proposition::falsity());
        const bool refuted = accepts(
            context,
            k::Proposition::implication(generated.goal,
                                        k::Proposition::implication(bare, k::Proposition::falsity())),
            k::ProofTerm::implication_introduction(
                generated.goal,
                k::ProofTerm::implication_introduction(
                    bare, k::ProofTerm::implication_elimination(bare, k::ProofTerm::hypothesis(k::HypothesisIndex{0}),
                                                                k::ProofTerm::hypothesis(k::HypothesisIndex{1})))));
        const bool closes = accepts(context, path(k::Proposition::falsity()), whole);
        CPPL_CHECK(closes == refuted);
        CPPL_CHECK(accepts(context, path(fact), whole) == closes);
        CPPL_CHECK(accepts(context, path(k::Proposition::conjunction(fact, fact)), whole) == closes);
        closed += closes ? 1u : 0u;

        // The binder introduced inside the premises is not the path's order.
        const k::ProofTerm reordered = relative(
            {law}, k::ProofTerm::implication_introduction(
                       fact, k::ProofTerm::forall_introduction(
                                 k::Type{byte}, k::ProofTerm::implication_introduction(
                                                    refuting, k::ProofTerm::falsity_elimination(absurd)))));
        CPPL_CHECK(!accepts(context, path(k::Proposition::falsity()), reordered));
    }
    std::cout << closed << " of 1500 omitted cases closed\n";
    CPPL_CHECK(closed > 1000);
}
