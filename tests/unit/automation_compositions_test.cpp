// Automation's compositions of kernel rules, put to the kernel through the
// functions that build them (formal/rocq/Derived.v; docs/KERNEL.md 17).
//
// Derived.v proves of the model's checker that each composition is accepted
// exactly when its parts are; tests/kernel/derived_rules_test.cpp states the
// same of the kernel over generated derivations, with the compositions written
// out by hand. These state that the producers build them as stated: each goal
// below is closed by one composition only, and the kernel refuses the evidence
// if the producer builds it any other way. Automation's fallbacks are not
// consulted where they could close the goal another way, so a composition
// built wrongly cannot hide behind them.

#include "cppl/automation/evidence.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/conversion.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/testing/kernel_generator.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <iostream>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace o = cppl::obligations;
namespace gen = cppl::testing::kernel_generator;

const k::IntType kWord{32, k::Signedness::Unsigned};
const k::IntType kByte{8, k::Signedness::Unsigned};

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term word(std::int64_t value) {
    return k::Term::literal(kWord, value);
}

k::Term add(k::Term a, k::Term b) {
    return k::Term::primitive(k::PrimOp::AddWrap, kWord, {std::move(a), std::move(b)});
}

k::Proposition equal(k::Term a, k::Term b) {
    return k::Proposition::equality(k::Type{kWord}, std::move(a), std::move(b));
}

k::Proposition for_word(k::Proposition body) {
    return k::Proposition::for_all(k::Type{kWord}, std::move(body));
}

// SPEC: FORALL-001. A term inferred from a nested guard must survive
// removal of every local binder, including binders inside compound terms.
CPPL_TEST(guard_arguments_are_independent_of_all_eliminated_binders) {
    CPPL_CHECK(o::outside_binders(add(var(2), var(4)), 2) == add(var(0), var(2)));
    CPPL_CHECK(o::outside_binders(var(0), 0) == var(0));
    CPPL_CHECK(!o::outside_binders(add(var(2), var(0)), 2));
    CPPL_CHECK(!o::outside_binders(add(var(2), var(1)), 2));
    CPPL_CHECK(!o::outside_binders(var(2), 3));
}

bool accepts(const k::Context& context, const k::Proposition& goal, const k::ProofTerm& proof) {
    return k::check(context, goal, proof, k::CoreLimits{}).has_value();
}

bool accepts(const k::Proposition& goal, const k::ProofTerm& proof) {
    const k::Context context;
    return accepts(context, goal, proof);
}

// The case analyses `proof` makes, beneath what it introduces.
std::size_t case_analyses(const k::ProofTerm& proof) {
    if (const auto* quantified = std::get_if<k::ForallIntroduction>(&proof.node)) {
        return case_analyses(*quantified->body);
    }
    if (const auto* supposed = std::get_if<k::ImplicationIntroduction>(&proof.node)) {
        return case_analyses(*supposed->body);
    }
    const auto* cases = std::get_if<k::DisjunctionElimination>(&proof.node);
    return cases == nullptr ? 0 : 1 + case_analyses(*cases->left_case) + case_analyses(*cases->right_case);
}

// forall x. (x == 0 || x == 1) -> (x == 2 || x == 3) -> ... -> conclusion.
k::Proposition under_disjunctions(std::int64_t premises, k::Proposition conclusion) {
    while (premises-- > 0) {
        conclusion = k::Proposition::implication(
            k::Proposition::disjunction(equal(var(0), word(2 * premises)), equal(var(0), word((2 * premises) + 1))),
            std::move(conclusion));
    }
    return for_word(std::move(conclusion));
}

// The equalities a proposition states outside any quantifier, through its
// implications, conjunctions and disjunctions.
void equalities_of(const k::Proposition& proposition, std::vector<const k::Eq*>& found) {
    if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        found.push_back(equality);
    } else if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        equalities_of(*implication->premise, found);
        equalities_of(*implication->conclusion, found);
    } else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        equalities_of(*conjunction->left, found);
        equalities_of(*conjunction->right, found);
    } else if (const auto* disjunction = std::get_if<k::Or>(&proposition.node)) {
        equalities_of(*disjunction->left, found);
        equalities_of(*disjunction->right, found);
    }
}

} // namespace

// SPEC: PROOF-011
// rewrite_context_inst and chk_rewrite_context: the context a rewrite builds
// is the goal restated beneath the hole with the side rewritten taken out, so
// the goal is its instance at that side. Here the rewritten side is `x` and
// the goal also mentions `y`, which the context must carry past the hole.
CPPL_TEST(a_rewrite_fills_a_context_the_goal_is_the_instance_of) {
    const k::Proposition body = equal(add(var(0), var(1)), add(word(3), var(1)));
    const std::optional<k::Proposition> motive = o::rewrite_context(body, var(0));
    CPPL_CHECK(motive.has_value());
    CPPL_CHECK(*motive == equal(add(var(0), var(2)), add(word(3), var(2))));
    CPPL_CHECK(k::instantiate(*motive, var(0)) == body);
    CPPL_CHECK(!o::rewrite_context(body, word(4)).has_value());

    // forall y x. x == 3 -> x + y == 3 + y, by rewriting with the premise.
    const k::Proposition goal = for_word(for_word(k::Proposition::implication(equal(var(0), word(3)), body)));
    CPPL_CHECK(accepts(goal, o::automatic_evidence(k::Context{}, goal)));
    // forall x. x == 3 -> x + 1 == 4: the rest is closed by definition.
    const k::Proposition successor =
        for_word(k::Proposition::implication(equal(var(0), word(3)), equal(add(var(0), word(1)), word(4))));
    CPPL_CHECK(accepts(successor, o::automatic_evidence(k::Context{}, successor)));
}

// SPEC: PROOF-011
// chk_symmetry and chk_rewrite_context_back: forall x. 3 + 0 == x -> x == 3.
// The premise's left side is not in the goal and its right side is, so the
// rewrite runs from the premise turned around, its kept side carried past the
// hole.
CPPL_TEST(a_rewrite_from_the_right_side_turns_the_equality_around) {
    const k::Proposition goal =
        for_word(k::Proposition::implication(equal(add(word(3), word(0)), var(0)), equal(var(0), word(3))));
    CPPL_CHECK(accepts(goal, o::automatic_evidence(k::Context{}, goal)));
    // Not by definition alone.
    CPPL_CHECK(!accepts(goal, o::definitional_evidence(goal)));
}

// Twelve disjunctive premises have 4096 branches. Where none closes the goal the
// kernel refuses the first, so no other is built; where each does, all are.
CPPL_TEST(a_candidate_ends_at_the_first_branch_nothing_closes) {
    const k::Proposition fails = under_disjunctions(12, equal(word(100), word(200)));
    const k::ProofTerm refused = o::automatic_evidence(k::Context{}, fails);
    CPPL_CHECK(!accepts(fails, refused));
    CPPL_CHECK(case_analyses(refused) == 12);

    const k::Proposition holds = under_disjunctions(3, equal(add(word(100), word(200)), word(300)));
    const k::ProofTerm whole = o::automatic_evidence(k::Context{}, holds);
    CPPL_CHECK(accepts(holds, whole));
    CPPL_CHECK(case_analyses(whole) == 7);
}

// SPEC: PROOF-011
// chk_definitional: definitional evidence takes the side of each disjunction
// it is asked for and states reflexivity there; the other side is not what
// it proves.
CPPL_TEST(definitional_evidence_proves_the_side_it_takes) {
    const k::Proposition definitional =
        k::Proposition::conjunction(equal(add(var(0), word(0)), var(0)), equal(var(0), var(0)));
    const k::Proposition left = for_word(k::Proposition::disjunction(definitional, equal(var(0), word(1))));
    const k::Proposition right = for_word(k::Proposition::disjunction(equal(var(0), word(1)), definitional));
    CPPL_CHECK(accepts(left, o::definitional_evidence(left)));
    CPPL_CHECK(!accepts(left, o::definitional_evidence(left, true)));
    CPPL_CHECK(accepts(right, o::definitional_evidence(right, true)));
    CPPL_CHECK(!accepts(right, o::definitional_evidence(right)));
}

// SPEC: LAW-001
// chk_cases_on: forall x. x < 5 || 5 <= x holds by neither side alone; the
// search takes cases on the first side's comparison, the goal shifted past
// the hole of the case analysis.
CPPL_TEST(a_decided_disjunction_is_proven_by_cases_on_its_first_side) {
    const k::Term x = var(0);
    const k::Term five = k::Term::literal(kByte, 5);
    const k::Proposition goal = k::Proposition::for_all(
        k::Type{kByte},
        k::Proposition::disjunction(k::predicate(k::Term::primitive(k::PrimOp::Less, kByte, {x, five}), true),
                                    k::predicate(k::Term::primitive(k::PrimOp::LessEqual, kByte, {five, x}), true)));
    const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(evidence.has_value() && accepts(goal, evidence->proof));
}

// SPEC: LAW-001
// chk_premise_split: forall x. (x < 5 ? 1 : 2) == 1 -> x < 5 holds by cases
// on the selection the premise states something about: where x < 5 the goal
// is supposed, and where it fails the premise says 2 == 1.
CPPL_TEST(a_premise_about_a_selection_is_split_on_its_condition) {
    const k::Term x = var(0);
    const k::Term condition = k::Term::primitive(k::PrimOp::Less, kByte, {x, k::Term::literal(kByte, 5)});
    const k::Term selection = k::Term::primitive(k::PrimOp::Select, kByte,
                                                 {condition, k::Term::literal(kByte, 1), k::Term::literal(kByte, 2)});
    const k::Proposition goal = k::Proposition::for_all(
        k::Type{kByte},
        k::Proposition::implication(k::Proposition::equality(k::Type{kByte}, selection, k::Term::literal(kByte, 1)),
                                    k::predicate(condition, true)));
    const k::Context context;
    const auto evidence = cppl::automation::propose(context, goal);
    CPPL_CHECK(evidence.has_value());
    CPPL_CHECK(evidence.has_value() && accepts(goal, evidence->proof));
}

// SPEC: PROOF-011
// chk_rewrite_context over generated derivations: each equality a generated
// fact states outside its quantifiers has its sides taken out in turn. The
// context is the fact at that side, and a rewrite through it at reflexivity,
// from the side to its normal form, is accepted exactly when the equality is
// and the generated evidence proves the context at the normal form.
CPPL_TEST(a_rewrite_through_a_built_context_is_accepted_exactly_when_its_parts_are) {
    unsigned rewritten = 0;
    unsigned accepted = 0;
    for (unsigned sample = 0; sample < 1500; ++sample) {
        gen::SeededChoices choices(0xc07e7u * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, gen::Mode::Derivation);
        const k::Context& context = generated.context;
        const k::Proposition& goal = generated.goal;
        std::vector<const k::Eq*> equalities;
        equalities_of(goal, equalities);
        for (const k::Eq* equality : equalities) {
            for (const k::Term* side : {&equality->lhs, &equality->rhs}) {
                const std::optional<k::Proposition> motive = o::rewrite_context(goal, *side);
                CPPL_CHECK(motive.has_value());
                if (!motive.has_value()) {
                    continue;
                }
                CPPL_CHECK(k::instantiate(*motive, *side) == goal);
                const auto normal = k::normalize(context, *side, k::CoreLimits{});
                const k::Term other = normal.has_value() ? *normal : *side;
                const k::ProofTerm whole = k::ProofTerm::equality_elimination(
                    equality->type, *side, other, *motive, k::ProofTerm::reflexivity(), generated.proof);
                const bool parts = accepts(context, k::Proposition::equality(equality->type, *side, other),
                                           k::ProofTerm::reflexivity()) &&
                                   accepts(context, k::instantiate(*motive, other), generated.proof);
                const bool verdict = accepts(context, goal, whole);
                if (verdict != parts) {
                    std::cerr << "sample " << sample << ": the rewrite is " << (verdict ? "accepted" : "refused")
                              << " and its parts are " << (parts ? "accepted" : "refused")
                              << "\n  goal: " << k::describe(goal) << '\n';
                }
                CPPL_CHECK(verdict == parts);
                ++rewritten;
                accepted += verdict ? 1u : 0u;
            }
        }
    }
    std::cout << rewritten << " rewrites through a built context, " << accepted << " accepted\n";
    CPPL_CHECK(rewritten >= 500);
    CPPL_CHECK(accepted * 5 >= rewritten);
}
