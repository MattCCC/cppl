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
#include "cppl/testing/kernel_generator.hpp"
#include "cppl/testing/kernel_oracle.hpp"
#include "cppl/testing/test.hpp"

#include <iostream>
#include <utility>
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
