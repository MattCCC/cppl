#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "nonlinear_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <ranges>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation::detail::bit_bounds {

namespace k = kernel;
using Wide = k::Wide;

inline Wide power(std::uint16_t exponent) {
    return Wide{1} << exponent;
}

inline k::Proposition implication(k::Proposition premise, k::Proposition conclusion) {
    return k::Proposition::implication(std::move(premise), std::move(conclusion));
}

inline k::Proposition conjunction(k::Proposition left, k::Proposition right) {
    return k::Proposition::conjunction(std::move(left), std::move(right));
}

// The premises as facts where they are hypotheses, the last innermost, each
// also split into its conjuncts.
inline std::vector<Known> supposed(const std::vector<k::Proposition>& premises) {
    std::vector<Known> facts;
    for (std::size_t index = 0; index < premises.size(); ++index) {
        detail::split(
            premises[index],
            k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises.size() - 1 - index)}),
            facts);
    }
    return facts;
}

// Evidence for `goal` from `under`, evidence for it where `premise` is the
// innermost hypothesis, and `evidence` for the premise: the premise's evidence
// then appears once, however often `under` uses it.
inline k::ProofTerm cut(const k::Proposition& premise, const k::Proposition& goal, k::ProofTerm under,
                        k::ProofTerm evidence) {
    return k::ProofTerm::implication_elimination(implication(premise, goal),
                                                 k::ProofTerm::implication_introduction(premise, std::move(under)),
                                                 std::move(evidence));
}

// The hypotheses in scope, outermost first, and the cuts that put the later
// ones there. Each conjunction is eliminated once, by a cut that supposes its
// two sides, so that the steps that use a conjunct name a hypothesis rather
// than restate the conjunction it was drawn from.
class Scope {
  public:
    explicit Scope(std::vector<k::Proposition> hypotheses) : hypotheses_(std::move(hypotheses)) {}

    // `proposition`, with `evidence` for it here, as the innermost hypothesis.
    void suppose(k::Proposition proposition, k::ProofTerm evidence) {
        cuts_.push_back(Cut{proposition, std::move(evidence)});
        hypotheses_.push_back(std::move(proposition));
    }

    [[nodiscard]] std::size_t size() const {
        return hypotheses_.size();
    }

    [[nodiscard]] const k::Proposition& at(std::size_t position) const {
        return hypotheses_[position];
    }

    [[nodiscard]] k::ProofTerm hypothesis(std::size_t position) const {
        return k::ProofTerm::hypothesis(
            k::HypothesisIndex{static_cast<std::uint32_t>(hypotheses_.size() - 1 - position)});
    }

    // The two sides of every conjunction in scope, supposed, and theirs.
    void destructure() {
        for (std::size_t position = 0; position < hypotheses_.size(); ++position) {
            if (const auto* both = std::get_if<k::And>(&hypotheses_[position].node)) {
                const k::Proposition whole = hypotheses_[position];
                k::Proposition left = *both->left;
                k::Proposition right = *both->right;
                suppose(std::move(left), k::ProofTerm::conjunction_elimination(whole, hypothesis(position), false));
                suppose(std::move(right), k::ProofTerm::conjunction_elimination(whole, hypothesis(position), true));
            }
        }
    }

    // Every hypothesis in scope but a conjunction, as a fact.
    [[nodiscard]] std::vector<Known> facts() const {
        std::vector<Known> facts;
        for (std::size_t position = 0; position < hypotheses_.size(); ++position) {
            if (!std::holds_alternative<k::And>(hypotheses_[position].node)) {
                facts.push_back(Known{hypotheses_[position], hypothesis(position)});
            }
        }
        return facts;
    }

    // Evidence for `goal`, from `under`, evidence for it where every
    // hypothesis is in scope, inside the cuts that put the supposed ones there.
    [[nodiscard]] k::ProofTerm close(const k::Proposition& goal, k::ProofTerm under) && {
        for (Cut& made : cuts_ | std::views::reverse) {
            under = cut(made.proposition, goal, std::move(under), std::move(made.evidence));
        }
        return under;
    }

    [[nodiscard]] std::optional<k::ProofTerm> close(const k::Proposition& goal, std::optional<k::ProofTerm> under) && {
        return under ? std::optional{std::move(*this).close(goal, std::move(*under))} : std::nullopt;
    }

  private:
    struct Cut {
        k::Proposition proposition;
        k::ProofTerm evidence;
    };

    std::vector<k::Proposition> hypotheses_;
    std::vector<Cut> cuts_;
};

// `statement`, with `proof` its evidence, used at `arguments`, each premise it
// reaches discharged by a fact of `facts` stating it exactly.
inline std::optional<Known> exactly(const k::Proposition& statement, k::ProofTerm proof,
                                    std::span<const k::Term> arguments, std::span<const Known> facts) {
    k::Proposition current = statement;
    for (const k::Term& argument : arguments) {
        const auto* quantified = std::get_if<k::Forall>(&current.node);
        if (quantified == nullptr) {
            return std::nullopt;
        }
        k::Proposition body = k::instantiate(*quantified->body, argument);
        proof = k::ProofTerm::forall_elimination(current, std::move(proof), argument);
        current = std::move(body);
    }
    while (const auto* premise = std::get_if<k::Implies>(&current.node)) {
        const auto stated =
            std::ranges::find_if(facts, [&](const Known& fact) { return fact.proposition == *premise->premise; });
        if (stated == facts.end()) {
            return std::nullopt;
        }
        k::Proposition conclusion = *premise->conclusion;
        proof = k::ProofTerm::implication_elimination(current, std::move(proof), stated->evidence.proof());
        current = std::move(conclusion);
    }
    return Known{std::move(current), std::move(proof)};
}

// A caller may still be discharging a premise when another request
// replaces its cache entry. Retain the immutable lemma until then.
[[nodiscard]] std::shared_ptr<const Lemma> bounds_lemma(const k::IntType& type, std::uint16_t set);

} // namespace cppl::automation::detail::bit_bounds
