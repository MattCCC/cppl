#include "arithmetic_prover.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "premise_matching.hpp"
#include "scope.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

// Instances of the quantified equalities in scope at the elements and calls the
// goal and the facts in scope name, all supposed at once by one checked cut, so
// that what follows from several of them together -- an equality read backwards,
// through a third value, or under a guard another one establishes -- closes by
// rewriting and arithmetic. This proposes instances and proves nothing: every
// one is the kernel's own elimination of a premise already in scope.
namespace cppl::automation::detail {

namespace {

// Instances one round supposes, the rounds one goal takes, and the rounds and
// the complete searches under what they supposed that one proof search spends.
constexpr std::size_t kMaxRoundInstances = 12;
constexpr std::size_t kMaxInstanceRounds = 3;
constexpr std::size_t kMaxInstanceSearches = 64;
constexpr std::size_t kMaxInstancedGoals = 2;

bool states_equality(const k::Proposition& proposition) {
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        return states_equality(*conjunction->left) || states_equality(*conjunction->right);
    }
    if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        return states_equality(*implication->conclusion);
    }
    return std::holds_alternative<k::Eq>(proposition.node);
}

bool reflexive(const k::Proposition& proposition) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    return equality != nullptr && equality->lhs == equality->rhs;
}

} // namespace

// Evidence for the guard of an instance from what is in scope and arithmetic, a
// conjunction side by side.
std::optional<k::ProofTerm> Prover::discharged(const k::Proposition& guard) const {
    if (auto assumed = by_assumption(guard)) {
        return assumed;
    }
    // SPEC: FORALL-001, PROOF-002. Introducing one side of the
    // instantiated guard requires evidence for that entire side.
    if (const auto* either = std::get_if<k::Or>(&guard.node)) {
        if (auto left = discharged(*either->left))
            return k::ProofTerm::disjunction_introduction(std::move(*left), false);
        if (auto right = discharged(*either->right))
            return k::ProofTerm::disjunction_introduction(std::move(*right), true);
        return std::nullopt;
    }
    const auto* conjunction = std::get_if<k::And>(&guard.node);
    if (conjunction == nullptr) {
        return by_arithmetic(guard);
    }
    auto left = discharged(*conjunction->left);
    auto right = left ? discharged(*conjunction->right) : std::nullopt;
    if (!right) {
        return std::nullopt;
    }
    return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
}

// `proposition`, which `evidence` proves, at `arguments`, the outermost binder's
// first, past each guard in scope or decided by arithmetic. One that is neither
// stays the premise of the instance.
std::optional<GroundInstance> Prover::instance_of(const k::Proposition& proposition, k::ProofTerm evidence,
                                                  const std::vector<k::Term>& arguments) {
    GroundInstance instance{proposition, std::move(evidence)};
    std::size_t used = 0;
    while (true) {
        if (const auto* universal = std::get_if<k::Forall>(&instance.proposition.node);
            universal != nullptr && used < arguments.size()) {
            if (!can_instantiate(*universal->body, arguments[used])) {
                return std::nullopt;
            }
            k::Proposition body = k::instantiate(*universal->body, arguments[used]);
            instance.evidence =
                k::ProofTerm::forall_elimination(instance.proposition, std::move(instance.evidence), arguments[used]);
            instance.proposition = std::move(body);
            ++used;
            continue;
        }
        const auto* implication = std::get_if<k::Implies>(&instance.proposition.node);
        if (implication == nullptr) {
            break;
        }
        auto premise = discharged(*implication->premise);
        if (!premise) {
            break;
        }
        k::Proposition conclusion = *implication->conclusion;
        instance.evidence = k::ProofTerm::implication_elimination(instance.proposition, std::move(instance.evidence),
                                                                  std::move(*premise));
        instance.proposition = std::move(conclusion);
    }
    // A quantified conclusion can be specialized in the next round.
    // A disjunction is cut whole so both cases remain obligations.
    const bool structured =
        used != 0 && (std::holds_alternative<k::Forall>(instance.proposition.node) ||
                      (observations_ && std::holds_alternative<k::Exists>(instance.proposition.node)) ||
                      std::holds_alternative<k::Or>(instance.proposition.node) ||
                      std::holds_alternative<k::Falsity>(instance.proposition.node));
    if (used != arguments.size() || (!structured && !states_equality(instance.proposition)) ||
        reflexive(instance.proposition)) {
        return std::nullopt;
    }
    return instance;
}

// The instances one round supposes: of each quantified premise at the terms the
// goal names before those the facts name, and each implication without a
// quantifier whose guard arithmetic now decides.
std::vector<GroundInstance> Prover::ground_instances(const k::Proposition& goal) {
    const ScopeFound found = scope();
    const Scope& available = *found.available;
    const auto quantified = [](const InScope& entry) {
        return std::holds_alternative<k::Forall>(entry.proposition.node);
    };
    std::vector<GroundInstance> instances;
    if (std::ranges::none_of(available, quantified)) {
        return instances;
    }
    premise_matching::Budget budget;
    std::vector<const k::Term*> terms;
    premise_matching::ground_terms(goal, terms, budget);
    for (const InScope& entry : available) {
        premise_matching::ground_terms(entry.proposition, terms, budget);
    }
    const auto offer = [&](std::optional<GroundInstance> instance) {
        if (instance && !by_assumption(instance->proposition) &&
            std::ranges::none_of(
                instances, [&](const GroundInstance& known) { return known.proposition == instance->proposition; })) {
            instances.push_back(std::move(*instance));
        }
    };
    for (std::size_t index = 0; index < available.size() && instances.size() < kMaxRoundInstances; ++index) {
        const k::Proposition& proposition = available[index].proposition;
        const bool universal = quantified(available[index]);
        if (!universal && (!std::holds_alternative<k::Implies>(proposition.node) || !states_equality(proposition))) {
            continue;
        }
        std::vector<std::vector<k::Term>> tuples;
        if (universal) {
            // SPEC: FORALL-001, PROOF-002. Search the terms already in scope
            // first. Extra boundary instances can displace an index supplied
            // by an existential premise. Keep them for the retry passes.
            // A contradiction has no free terms to match. The key that
            // refutes a universally quantified equality can instead be
            // a bound variable of the enclosing theorem.
            const auto* equation = std::get_if<k::Eq>(&goal.node);
            if (observations_ && (std::holds_alternative<k::Falsity>(goal.node) ||
                                  (equation && std::holds_alternative<k::Literal>(equation->lhs.node) &&
                                   std::holds_alternative<k::Literal>(equation->rhs.node)))) {
                const auto& type = std::get<k::Forall>(proposition.node).binder;
                for (std::size_t i = 0; i < binders_.size() && tuples.size() < premise_matching::kMaxTuples; ++i) {
                    if (type != binders_[binders_.size() - i - 1])
                        continue;
                    tuples.push_back({k::Term::variable(k::VarIndex{static_cast<std::uint32_t>(i)})});
                }
            } else {
                tuples = premise_matching::argument_tuples(context_, binders_, proposition, terms,
                                                           rewriting_ || decided_first_);
            }
            // SPEC: FORALL-001, EXISTS-003. The witness itself can be
            // hidden under a binder. Instantiate the premise at the
            // current variable and at keys in scope. Only elimination
            // with all guards established can supply an existential.
            if (observations_ && std::holds_alternative<k::Exists>(goal.node)) {
                const auto& type = std::get<k::Forall>(proposition.node).binder;
                if (!binders_.empty() && type == binders_.back() && tuples.size() < premise_matching::kMaxTuples)
                    tuples.push_back({k::Term::variable(k::VarIndex{0})});
                for (const auto& fact : *found.facts) {
                    if (tuples.size() >= premise_matching::kMaxTuples)
                        break;
                    const auto* eq = std::get_if<k::Eq>(&fact.proposition.node);
                    const auto* read = eq ? std::get_if<k::Element>(&eq->lhs.node) : nullptr;
                    if (read && read->arguments.size() == 2 &&
                        k::type_of(context_, binders_, read->arguments[1]) == type)
                        tuples.push_back({read->arguments[1]});
                }
            }
            // Zero is also a candidate for bounded integer quantifiers.
            // Its membership in the range still needs a proof.
            if (observations_ && rewriting_ && !decided_first_ && tuples.size() < premise_matching::kMaxTuples &&
                std::get<k::Forall>(proposition.node).binder == k::Type{k::kMathInteger}) {
                const std::vector<k::Term> origin{k::Term::literal(k::kMathInteger, 0)};
                if (!std::ranges::contains(tuples, origin))
                    tuples.push_back(origin);
            }
        } else {
            tuples.emplace_back();
        }
        for (const std::vector<k::Term>& arguments : tuples) {
            if (instances.size() >= kMaxRoundInstances) {
                break;
            }
            auto evidence = bounded_evidence_of(available, index);
            if (!evidence) {
                break;
            }
            auto instance = instance_of(proposition, std::move(*evidence), arguments);
            if (universal || (instance && instance->proposition != proposition)) {
                offer(std::move(instance));
            }
        }
    }
    return instances;
}

std::optional<k::ProofTerm> Prover::by_ground_instances(const k::Proposition& goal) {
    if (instance_rounds_ >= kMaxInstanceRounds || instance_searches_ >= kMaxInstanceSearches ||
        (!std::holds_alternative<k::Eq>(goal.node) && !std::holds_alternative<k::Falsity>(goal.node) &&
         !(observations_ && std::holds_alternative<k::Exists>(goal.node)))) {
        return std::nullopt;
    }
    std::vector<GroundInstance> instances = ground_instances(goal);
    if (instances.empty()) {
        return std::nullopt;
    }
    ++instance_searches_;
    GroundInstance supposed = std::move(instances.back());
    instances.pop_back();
    while (!instances.empty()) {
        GroundInstance next = std::move(instances.back());
        instances.pop_back();
        supposed.evidence =
            k::ProofTerm::conjunction_introduction(std::move(next.evidence), std::move(supposed.evidence));
        supposed.proposition =
            k::Proposition::conjunction(std::move(next.proposition), std::move(supposed.proposition));
    }
    ++instance_rounds_;
    auto body = under_premise(supposed.proposition, [&]() -> std::optional<k::ProofTerm> {
        if (auto assumed = by_assumption(goal)) {
            return assumed;
        }
        if (auto closed = by_arithmetic(goal)) {
            return closed;
        }
        if (auto rewritten = rewrite_then_close(goal)) {
            return rewritten;
        }
        if (auto further = by_ground_instances(goal)) {
            return further;
        }
        if (instanced_goals_ >= kMaxInstancedGoals) {
            return std::nullopt;
        }
        // What is left may need cases, on a selection or a boolean operator.
        ++instanced_goals_;
        const auto rounds = std::exchange(instance_rounds_, kMaxInstanceRounds);
        const auto budget = std::tuple{splits_,           selection_splits_,    implied_premises_,
                                       witness_attempts_, quantified_attempts_, existential_attempts_,
                                       product_splits_,   operand_branches_,    substitution_nodes_left_,
                                       boolean_budget_};
        auto searched = prove(goal);
        // SPEC: FORALL-001, PROOF-002. Successful branches keep their
        // own checked instances. Reserve the failed-search budget for
        // the next branch, which may have different guards. The global
        // instance and proof search limits are still charged.
        if (observations_ && searched)
            --instanced_goals_;
        instance_rounds_ = rounds;
        // A failed search gives back what it spent, so the strategies after
        // this one search within the same bounds as without it.
        if (!searched) {
            std::tie(splits_, selection_splits_, implied_premises_, witness_attempts_, quantified_attempts_,
                     existential_attempts_, product_splits_, operand_branches_, substitution_nodes_left_,
                     boolean_budget_) = budget;
        }
        return searched;
    });
    --instance_rounds_;
    if (!body) {
        return std::nullopt;
    }
    return k::ProofTerm::implication_elimination(k::Proposition::implication(supposed.proposition, goal),
                                                 std::move(*body), std::move(supposed.evidence));
}

} // namespace cppl::automation::detail
