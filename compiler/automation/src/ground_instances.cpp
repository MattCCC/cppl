#include "arithmetic_prover.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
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

// FORALL-001, EQ-007. A pointwise equation may have a separate proof at
// one argument. Transport that proof only in the equal branch. The other
// branch owes the entire goal at the original index, including every guard.
std::optional<k::ProofTerm> Prover::by_known_point(const k::Proposition& goal) {
    const auto* eq = std::get_if<k::Eq>(&goal.node);
    const auto* read = eq ? std::get_if<k::Element>(&eq->lhs.node) : nullptr;
    if (!read || read->arguments.size() != 2 || splits_.cases >= kMaxCaseSplits)
        return std::nullopt;
    const auto& index = read->arguments[1];
    const k::Type type{k::kMathInteger};
    if (!reads_at(eq->rhs, index) || k::type_of(context_, binders_, index) != type)
        return std::nullopt;
    const auto motive = obligations::rewrite_context(goal, index);
    if (!motive)
        return std::nullopt;
    const auto known = facts();
    std::size_t visits = 0;
    for (const auto& fact : *known) {
        if (++visits > 128)
            break;
        const auto* same = std::get_if<k::Eq>(&fact.proposition.node);
        const auto* at = same ? std::get_if<k::Element>(&same->lhs.node) : nullptr;
        if (!at || at->arguments.size() != 2 || at->arguments[0] != read->arguments[0])
            continue;
        const auto& point = at->arguments[1];
        if (point == index || !can_instantiate(*motive, point) || k::instantiate(*motive, point) != fact.proposition)
            continue;
        const auto test = k::Term::primitive(k::PrimOp::Equal, k::kMathInteger, {index, point});
        const auto here = [&]() -> std::optional<k::ProofTerm> {
            auto proof = by_assumption(fact.proposition);
            if (!proof)
                return std::nullopt;
            return k::ProofTerm::equality_elimination(
                type, index, point, *motive, k::ProofTerm::hypothesis(k::HypothesisIndex{0}), std::move(*proof));
        };
        ++splits_.cases;
        return branches(goal, test, here, [&] { return by_ground_instances(goal, &index); });
    }
    return std::nullopt;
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

std::optional<k::ProofTerm> Prover::by_ground_instances(const k::Proposition& goal, const k::Term* cursor) {
    if (instance_rounds_ >= kMaxInstanceRounds || instance_searches_ >= kMaxInstanceSearches ||
        (!std::holds_alternative<k::Eq>(goal.node) && !std::holds_alternative<k::Falsity>(goal.node) &&
         !(observations_ && std::holds_alternative<k::Exists>(goal.node)))) {
        return std::nullopt;
    }
    std::vector<GroundInstance> instances;
    if (cursor) {
        // A recurrence only needs its instance at the current cursor.
        // Do not reopen every index occurring in those instances.
        const auto available = scope().available;
        for (std::size_t n = 0; n < available->size() && instances.size() < kMaxRoundInstances; ++n) {
            const auto& proposition = (*available)[n].proposition;
            const auto* all = std::get_if<k::Forall>(&proposition.node);
            if (!all || all->binder != k::Type{k::kMathInteger})
                continue;
            auto source = bounded_evidence_of(*available, n);
            if (!source)
                continue;
            auto instance = instance_of(proposition, std::move(*source), {*cursor});
            if (instance && states_equality(instance->proposition) && !by_assumption(instance->proposition))
                instances.push_back(std::move(*instance));
        }
    } else {
        instances = ground_instances(goal);
    }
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
        if (!cursor) {
            if (auto further = by_ground_instances(goal))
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

// SPEC: FORALL-001, EXISTS-001, EXISTS-002. The index of a read can witness
// that its value occurs in a collection. Check the entire existential
// body at that position, including all range and equality conditions.
std::optional<k::ProofTerm> Prover::by_observed_guard(const k::Term& condition) {
    const auto* predicate = std::get_if<k::Element>(&condition.node);
    if (!predicate || predicate->arguments.size() != 2)
        return std::nullopt;
    const auto& value = predicate->arguments[1];
    const auto* read = std::get_if<k::Element>(&value.node);
    if (!read || read->arguments.size() != 2)
        return std::nullopt;
    const auto& index = read->arguments[1];
    const auto value_type = k::type_of(context_, binders_, value);
    const auto index_type = k::type_of(context_, binders_, index);
    if (!value_type || !index_type)
        return std::nullopt;
    const auto expected = k::predicate(condition, true);
    const auto available = scope().available;
    std::size_t visits = 0;
    const auto apply = [&](const auto& self, const k::Proposition& p, k::ProofTerm evidence,
                           unsigned depth) -> std::optional<k::ProofTerm> {
        if (depth >= 12 || ++visits > 64)
            return std::nullopt;
        if (p == expected)
            return evidence;
        if (const auto* both = std::get_if<k::And>(&p.node)) {
            if (auto l = self(self, *both->left, k::ProofTerm::conjunction_elimination(p, evidence, false), depth + 1))
                return l;
            return self(self, *both->right, k::ProofTerm::conjunction_elimination(p, std::move(evidence), true),
                        depth + 1);
        }
        const auto* rule = std::get_if<k::Implies>(&p.node);
        if (!rule)
            return std::nullopt;
        const auto& guard = *rule->premise;
        std::optional<k::ProofTerm> premise;
        if (const auto* witness = std::get_if<k::Exists>(&guard.node)) {
            if (*index_type != witness->binder || !can_instantiate(*witness->body, index))
                return std::nullopt;
            auto body = discharged(k::instantiate(*witness->body, index));
            if (!body)
                return std::nullopt;
            premise = k::ProofTerm::existential_introduction(witness->binder, index, *witness->body, std::move(*body));
        } else {
            premise = discharged(guard);
        }
        if (!premise)
            return std::nullopt;
        auto used = k::ProofTerm::implication_elimination(p, std::move(evidence), std::move(*premise));
        return self(self, *rule->conclusion, std::move(used), depth + 1);
    };
    for (std::size_t n = 0; n < available->size() && visits < 64; ++n) {
        const auto& proposition = (*available)[n].proposition;
        const auto* all = std::get_if<k::Forall>(&proposition.node);
        if (!all || all->binder != *value_type || !can_instantiate(*all->body, value))
            continue;
        auto source = bounded_evidence_of(*available, n);
        if (!source)
            continue;
        auto proof = k::ProofTerm::forall_elimination(proposition, std::move(*source), value);
        if (auto result = apply(apply, k::instantiate(*all->body, value), std::move(proof), 0))
            return result;
    }
    return std::nullopt;
}

// SPEC: INDUCT-001, INDUCT-005, FORALL-001. Keep the end fixed
// and prove the requested observation at all positions through it.
std::optional<k::ProofTerm> Prover::prove_prefix(const k::Proposition& goal, const k::Term& end) {
    constexpr auto z = k::kMathInteger;
    const auto body = obligations::rewrite_context(goal, end);
    if (!body)
        return std::nullopt;
    const auto i = k::Term::variable(k::VarIndex{0});
    const auto le = [](const k::Term& x, const k::Term& y) {
        return k::predicate(k::Term::primitive(k::PrimOp::LessEqual, k::kMathInteger, {x, y}), true);
    };
    const auto motive = k::Proposition::implication(le(i, k::shift(end, 1)), *body);
    const auto guarded = k::Proposition::implication(le(k::Term::literal(z, 0), i), motive);
    const auto lemma = k::Proposition::for_all(k::Type{z}, guarded);
    auto base = prove(k::induction_base(z, motive));
    if (!base)
        return std::nullopt;
    // In the step, derive i <= end from i + 1 <= end before
    // applying the guarded induction hypothesis at i. The new
    // position is instantiated with capture-avoiding substitution.
    const auto successor = k::Term::primitive(k::PrimOp::AddWrap, z, {i, k::Term::literal(z, 1)});
    const auto next = k::instantiate(k::shift(*body, 1, 1), successor);
    binders_.push_back(k::Type{z});
    auto step = under_premise(le(k::Term::literal(z, 0), i), [&] {
        return under_premise(motive, [&] {
            return under_premise(le(successor, k::shift(end, 1)), [&]() -> std::optional<k::ProofTerm> {
                auto bound = by_arithmetic(le(i, k::shift(end, 1)));
                if (!bound)
                    return std::nullopt;
                auto hypothesis = k::ProofTerm::implication_elimination(
                    motive, k::ProofTerm::hypothesis(k::HypothesisIndex{1}), std::move(*bound));
                auto advanced = under_premise(*body, [&] {
                    if (auto closed = by_arithmetic(next))
                        return closed;
                    if (auto proof = by_ground_instances(next, &i))
                        return proof;
                    return prove(next);
                });
                if (!advanced)
                    return std::nullopt;
                return k::ProofTerm::implication_elimination(k::Proposition::implication(*body, next),
                                                             std::move(*advanced), std::move(hypothesis));
            });
        });
    });
    binders_.pop_back();
    if (step)
        step = k::ProofTerm::forall_introduction(k::Type{z}, std::move(*step));
    if (!step)
        return std::nullopt;
    auto induction = k::ProofTerm::unsigned_induction(k::Type{z}, std::move(*base), std::move(*step));
    auto result = instance_of(lemma, std::move(induction), {end});
    if (result && result->proposition == goal)
        return std::move(result->evidence);
    return std::nullopt;
}

} // namespace cppl::automation::detail
