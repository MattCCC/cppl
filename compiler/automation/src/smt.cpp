// SPEC: EQ-009 EQ-010 EQ-011 PROOF-002. Search the Boolean structure of
// integer constraints. Only the reconstructed proof leaves automation.
#include "arithmetic.hpp"
#include "arithmetic_prover.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "decidable_sides.hpp"
#include "evidence_size.hpp"
#include "refuter.hpp"
#include "scope.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {
namespace detail {
namespace {

using Proof = k::ProofTerm;
using Formula = k::Proposition;

// An inactive guard can be ignored in this branch. It never establishes a
// negation. An open guard suggests a decision only on a typed Boolean term.
struct Inactive {};
struct Open {
    std::optional<k::Term> decision;
};
using State = std::variant<Proof, Inactive, Open>;

// One DPLL(T) trail. Scope carries the derivations of propagated literals,
// including conjunction projections and implications fired by exact facts.
// Arithmetic sees only the integer atoms, in that same order.
class Trail {
  public:
    Trail(Refuter& refuter, std::span<const k::Type> binders, const Scope& scope, std::size_t& queries,
          EvidenceBudget& budget)
        : refuter_(refuter),
          binders_(binders),
          scope_(scope),
          queries_(queries),
          budget_(budget) {
        for (std::size_t i = 0; i < scope.size(); ++i) {
            const auto* atom = std::get_if<k::Eq>(&scope[i].proposition.node);
            if (atom && atom->type.is_integer()) {
                atoms_.push_back(scope[i].proposition);
                positions_.push_back(i);
            }
        }
    }

    bool contains(const Formula& formula) const {
        return std::ranges::contains(scope_, formula, &InScope::proposition);
    }

    std::optional<Proof> evidence(std::size_t index) const {
        auto proof = bounded_evidence_of(scope_, index);
        if (!proof || !budget_.take(evidence_size(*proof, kMaxStepEvidence + 1)))
            return std::nullopt;
        return proof;
    }

    // Reconstruct just the facts used in the conflict. A failed theory
    // query supplies no information about the opposite polarity.
    std::optional<Proof> establish(const Formula& formula) const {
        const auto known = std::ranges::find(scope_, formula, &InScope::proposition);
        if (known != scope_.end())
            return evidence(static_cast<std::size_t>(known - scope_.begin()));
        if (queries_ == 0 || refuter_.given_up())
            return std::nullopt;
        --queries_;
        auto step = refuter_.step(binders_, atoms_, formula);
        if (!step)
            return std::nullopt;
        std::vector<k::ArithmeticFact> facts;
        for (const auto i : step->facts) {
            if (i >= positions_.size() || !budget_.take(proposition_size(atoms_[i], kMaxStepEvidence + 1)))
                return std::nullopt;
            auto proof = evidence(positions_[i]);
            if (!proof)
                return std::nullopt;
            facts.push_back({atoms_[i], k::Box<Proof>{std::move(*proof)}});
        }
        return Proof::linear_arithmetic(std::move(facts), std::move(step->certificate));
    }

    // Short-circuit the Boolean skeleton without distributing it into
    // clauses. Both children of a conjunction and one child of a
    // disjunction must have actual evidence to propagate the guard.
    State evaluate(const Formula& formula, unsigned depth = 0) const {
        if (depth >= 64)
            return Open{};
        if (const auto* both = std::get_if<k::And>(&formula.node)) {
            auto left = evaluate(*both->left, depth + 1);
            if (!std::holds_alternative<Proof>(left))
                return left;
            auto right = evaluate(*both->right, depth + 1);
            if (!std::holds_alternative<Proof>(right))
                return right;
            return Proof::conjunction_introduction(std::get<Proof>(std::move(left)), std::get<Proof>(std::move(right)));
        }
        if (const auto* either = std::get_if<k::Or>(&formula.node)) {
            auto left = evaluate(*either->left, depth + 1);
            if (auto* proof = std::get_if<Proof>(&left))
                return Proof::disjunction_introduction(std::move(*proof), false);
            auto right = evaluate(*either->right, depth + 1);
            if (auto* proof = std::get_if<Proof>(&right))
                return Proof::disjunction_introduction(std::move(*proof), true);
            if (const auto* choice = std::get_if<Open>(&left); choice && choice->decision)
                return left;
            return right;
        }
        if (std::holds_alternative<k::Falsity>(formula.node))
            return Inactive{};
        auto condition = decide(formula);
        if (!condition)
            return Open{};
        if (auto proof = establish(formula))
            return std::move(*proof);
        if (contains(k::predicate(*condition, false)))
            return Inactive{};
        // The comparison may already have been split in its canonical
        // predicate form. If translation could not bridge those forms,
        // splitting it again would only repeat the same problem.
        if (contains(k::predicate(*condition, true)))
            return Open{};
        return Open{std::move(condition)};
    }

  private:
    Refuter& refuter_;
    std::span<const k::Type> binders_;
    const Scope& scope_;
    std::size_t& queries_;
    EvidenceBudget& budget_;
    std::vector<Formula> atoms_;
    std::vector<std::size_t> positions_;
};

} // namespace

std::optional<k::ProofTerm> Prover::by_smt(const k::Proposition& goal, unsigned depth) {
    if (!smt_ || depth >= 48 || smt_->branches == 0 || refuter_.given_up())
        return std::nullopt;
    auto& budget = *smt_;
    --budget.branches;
    // Keep the scope alive while child branches replace the prover's
    // cached scope. Each child introduces exactly one local hypothesis.
    const auto available = scope().available;
    for (const auto& entry : *available) {
        if (!budget.evidence.take(proposition_size(entry.proposition, kMaxStepEvidence + 1)))
            return std::nullopt;
    }
    const Trail trail(refuter_, binders_, *available, budget.queries, budget.evidence);
    if (auto closed = trail.evaluate(goal); std::holds_alternative<Proof>(closed))
        return std::get<Proof>(std::move(closed));
    if (auto conflict = trail.establish(Formula::falsity()))
        return Proof::falsity_elimination(std::move(*conflict));
    const auto branch = [&](const Formula& assumption) {
        return under_premise(assumption, [&] { return by_smt(goal, depth + 1); });
    };

    std::optional<k::Term> decision;
    std::optional<std::size_t> disjunction;
    for (std::size_t i = 0; i < available->size(); ++i) {
        const auto& formula = (*available)[i].proposition;
        if (const auto* either = std::get_if<k::Or>(&formula.node)) {
            if (!disjunction && !trail.contains(*either->left) && !trail.contains(*either->right))
                disjunction = i;
            continue;
        }
        const auto* rule = std::get_if<k::Implies>(&formula.node);
        if (!rule || trail.contains(*rule->conclusion))
            continue;
        auto guard = trail.evaluate(*rule->premise);
        if (auto* established = std::get_if<Proof>(&guard)) {
            // Theory propagation is a cut. Prove the antecedent in the
            // parent, before making the consequent available to the child.
            auto source = trail.evidence(i);
            if (!source)
                return std::nullopt;
            auto body = branch(*rule->conclusion);
            if (!body)
                return std::nullopt;
            auto fact = Proof::implication_elimination(formula, std::move(*source), std::move(*established));
            return Proof::implication_elimination(Formula::implication(*rule->conclusion, goal), std::move(*body),
                                                  std::move(fact));
        }
        if (auto* open = std::get_if<Open>(&guard); open && !decision)
            decision = std::move(open->decision);
    }

    // An asserted disjunction supplies its own exhaustive cases. Otherwise
    // split a guard atom by conditional elimination. Never split the goal
    // itself to posit a classical principle.
    if (disjunction) {
        const auto& formula = (*available)[*disjunction].proposition;
        const auto& either = std::get<k::Or>(formula.node);
        auto source = trail.evidence(*disjunction);
        auto left = source ? branch(*either.left) : std::nullopt;
        auto right = left ? branch(*either.right) : std::nullopt;
        if (!right)
            return std::nullopt;
        return Proof::disjunction_elimination(formula, std::move(*source), std::move(*left), std::move(*right));
    }
    if (!decision)
        return std::nullopt;
    auto yes = branch(k::predicate(*decision, true));
    auto no = yes ? branch(k::predicate(*decision, false)) : std::nullopt;
    if (!no)
        return std::nullopt;
    return Proof::conditional_elimination(k::Type{k::kBoolean}, std::move(*decision), k::Term::literal(k::kBoolean, 1),
                                          k::Term::literal(k::kBoolean, 0), k::shift(goal, 1), std::move(*yes),
                                          std::move(*no));
}

std::optional<k::ProofTerm> Prover::solve_smt(const k::Proposition& goal) {
    constexpr std::size_t max_nodes = 1024;
    if (refuter_.given_up() || proposition_size(goal, max_nodes + 1) > max_nodes)
        return std::nullopt;
    smt_.emplace();
    auto proof = prove(goal);
    if (!proof || refuter_.given_up() || evidence_size(*proof, kMaxKeptEvidence + 1) > kMaxKeptEvidence)
        return std::nullopt;
    return proof;
}

} // namespace detail

std::optional<kernel::ProofTerm> smt_evidence(Refuter& refuter, const kernel::Proposition& goal) {
    return detail::Prover(refuter, false, false).solve_smt(goal);
}

} // namespace cppl::automation
