#include "arithmetic_prover.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "scope.hpp"

#include <algorithm>
#include <optional>
#include <utility>
#include <variant>

namespace cppl::automation::detail {
namespace {

// Whether `proposition` states that what it supposes cannot hold, as `!P` is
// stated: an implication concluding False or that two literals are equal.
bool refutes(const k::Proposition& proposition) {
    const auto* implication = std::get_if<k::Implies>(&proposition.node);
    if (implication == nullptr) {
        return false;
    }
    const k::Proposition* conclusion = &*implication->conclusion;
    while (const auto* further = std::get_if<k::Implies>(&conclusion->node)) {
        conclusion = &*further->conclusion;
    }
    if (std::holds_alternative<k::Falsity>(conclusion->node)) {
        return true;
    }
    const auto* equality = std::get_if<k::Eq>(&conclusion->node);
    const auto* left = equality != nullptr ? std::get_if<k::Literal>(&equality->lhs.node) : nullptr;
    const auto* right = equality != nullptr ? std::get_if<k::Literal>(&equality->rhs.node) : nullptr;
    return left != nullptr && right != nullptr && left->value != right->value;
}

} // namespace

// Evidence for an equality by cases on whether it holds, where a premise
// states that something cannot be: `x < y` from `x <= y` and `!Eq<T>(x, y)`.
// The case where the goal fails is closed by False, which that premise
// concludes once what it refutes is proven there.
std::optional<k::ProofTerm> Prover::by_refuted_premise(const k::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return std::nullopt;
    }
    const ScopeFound found = scope();
    if (std::ranges::none_of(*found.available, [&](const InScope& entry) {
            return refutes(entry.proposition) && !std::ranges::contains(implying_, entry.proposition);
        })) {
        return std::nullopt;
    }
    const k::Type boolean{k::kBoolean};
    const auto* value = std::get_if<k::Literal>(&equality->rhs.node);
    const bool states_truth = equality->type == boolean && value != nullptr;
    if (states_truth && std::holds_alternative<k::Literal>(equality->lhs.node)) {
        return std::nullopt;
    }
    const bool holds = !states_truth || value->value == 1;
    const k::Term condition = states_truth ? equality->lhs
                                           : k::Term::primitive(k::PrimOp::Equal, equality->type.integer_type(),
                                                                {equality->lhs, equality->rhs});
    const k::Proposition fails = k::predicate(condition, !holds);
    if (by_assumption(fails) || ++implied_premises_ > kMaxImpliedPremises) {
        return std::nullopt;
    }
    auto failing = under_premise(fails, [&]() -> std::optional<k::ProofTerm> {
        auto contradiction = prove(k::Proposition::falsity());
        if (!contradiction) {
            return std::nullopt;
        }
        return k::ProofTerm::falsity_elimination(std::move(*contradiction));
    });
    if (!failing) {
        return std::nullopt;
    }
    auto holding = under_premise(k::predicate(condition, holds), [&] {
        auto stated = by_assumption(goal);
        return stated ? stated : by_arithmetic(goal);
    });
    if (!holding) {
        return std::nullopt;
    }
    return k::ProofTerm::conditional_elimination(
        boolean, condition, k::Term::literal(k::kBoolean, 1), k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),
        std::move(holds ? *holding : *failing), std::move(holds ? *failing : *holding));
}

} // namespace cppl::automation::detail
