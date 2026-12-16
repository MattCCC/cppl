#include "float_lemmas.hpp"

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "evidence_size.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace k = kernel;

namespace {

// The rows one search instantiates. A cost threshold of the search, not a
// statement about floating values.
constexpr std::size_t kMaxRowUses = 512;

// The premises formal equalities restate, and the nodes one may hold where each
// is at most that of its premise times that of the equality. Cost thresholds.
constexpr std::size_t kMaxRestated = 64;
constexpr std::size_t kMaxRestatedNodes = std::size_t{1} << 13U;

void offer(const k::Proposition& proposition, k::ProofTerm evidence, FloatPremises& available) {
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        offer(*conjunction->left, k::ProofTerm::conjunction_elimination(proposition, evidence, false), available);
        offer(*conjunction->right, k::ProofTerm::conjunction_elimination(proposition, evidence, true), available);
    }
    available.emplace_back(proposition, std::move(evidence));
}

// `test == value`, where `relation` states a truth value and a comparison or a
// classification `test` equal and `stated` that truth value equal to the literal
// `value`: what a call returned, related to floating values by its contract and
// known on a path. `reversed` where `relation` states `test` first.
std::pair<k::Proposition, k::ProofTerm> valued(const k::Eq& relation, const k::ProofTerm& related, bool reversed,
                                               const k::Term& value, const k::ProofTerm& stated) {
    const k::Type boolean{k::kBoolean};
    const k::Term hole = k::Term::variable(k::VarIndex{0});
    const k::Term& named = reversed ? relation.rhs : relation.lhs;
    const k::Term& test = reversed ? relation.lhs : relation.rhs;
    k::ProofTerm equal =
        reversed ? related
                 : k::ProofTerm::equality_elimination(boolean, named, test,
                                                      k::Proposition::equality(boolean, k::shift(test, 1), hole),
                                                      related, k::ProofTerm::reflexivity());
    return {k::Proposition::equality(boolean, test, value),
            k::ProofTerm::equality_elimination(boolean, test, named, k::Proposition::equality(boolean, hole, value),
                                               std::move(equal), stated)};
}

void relate(FloatPremises& available) {
    const k::Type boolean{k::kBoolean};
    FloatPremises derived;
    for (const auto& [relating, related] : available) {
        const auto* relation = std::get_if<k::Eq>(&relating.node);
        if (relation == nullptr || !(relation->type == boolean)) {
            continue;
        }
        for (const bool reversed : {false, true}) {
            const k::Term& named = reversed ? relation->rhs : relation->lhs;
            const k::Term& test = reversed ? relation->lhs : relation->rhs;
            if (!is_float_test(test) || std::holds_alternative<k::Literal>(named.node)) {
                continue;
            }
            for (const auto& [valuing, stated] : available) {
                const auto* value = std::get_if<k::Eq>(&valuing.node);
                if (value != nullptr && value->type == boolean && value->lhs == named &&
                    std::holds_alternative<k::Literal>(value->rhs.node)) {
                    derived.push_back(valued(*relation, related, reversed, value->rhs, stated));
                }
            }
        }
    }
    available.insert(available.end(), derived.begin(), derived.end());
}

// What each comparison or classification in scope states of `b` where a premise
// states `Eq(float(F), a, b)`, the identity of two values: the goal is rewritten
// the same way, from `a` to `b` (arithmetic_rewriting.cpp).
void restate(FloatPremises& available) {
    const std::size_t given = available.size();
    for (std::size_t index = 0; index < given; ++index) {
        const auto* equality = std::get_if<k::Eq>(&available[index].first.node);
        if (equality == nullptr || !equality->type.is_float() || equality->lhs == equality->rhs) {
            continue;
        }
        // Copied, as `available` grows below.
        const k::Eq same = *equality;
        const std::size_t size = proposition_size(available[index].first, kMaxRestatedNodes);
        const k::ProofTerm reversed = k::ProofTerm::equality_elimination(
            same.type, same.lhs, same.rhs,
            k::Proposition::equality(same.type, k::shift(same.rhs, 1), k::Term::variable(k::VarIndex{0})),
            available[index].second, k::ProofTerm::reflexivity());
        for (std::size_t at = 0, count = available.size(); at < count; ++at) {
            const auto* stated = std::get_if<k::Eq>(&available[at].first.node);
            if (available.size() >= given + kMaxRestated) {
                return;
            }
            if (stated == nullptr || !(stated->type == k::Type{k::kBoolean}) ||
                proposition_size(available[at].first, kMaxRestatedNodes) > kMaxRestatedNodes / size) {
                continue;
            }
            const std::optional<k::Proposition> motive = obligations::rewrite_context(available[at].first, same.lhs);
            if (!motive) {
                continue;
            }
            k::Proposition restated = k::instantiate(*motive, same.rhs);
            if (std::ranges::any_of(available, [&](const auto& known) { return known.first == restated; })) {
                continue;
            }
            k::ProofTerm evidence = k::ProofTerm::equality_elimination(same.type, same.rhs, same.lhs, *motive, reversed,
                                                                       available[at].second);
            available.emplace_back(std::move(restated), std::move(evidence));
        }
    }
}

} // namespace

FloatPremises float_premises(const std::vector<k::Proposition>& premises) {
    FloatPremises available;
    for (std::size_t index = 0; index < premises.size(); ++index) {
        offer(premises[index],
              k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises.size() - 1 - index)}),
              available);
    }
    relate(available);
    restate(available);
    return available;
}

k::Term truth(bool value) {
    return k::Term::literal(k::kBoolean, value ? 1 : 0);
}

k::Proposition is_true(k::Term term) {
    return k::Proposition::equality(k::Type{k::kBoolean}, std::move(term), truth(true));
}

k::Proposition is_false(k::Term term) {
    return k::Proposition::equality(k::Type{k::kBoolean}, std::move(term), truth(false));
}

k::Term float_operation(k::FloatOp op, const k::Type& type, k::Term operand) {
    return k::Term::float_primitive(op, type, {std::move(operand)});
}

k::Term float_operation(k::FloatOp op, const k::Type& type, k::Term lhs, k::Term rhs) {
    return k::Term::float_primitive(op, type, {std::move(lhs), std::move(rhs)});
}

bool closed_float(const k::Term& term) {
    if (std::holds_alternative<k::FloatLiteral>(term.node)) {
        return true;
    }
    const auto* operation = std::get_if<k::FloatPrim>(&term.node);
    return operation != nullptr && operation->type.is_float() &&
           std::ranges::all_of(operation->arguments, closed_float);
}

bool is_float_test(const k::Term& term) {
    const auto* operation = std::get_if<k::FloatPrim>(&term.node);
    if (operation == nullptr || !operation->type.is_float()) {
        return false;
    }
    switch (operation->op) {
        case k::FloatOp::IsFinite:
        case k::FloatOp::IsInf:
        case k::FloatOp::IsNan:
            return operation->arguments.size() == 1;
        case k::FloatOp::FLt:
        case k::FloatOp::FLe:
        case k::FloatOp::FEq:
            return operation->arguments.size() == 2;
        default:
            return false;
    }
}

const k::FloatPrim* stated_float_order(const k::Proposition& proposition) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || equality->rhs != truth(true)) {
        return nullptr;
    }
    const auto* operation = std::get_if<k::FloatPrim>(&equality->lhs.node);
    if (operation == nullptr || (operation->op != k::FloatOp::FLt && operation->op != k::FloatOp::FLe) ||
        operation->arguments.size() != 2) {
        return nullptr;
    }
    return operation;
}

bool FloatLemmas::holds(const k::Proposition& proposition) const {
    return k::check(context_, proposition, k::ProofTerm::reflexivity(), k::CoreLimits{}).has_value();
}

bool FloatLemmas::holds_le(const k::Term& lhs, const k::Term& rhs, const k::Type& type) const {
    return holds(is_true(float_operation(k::FloatOp::FLe, type, lhs, rhs)));
}

bool FloatLemmas::holds_lt(const k::Term& lhs, const k::Term& rhs, const k::Type& type) const {
    return holds(is_true(float_operation(k::FloatOp::FLt, type, lhs, rhs)));
}

bool FloatLemmas::spent() const {
    return uses_ >= kMaxRowUses;
}

std::optional<k::ProofTerm> FloatLemmas::apply(std::uint32_t row, const k::Type& type,
                                               const std::vector<k::Term>& arguments,
                                               std::vector<k::ProofTerm> premises, std::optional<k::IntType> source) {
    if (++uses_ > kMaxRowUses) {
        return std::nullopt;
    }
    std::vector<k::Type> types{type};
    if (source) {
        types.emplace_back(*source);
    }
    std::optional<k::Proposition> current = k::float_row(row, types);
    if (!current.has_value()) {
        return std::nullopt;
    }
    k::ProofTerm proof = k::ProofTerm::float_fact(row, std::move(types));
    for (const k::Term& argument : arguments) {
        const auto* quantified = std::get_if<k::Forall>(&current->node);
        if (quantified == nullptr) {
            return std::nullopt;
        }
        k::Proposition body = k::instantiate(*quantified->body, argument);
        proof = k::ProofTerm::forall_elimination(*current, std::move(proof), argument);
        current = std::move(body);
    }
    for (k::ProofTerm& premise : premises) {
        const auto* implication = std::get_if<k::Implies>(&current->node);
        if (implication == nullptr) {
            return std::nullopt;
        }
        k::Proposition conclusion = *implication->conclusion;
        proof = k::ProofTerm::implication_elimination(*current, std::move(proof), std::move(premise));
        current = std::move(conclusion);
    }
    if (!std::holds_alternative<k::Eq>(current->node) && !std::holds_alternative<k::Or>(current->node)) {
        return std::nullopt;
    }
    return proof;
}

} // namespace cppl::automation
