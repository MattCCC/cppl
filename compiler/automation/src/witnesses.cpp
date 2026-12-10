#include "witnesses.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

bool mentions(const k::Term& term, std::uint32_t index) {
    if (const auto* variable = std::get_if<k::Var>(&term.node))
        return variable->index.value == index;
    return std::visit(
        [index](const auto& node) {
            if constexpr (requires { node.arguments; })
                return std::ranges::any_of(node.arguments,
                                           [index](const k::Term& argument) { return mentions(argument, index); });
            return false;
        },
        term.node);
}

void subterms(const k::Term& term, std::vector<k::Term>& found) {
    found.push_back(term);
    std::visit(
        [&found](const auto& node) {
            if constexpr (requires { node.arguments; })
                for (const k::Term& argument : node.arguments)
                    subterms(argument, found);
        },
        term.node);
}

// The terms of the equalities a proposition states outside any binder of its
// own. A term under a nested quantifier is stated at another depth, so it is
// left alone rather than restated.
void stated_terms(const k::Proposition& proposition, std::vector<k::Term>& found) {
    if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        subterms(equality->lhs, found);
        subterms(equality->rhs, found);
    } else if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        stated_terms(*implication->premise, found);
        stated_terms(*implication->conclusion, found);
    } else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        stated_terms(*conjunction->left, found);
        stated_terms(*conjunction->right, found);
    } else if (const auto* disjunction = std::get_if<k::Or>(&proposition.node)) {
        stated_terms(*disjunction->left, found);
        stated_terms(*disjunction->right, found);
    }
}

// The value an equality of the body fixes for the bound variable, where one
// side is the variable offset by a term that does not mention it: `v + c == t`
// gives `t - c`, `v - c == t` gives `t + c`. Each such value is stated under
// the binder still; the caller removes the binder.
void solved_terms(const k::Proposition& proposition, std::vector<k::Term>& found) {
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        solved_terms(*conjunction->left, found);
        solved_terms(*conjunction->right, found);
        return;
    }
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer())
        return;
    const k::Term* sides[] = {&equality->lhs, &equality->rhs};
    for (std::size_t side = 0; side < 2; ++side) {
        const k::Term& other = *sides[1 - side];
        const auto* offset = std::get_if<k::Prim>(&sides[side]->node);
        if (offset == nullptr || offset->arguments.size() != 2 || mentions(other, 0))
            continue;
        const bool sum = offset->op == k::PrimOp::AddWrap;
        if (!sum && offset->op != k::PrimOp::SubWrap)
            continue;
        for (std::size_t at = 0; at < (sum ? 2u : 1u); ++at) {
            const k::Term& variable = offset->arguments[at];
            const k::Term& amount = offset->arguments[1 - at];
            if (variable == k::Term::variable(k::VarIndex{0}) && !mentions(amount, 0))
                found.push_back(
                    k::Term::primitive(sum ? k::PrimOp::SubWrap : k::PrimOp::AddWrap, offset->type, {other, amount}));
        }
    }
}

} // namespace

std::vector<k::Term> witness_candidates(const k::Context& context, const std::vector<k::Type>& scope,
                                        const k::Exists& goal, const std::vector<k::Proposition>& premises) {
    std::vector<k::Term> stated;
    // The body is stated under the goal's own binder. A term there that does
    // not mention it names a value at this depth once that binder is removed,
    // which instantiating the absent variable does.
    std::vector<k::Term> inner;
    solved_terms(*goal.body, inner);
    stated_terms(*goal.body, inner);
    for (const k::Term& term : inner) {
        if (!mentions(term, 0))
            stated.push_back(k::instantiate(term, k::Term::variable(k::VarIndex{0})));
    }
    for (const k::Proposition& premise : premises)
        stated_terms(premise, stated);
    for (std::size_t index = 0; index < scope.size(); ++index)
        stated.push_back(k::Term::variable(k::VarIndex{static_cast<std::uint32_t>(index)}));
    if (goal.binder.is_integer()) {
        const k::IntType& type = goal.binder.integer_type();
        stated.push_back(k::Term::literal(type, 0));
        stated.push_back(k::Term::literal(type, 1));
        if (type.signedness == k::Signedness::Signed)
            stated.push_back(k::Term::literal(type, -1));
        stated.push_back(k::Term::literal(type, k::maximum_value(type)));
        stated.push_back(k::Term::literal(type, k::minimum_value(type)));
    }

    std::vector<k::Term> candidates;
    for (k::Term& term : stated) {
        if (candidates.size() == kMaxWitnessCandidates)
            break;
        if (std::ranges::contains(candidates, term))
            continue;
        const auto type = k::type_of(context, scope, term);
        if (type && *type == goal.binder)
            candidates.push_back(std::move(term));
    }
    return candidates;
}

void existentials_of(const k::Proposition& proposition, k::ProofTerm evidence,
                     std::vector<std::pair<k::Proposition, k::ProofTerm>>& found) {
    if (std::holds_alternative<k::Exists>(proposition.node)) {
        found.emplace_back(proposition, std::move(evidence));
    } else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        existentials_of(*conjunction->left, k::ProofTerm::conjunction_elimination(proposition, evidence, false), found);
        existentials_of(*conjunction->right,
                        k::ProofTerm::conjunction_elimination(proposition, std::move(evidence), true), found);
    }
}

} // namespace cppl::automation
