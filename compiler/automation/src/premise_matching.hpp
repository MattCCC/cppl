#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>
#include <type_traits>
#include <variant>
#include <vector>

namespace cppl::automation::premise_matching {
namespace k = kernel;

// A matcher is only a way to propose arguments to forall elimination. It
// never introduces a premise. The proof producer still instantiates the
// original proposition and the kernel checks the resulting evidence.
inline constexpr std::size_t kMaxQuantifiers = 3;
inline constexpr std::size_t kMaxTerms = 96;
inline constexpr std::size_t kMaxAttempts = 512;
inline constexpr std::size_t kMaxVisits = 4096;
inline constexpr std::size_t kMaxCandidates = 12;

struct Budget {
    std::size_t attempts = 0;
    std::size_t visits = 0;

    bool visit() {
        return visits++ < kMaxVisits;
    }
    bool attempt() {
        return attempts++ < kMaxAttempts && visits < kMaxVisits;
    }
};

// All terms below are borrowed from the original, immutable propositions.
// A pattern has `arity` surrounding universal binders that are absent from
// the target. An index in that prefix is an argument hole, whereas any index
// beyond it names an enclosing binder and must be shifted down by arity.
// The result is a term at the target's actual binder depth, never a term
// still mentioning an eliminated binder.
using Bindings = std::vector<const k::Term*>;

inline bool match(const k::Term& pattern, const k::Term& value, Bindings& bindings, Budget& budget) {
    if (!budget.visit()) {
        return false;
    }
    if (const auto* variable = std::get_if<k::Var>(&pattern.node)) {
        const std::uint32_t index = variable->index.value;
        if (index < bindings.size()) {
            auto*& found = bindings[index];
            if (found != nullptr) {
                return *found == value;
            }
            found = &value;
            return true;
        }
        const auto* actual = std::get_if<k::Var>(&value.node);
        return actual != nullptr && actual->index.value == index - bindings.size();
    }
    return std::visit(
        [&](const auto& expected) {
            using Node = std::decay_t<decltype(expected)>;
            const auto* actual = std::get_if<Node>(&value.node);
            if (actual == nullptr) {
                return false;
            }
            if constexpr (requires { expected.arguments; }) {
                if constexpr (std::is_same_v<Node, k::Call>) {
                    if (expected.callee != actual->callee)
                        return false;
                } else if constexpr (std::is_same_v<Node, k::Prim> || std::is_same_v<Node, k::FloatPrim>) {
                    if (expected.op != actual->op || expected.type != actual->type)
                        return false;
                } else if constexpr (std::is_same_v<Node, k::Projection>) {
                    if (expected.domain != actual->domain || expected.index != actual->index)
                        return false;
                } else if constexpr (std::is_same_v<Node, k::Element>) {
                    if (expected.domain != actual->domain)
                        return false;
                } else {
                    return false;
                }
                if (expected.arguments.size() != actual->arguments.size())
                    return false;
                for (std::size_t i = 0; i < expected.arguments.size(); ++i) {
                    if (!match(expected.arguments[i], actual->arguments[i], bindings, budget))
                        return false;
                }
                return true;
            } else {
                return expected == *actual;
            }
        },
        pattern.node);
}

inline void subterms(const k::Term& term, std::vector<const k::Term*>& found, Budget& budget) {
    if (found.size() >= kMaxTerms || !budget.visit())
        return;
    found.push_back(&term);
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (const auto& child : node.arguments)
                    subterms(child, found, budget);
            }
        },
        term.node);
}

// The binder prefix is opened by the caller. A deeper quantified proposition
// has a different index space, so we do not inspect it as if it were a leaf.
// In implications, prefer conclusions (the premise may be independently
// proved); conjunctions offer each side without inventing a new fact.
inline void equalities(const k::Proposition& p, std::vector<const k::Eq*>& found, Budget& budget) {
    if (found.size() >= kMaxTerms || !budget.visit())
        return;
    if (const auto* eq = std::get_if<k::Eq>(&p.node)) {
        found.push_back(eq);
    } else if (const auto* implication = std::get_if<k::Implies>(&p.node)) {
        equalities(*implication->conclusion, found, budget);
    } else if (const auto* both = std::get_if<k::And>(&p.node)) {
        equalities(*both->left, found, budget);
        equalities(*both->right, found, budget);
    } else if (const auto* either = std::get_if<k::Or>(&p.node)) {
        equalities(*either->left, found, budget);
        equalities(*either->right, found, budget);
    }
}

// Infer the first argument of a quantified premise by matching its conclusion
// against the desired proposition and the subterms it mentions. Multiple
// quantifiers are represented as separate holes; a repeated occurrence of a
// hole must agree throughout a match. Only the outermost argument is returned
// here, so the existing specialization loop performs each actual elimination.
inline std::vector<k::Term> candidates(const k::Context& context, std::span<const k::Type> scope,
                                       const k::Proposition& premise, const k::Proposition& goal,
                                       std::span<const k::Proposition> known = {}) {
    const k::Proposition* body = &premise;
    const auto* first = std::get_if<k::Forall>(&body->node);
    if (first == nullptr)
        return {};
    std::size_t arity = 0;
    for (std::size_t walked = 0;; ++walked) {
        if (walked == 32)
            return {};
        if (const auto* quantified = std::get_if<k::Forall>(&body->node)) {
            if (++arity > kMaxQuantifiers)
                return {};
            body = &*quantified->body;
        } else if (const auto* guard = std::get_if<k::Implies>(&body->node)) {
            body = &*guard->conclusion;
        } else {
            break;
        }
    }
    Budget budget;
    std::vector<const k::Eq*> patterns;
    std::vector<const k::Eq*> desired;
    equalities(*body, patterns, budget);
    equalities(goal, desired, budget);
    std::vector<k::Term> found;
    const auto offer = [&](const Bindings& bindings) {
        const auto* term = bindings.back();
        if (term == nullptr || found.size() >= kMaxCandidates || std::ranges::contains(found, *term))
            return;
        const auto type = k::type_of(context, scope, *term);
        if (type && *type == first->binder)
            found.push_back(*term);
    };
    // The strongest heuristic first: match both sides, in either orientation.
    for (const auto* pattern : patterns) {
        for (const auto* target : desired) {
            if (pattern->type != target->type)
                continue;
            for (const bool reverse : {false, true}) {
                if (found.size() >= kMaxCandidates || !budget.attempt())
                    return found;
                Bindings bindings(arity, nullptr);
                const auto& left = reverse ? target->rhs : target->lhs;
                const auto& right = reverse ? target->lhs : target->rhs;
                if (match(pattern->lhs, left, bindings, budget) && match(pattern->rhs, right, bindings, budget))
                    offer(bindings);
            }
        }
    }
    // A quantified equality may be useful for rewriting a subexpression of
    // the goal. Do not match a bare variable against every subexpression:
    // that loses all discrimination and consumes the entire search budget.
    std::vector<const k::Term*> terms;
    for (const auto* eq : desired) {
        subterms(eq->lhs, terms, budget);
        subterms(eq->rhs, terms, budget);
    }
    // Extensional transitivity or membership transfer often uses a middle
    // collection/key named only in a premise. Prefer goal terms, then offer
    // subterms of the actual facts at this binder depth. Never inspect a
    // nested binder as though its variable were in the ambient scope.
    std::vector<const k::Eq*> related;
    for (const auto& fact : known) {
        if (related.size() >= kMaxTerms || budget.visits >= kMaxVisits)
            break;
        equalities(fact, related, budget);
    }
    for (const auto* eq : related) {
        if (terms.size() >= kMaxTerms || budget.visits >= kMaxVisits)
            break;
        subterms(eq->lhs, terms, budget);
        subterms(eq->rhs, terms, budget);
    }
    for (const auto* pattern : patterns) {
        for (const auto* side : {&pattern->lhs, &pattern->rhs}) {
            if (std::holds_alternative<k::Var>(side->node))
                continue;
            for (const auto* term : terms) {
                if (!budget.attempt() || found.size() >= kMaxCandidates)
                    return found;
                Bindings bindings(arity, nullptr);
                if (match(*side, *term, bindings, budget))
                    offer(bindings);
            }
        }
    }
    return found;
}

} // namespace cppl::automation::premise_matching
