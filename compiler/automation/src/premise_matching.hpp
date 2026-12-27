#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/conversion.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <ranges>
#include <span>
#include <type_traits>
#include <utility>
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

inline constexpr std::size_t kMaxTriggers = 8;
inline constexpr std::size_t kMaxTuples = 8;

// An element of a collection or an array, or a call: what a quantified fact is
// instantiated at, as arithmetic on it is not.
inline bool is_application(const k::Term& term) {
    return std::holds_alternative<k::Element>(term.node) || std::holds_alternative<k::Call>(term.node);
}

// Whether `term` names one of the `arity` innermost variables.
inline bool names_quantified(const k::Term& term, std::size_t arity, Budget& budget) {
    if (!budget.visit())
        return false;
    if (const auto* variable = std::get_if<k::Var>(&term.node))
        return variable->index.value < arity;
    return std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                return std::ranges::any_of(
                    node.arguments, [&](const k::Term& child) { return names_quantified(child, arity, budget); });
            } else {
                return false;
            }
        },
        term.node);
}

inline void applications(const k::Term& term, std::vector<const k::Term*>& found, std::size_t limit, Budget& budget) {
    if (found.size() >= limit || !budget.visit())
        return;
    if (is_application(term) && std::ranges::none_of(found, [&](const k::Term* known) { return *known == term; })) {
        found.push_back(&term);
    }
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (const auto& child : node.arguments)
                    applications(child, found, limit, budget);
            }
        },
        term.node);
}

// The applications `proposition` names outside every quantifier, the premises of
// its implications included.
inline void ground_terms(const k::Proposition& proposition, std::vector<const k::Term*>& found, Budget& budget) {
    if (found.size() >= kMaxTerms || !budget.visit())
        return;
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.lhs; }) {
                applications(node.lhs, found, kMaxTerms, budget);
                applications(node.rhs, found, kMaxTerms, budget);
            } else if constexpr (requires { node.left; }) {
                ground_terms(*node.left, found, budget);
                ground_terms(*node.right, found, budget);
            } else if constexpr (requires { node.premise; }) {
                ground_terms(*node.conclusion, found, budget);
                ground_terms(*node.premise, found, budget);
            }
        },
        proposition.node);
}

// SPEC: FORALL-001, CONTRACT-001, LOOP-002. In a premise such as
// forall k. k == x + 1 -> (lo <= k && k <= mid && mid <= hi), no
// application in the goal need mention the middle value. The equality
// suggests a specialization. The guard still has to be proved in full.
// Record terms in introduction order so later binders cannot capture them.
using Pins = std::vector<std::shared_ptr<const k::Term>>;
using Alternatives = std::vector<Pins>;

inline void guard_arguments(const k::Proposition& guard, Alternatives& arguments, Budget& budget) {
    if (!budget.visit())
        return;
    if (const auto* both = std::get_if<k::And>(&guard.node)) {
        guard_arguments(*both->left, arguments, budget);
        guard_arguments(*both->right, arguments, budget);
        return;
    }
    // Either arm can suggest an argument, even when the other arm
    // names a different one. Keep the two sets of choices separate.
    // The full instantiated disjunction still needs evidence.
    if (const auto* either = std::get_if<k::Or>(&guard.node)) {
        auto other = arguments;
        guard_arguments(*either->left, arguments, budget);
        guard_arguments(*either->right, other, budget);
        for (auto& choice : other) {
            if (arguments.size() >= kMaxTuples)
                break;
            const auto same = [&](const Pins& known) {
                return std::ranges::equal(known, choice,
                                          [](const auto& a, const auto& b) { return a && b ? *a == *b : !a && !b; });
            };
            if (std::ranges::none_of(arguments, same))
                arguments.push_back(std::move(choice));
        }
        return;
    }
    const auto* equality = std::get_if<k::Eq>(&guard.node);
    if (!equality)
        return;
    const auto suggest = [&](const k::Term& variable, const k::Term& value) {
        const auto* binder = std::get_if<k::Var>(&variable.node);
        const auto arity = arguments.front().size();
        if (!binder || binder->index.value >= arity)
            return;
        auto outer = obligations::outside_binders(value, static_cast<std::uint32_t>(arity));
        if (!outer)
            return;
        auto candidate = std::make_shared<const k::Term>(std::move(*outer));
        for (auto& pins : arguments) {
            auto& pin = pins[arity - 1 - binder->index.value];
            if (!pin)
                pin = candidate;
        }
    };
    suggest(equality->lhs, equality->rhs);
    suggest(equality->rhs, equality->lhs);
}

// SPEC: FORALL-001, PROOF-002. In a pointwise equality of two
// conditionals the goal need not mention an application at the boundary.
// Try the other operand of i < n or i == n at the outer scope. This
// suggests only a term. The instantiated guards and both alternatives
// still have to be justified by the ordinary proof constructors.
inline std::optional<k::Term> selection_boundary(const k::Term& term) {
    const auto* select = std::get_if<k::Prim>(&term.node);
    if (!select || select->op != k::PrimOp::Select || select->arguments.size() != 3)
        return std::nullopt;
    const auto* comparison = std::get_if<k::Prim>(&select->arguments.front().node);
    if (!comparison || comparison->arguments.size() != 2 ||
        (comparison->op != k::PrimOp::Less && comparison->op != k::PrimOp::Equal))
        return std::nullopt;
    for (std::size_t i = 0; i < 2; ++i) {
        const auto* variable = std::get_if<k::Var>(&comparison->arguments[i].node);
        if (variable && variable->index.value == 0)
            return obligations::outside_binders(comparison->arguments[1 - i], 1);
    }
    return std::nullopt;
}

// SPEC: FORALL-001, PROOF-002. For a conditional guard over integers,
// try the extremal integers included by its comparisons. The proposed
// terms are outside the binder. Neither endpoint entails the guard.
inline std::optional<k::Term> integer_endpoint(const k::Term& term) {
    const auto* comparison = std::get_if<k::Prim>(&term.node);
    if (!comparison || !k::is_supported(comparison->type) || comparison->arguments.size() != 2)
        return std::nullopt;
    const auto op = comparison->op;
    const bool reversed = op == k::PrimOp::Greater || op == k::PrimOp::GreaterEqual;
    if (!reversed && op != k::PrimOp::Less && op != k::PrimOp::LessEqual)
        return std::nullopt;
    for (std::size_t i = 0; i < 2; ++i) {
        const auto* v = std::get_if<k::Var>(&comparison->arguments[i].node);
        if (!v || v->index.value != 0)
            continue;
        auto bound = obligations::outside_binders(comparison->arguments[1 - i], 1);
        if (!bound || op == k::PrimOp::LessEqual || op == k::PrimOp::GreaterEqual)
            return bound;
        const bool predecessor = (i == 0) != reversed;
        // On a bounded domain a strict cut at an extremum can leave no
        // candidate. Compute the neighbour in Wide and never wrap it to
        // the opposite end of the range.
        if (k::is_machine(comparison->type)) {
            const auto* literal = std::get_if<k::Literal>(&bound->node);
            if (!literal || literal->type != comparison->type || !k::is_representable(literal->type, literal->value))
                return std::nullopt;
            const auto adjacent = literal->value + (predecessor ? -1 : 1);
            if (!k::is_representable(literal->type, adjacent))
                return std::nullopt;
            return k::Term::literal(literal->type, adjacent);
        }
        return k::Term::primitive(predecessor ? k::PrimOp::SubWrap : k::PrimOp::AddWrap, k::kMathInteger,
                                  {*bound, k::Term::literal(k::kMathInteger, 1)});
    }
    return std::nullopt;
}

// Propose argument tuples in introduction order. First match applications
// against the terms in scope, then try filling any holes from guard equalities.
inline std::vector<std::vector<k::Term>> argument_tuples(const k::Context& context, std::span<const k::Type> scope,
                                                         const k::Proposition& premise,
                                                         std::span<const k::Term* const> terms,
                                                         bool boundaries = true) {
    const k::Proposition* body = &premise;
    std::vector<k::Type> quantified;
    Alternatives alternatives(1);
    Budget budget;
    // Keep the body immediately under the last quantifier. Applications
    // under earlier guards live in a different scope.
    for (const auto* cursor = body; budget.visit();) {
        if (const auto* universal = std::get_if<k::Forall>(&cursor->node)) {
            if (quantified.size() >= kMaxQuantifiers)
                return {};
            quantified.push_back(universal->binder);
            for (auto& pins : alternatives)
                pins.emplace_back();
            cursor = &*universal->body;
            body = cursor;
        } else if (const auto* guard = std::get_if<k::Implies>(&cursor->node)) {
            guard_arguments(*guard->premise, alternatives, budget);
            cursor = &*guard->conclusion;
        } else {
            break;
        }
    }
    // The conclusion's applications first, then those of the guards.
    std::vector<const k::Term*> triggers;
    ground_terms(*body, triggers, budget);
    std::erase_if(triggers, [&](const k::Term* term) { return !names_quantified(*term, quantified.size(), budget); });
    if (triggers.size() > kMaxTriggers)
        triggers.resize(kMaxTriggers);

    std::vector<std::vector<k::Term>> found;
    const auto offer = [&](const Bindings& bindings) {
        std::vector<k::Term> arguments;
        for (std::size_t position = 0; position < quantified.size(); ++position) {
            const auto* bound = bindings[quantified.size() - 1 - position];
            if (!bound)
                break;
            const k::Term& argument = *bound;
            const auto type = k::type_of(context, scope, argument);
            if (!type || *type != quantified[position])
                return;
            arguments.push_back(argument);
        }
        if (!arguments.empty() && !std::ranges::contains(found, arguments))
            found.push_back(std::move(arguments));
    };
    const auto combine = [&](const auto& self, std::size_t at, const Bindings& bindings) -> void {
        if (std::ranges::none_of(bindings, [](const k::Term* bound) { return bound == nullptr; })) {
            offer(bindings);
            return;
        }
        for (std::size_t next = at; next < triggers.size(); ++next) {
            for (const k::Term* term : terms) {
                if (found.size() >= kMaxTuples || !budget.attempt())
                    return;
                Bindings extended = bindings;
                if (match(*triggers[next], *term, extended, budget) && extended != bindings)
                    self(self, next + 1, extended);
            }
        }
    };
    combine(combine, 0, Bindings(quantified.size(), nullptr));
    for (const auto& pins : alternatives) {
        if (found.size() >= kMaxTuples)
            break;
        if (std::ranges::none_of(pins, [](const auto& pin) { return pin != nullptr; }))
            continue;
        Bindings pinned;
        for (const auto& argument : std::views::reverse(pins))
            pinned.push_back(argument.get());
        combine(combine, 0, pinned);
        // A later argument can depend on an earlier one. Eliminate
        // just the known prefix and reconsider the remaining universal
        // in the next round at its new binder depth.
        if (found.size() < kMaxTuples && std::ranges::contains(pinned, nullptr))
            offer(pinned);
    }
    if (boundaries && quantified.size() == 1 && found.size() < kMaxTuples) {
        std::vector<const k::Eq*> conclusions;
        equalities(*body, conclusions, budget);
        for (const auto* equality : conclusions) {
            for (const auto* side : {&equality->lhs, &equality->rhs}) {
                if (found.size() >= kMaxTuples || !budget.attempt())
                    return found;
                if (auto boundary = selection_boundary(*side))
                    offer({&*boundary});
            }
        }
        const auto* guarded = std::get_if<k::Implies>(&body->node);
        if (guarded && quantified.front().is_integer() && triggers.empty()) {
            std::vector<const k::Eq*> guards;
            equalities(*guarded->premise, guards, budget);
            std::vector<const k::Term*> terms_in_guard;
            for (const auto* guard : guards) {
                subterms(guard->lhs, terms_in_guard, budget);
                subterms(guard->rhs, terms_in_guard, budget);
            }
            for (const auto* term : terms_in_guard) {
                if (found.size() >= kMaxTuples || !budget.attempt())
                    break;
                if (auto endpoint = integer_endpoint(*term))
                    offer({&*endpoint});
            }
        }
    }
    return found;
}

} // namespace cppl::automation::premise_matching
