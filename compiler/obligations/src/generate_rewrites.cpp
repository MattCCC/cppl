#include "contradiction.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/conversion.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/vir/module.hpp"
#include "generate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <ranges>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::generation {

namespace {

// `rewrite e;` transforms the goal with an equality and leaves what it
// transformed it into to prove.
//
// SPEC: PROOF-011. An argument found under a quantifier must be
// expressible at the depth of the rewrite. A larger term can mention a
// local binder while one of its subterms is independent of it.
// Limit the walk before accumulating copies of large terms.
void rewrite_arguments(const kernel::Term& term, std::vector<kernel::Term>& terms, std::size_t& remaining,
                       unsigned depth, std::uint32_t binders) {
    if (depth > 64 || remaining == 0)
        return;
    --remaining;
    if (terms.size() >= 128)
        return;
    if (auto outer = outside_binders(term, binders); outer && !std::ranges::contains(terms, *outer))
        terms.push_back(std::move(*outer));
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (const auto& argument : node.arguments)
                    rewrite_arguments(argument, terms, remaining, depth + 1, binders);
            }
        },
        term.node);
}
void rewrite_arguments(const kernel::Proposition& proposition, std::vector<kernel::Term>& terms, std::size_t& remaining,
                       unsigned depth = 0, std::uint32_t binders = 0) {
    if (depth > 64 || remaining == 0)
        return;
    --remaining;
    std::visit(
        [&](const auto& node) {
            if constexpr (requires {
                              node.lhs;
                              node.rhs;
                          }) {
                rewrite_arguments(node.lhs, terms, remaining, depth + 1, binders);
                rewrite_arguments(node.rhs, terms, remaining, depth + 1, binders);
            } else if constexpr (requires {
                                     node.binder;
                                     node.body;
                                 }) {
                rewrite_arguments(*node.body, terms, remaining, depth + 1, binders + 1);
            } else if constexpr (requires {
                                     node.premise;
                                     node.conclusion;
                                 }) {
                rewrite_arguments(*node.premise, terms, remaining, depth + 1, binders);
                rewrite_arguments(*node.conclusion, terms, remaining, depth + 1, binders);
            } else if constexpr (requires {
                                     node.left;
                                     node.right;
                                 }) {
                rewrite_arguments(*node.left, terms, remaining, depth + 1, binders);
                rewrite_arguments(*node.right, terms, remaining, depth + 1, binders);
            }
        },
        proposition.node);
}

// Whether `term` reads a mathematical collection: its length, whether it holds
// a key, or what it holds at one.
bool observes_collection(const kernel::Term& term) {
    const auto identity = [](const kernel::Type& domain) -> std::string_view {
        const auto* value = std::get_if<kernel::ValueType>(&domain.node);
        return value != nullptr ? std::string_view{value->identity} : std::string_view{};
    };
    if (const auto* element = std::get_if<kernel::Element>(&term.node))
        return identity(element->domain) == source::kMathLookup;
    const auto* projected = std::get_if<kernel::Projection>(&term.node);
    return projected != nullptr && source::is_math_collection(identity(projected->domain));
}

// What a rewrite looks for in evidence that is not itself an equality: the
// first equality it offers whose left side the goal states, other than those
// already used. Where `collections` is set, only one that reads a collection.
struct Sought {
    const std::vector<kernel::Term>& candidates;
    const std::vector<detail::Standing>& standing;
    const std::vector<kernel::Term>& rewritten;
    bool collections = false;
    // Set to the first premise of the evidence that could not be established,
    // for the diagnostic of a rewrite that finds no equality.
    std::optional<kernel::Proposition>* unproven = nullptr;
};

bool offers(const kernel::Proposition& named, const kernel::Proposition& goal, const Sought& sought,
            unsigned depth = 0) {
    if (const auto* equality = std::get_if<kernel::Eq>(&named.node))
        return (!sought.collections || observes_collection(equality->lhs)) &&
               !std::ranges::contains(sought.rewritten, equality->lhs) && rewrite_context(goal, equality->lhs);
    if (const auto* conjunction = std::get_if<kernel::And>(&named.node))
        return depth < 32 && (offers(*conjunction->left, goal, sought, depth + 1) ||
                              offers(*conjunction->right, goal, sought, depth + 1));
    if (const auto* implication = std::get_if<kernel::Implies>(&named.node))
        return depth < 32 && offers(*implication->conclusion, goal, sought, depth + 1);
    // What a quantified equality offers is decided at each of its instances.
    return std::holds_alternative<kernel::Forall>(named.node);
}

std::optional<Instantiation> observation_equality(const Body& body, const kernel::Proposition& named,
                                                  const kernel::ProofTerm& evidence, const kernel::Proposition& goal,
                                                  const Sought& sought, std::size_t& remaining, unsigned depth = 0) {
    if (remaining == 0 || depth > 32 || !offers(named, goal, sought))
        return std::nullopt;
    --remaining;
    if (std::holds_alternative<kernel::Eq>(named.node))
        return Instantiation{named, evidence};
    if (const auto* conjunction = std::get_if<kernel::And>(&named.node)) {
        for (const bool right : {false, true}) {
            const auto& side = right ? *conjunction->right : *conjunction->left;
            const auto used = kernel::ProofTerm::conjunction_elimination(named, evidence, right);
            if (auto result = observation_equality(body, side, used, goal, sought, remaining, depth + 1))
                return result;
        }
    } else if (const auto* universal = std::get_if<kernel::Forall>(&named.node)) {
        for (const auto& candidate : sought.candidates) {
            if (remaining == 0)
                break;
            --remaining;
            const auto type = kernel::type_of(body.context, body.binders, candidate);
            if (!type || *type != universal->binder)
                continue;
            const auto stated = kernel::instantiate(*universal->body, candidate);
            const auto used = kernel::ProofTerm::forall_elimination(named, evidence, candidate);
            if (auto result = observation_equality(body, stated, used, goal, sought, remaining, depth + 1))
                return result;
        }
    } else if (const auto* implication = std::get_if<kernel::Implies>(&named.node)) {
        auto premise = detail::generation::scoped_evidence(body.context, *implication->premise, body.binders,
                                                           sought.standing, body.automation);
        if (premise) {
            auto used = kernel::ProofTerm::implication_elimination(named, evidence, std::move(*premise));
            return observation_equality(body, *implication->conclusion, used, goal, sought, remaining, depth + 1);
        }
        if (sought.unproven != nullptr && !sought.unproven->has_value())
            *sought.unproven = *implication->premise;
    }
    return std::nullopt;
}

// One equality a rewrite transports the goal through.
struct Transported {
    kernel::Eq equality;
    kernel::Proposition motive;
    kernel::ProofTerm evidence;
};

// An equality of collections is the equality of everything read of them
// (SPEC.md CXXTYPE-016), so rewriting with one rewrites every reading of the
// left side the goal makes, each by an equality elimination of its own.
constexpr std::size_t kMaxObservationRewrites = 64;

std::optional<Instantiation> rewrite_evidence(const Body& body, const vir::ProofStep& step,
                                              const vir::RewriteStep& named, diagnostics::Engine& engine) {
    std::optional<Instantiation> evidence = named_evidence(body, step, named.evidence, engine);
    if (!evidence.has_value()) {
        return std::nullopt;
    }

    std::optional<Instantiation> instantiated =
        instantiate_evidence(body.proof, named.evidence, std::move(*evidence), named.arguments, body.depth,
                             body.definitions, body.program, engine);
    if (!instantiated.has_value() ||
        !certify_instantiation(body, *instantiated, step.location, named.evidence.name, engine)) {
        return std::nullopt;
    }
    return instantiated;
}

} // namespace

// Try the current scope first. The inner reading may need a membership
// introduced by the goal, so only that reading diagnoses a failed attempt.
std::optional<Instantiation> outer_equality(const Body& body, const vir::ProofStep& step,
                                            const vir::RewriteStep& named) {
    diagnostics::Engine trial;
    auto evidence = rewrite_evidence(body, step, named, trial);
    if (!evidence || trial.has_errors())
        return std::nullopt;
    if (!discharge_named_premises(body.context, evidence->proposition, evidence->term, body.binders,
                                  standing_assumptions(body), body.automation))
        return std::nullopt;
    return evidence;
}

// Evidence referring to unopened parameters needs those binders in scope.
// For an equality already in scope the motive can include the quantifiers.
// The kernel checks the equality, the motive and the rewritten goal together.
std::optional<kernel::ProofTerm> transport(Body& body, const vir::ProofStep& step, const vir::RewriteStep& named,
                                           const kernel::Proposition& goal, diagnostics::Engine& engine,
                                           std::optional<Instantiation> instantiated) {
    std::vector<kernel::Type> binders;
    const kernel::Proposition* inner = instantiated ? &goal : under_quantifiers(goal, binders);
    const Underneath introduced(body, binders);
    if (!instantiated) {
        instantiated = rewrite_evidence(body, step, named, engine);
        if (!instantiated)
            return std::nullopt;
    }

    const auto standing = standing_assumptions(body);
    kernel::Proposition remaining = *inner;
    std::vector<Transported> transported;
    const auto through = [&](const Instantiation& stated) {
        const auto& equality = std::get<kernel::Eq>(stated.proposition.node);
        std::optional<kernel::Proposition> motive = rewrite_context(remaining, equality.lhs);
        if (!motive.has_value())
            return false;
        remaining = kernel::instantiate(*motive, equality.rhs);
        transported.push_back(Transported{equality, std::move(*motive), stated.term});
        return true;
    };
    if (!std::holds_alternative<kernel::Eq>(instantiated->proposition.node)) {
        std::vector<kernel::Term> candidates;
        std::size_t walk_budget = 4096;
        rewrite_arguments(*inner, candidates, walk_budget);
        for (std::size_t index = 0; index < body.binders.size() && candidates.size() < 128; ++index) {
            auto variable = kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(index)});
            if (!std::ranges::contains(candidates, variable))
                candidates.push_back(std::move(variable));
        }
        std::vector<kernel::Term> rewritten;
        std::optional<kernel::Proposition> unproven;
        const auto next = [&](bool collections) {
            std::size_t search_budget = 512;
            const auto observed =
                observation_equality(body, instantiated->proposition, instantiated->term, remaining,
                                     Sought{candidates, standing, rewritten, collections, &unproven}, search_budget);
            if (!observed || !through(*observed))
                return false;
            rewritten.push_back(transported.back().equality.lhs);
            return true;
        };
        bool found = true;
        while (found && transported.size() < kMaxObservationRewrites)
            found = next(true);
        if (transported.empty())
            next(false);
        if (transported.empty()) {
            report(engine, diagnostics::Category::ProofFailure, step.location,
                   "'" + named.evidence.name +
                       "' does not establish an equality, so there is nothing for it to rewrite",
                   with_owed(body, named.evidence, named.arguments, unproven,
                             "every application premise must be proven here, and an observation equality must match "
                             "the goal: " +
                                 kernel::describe(instantiated->proposition)));
            return std::nullopt;
        }
    } else if (!through(*instantiated)) {
        report(engine, diagnostics::Category::ProofFailure, step.location,
               "'" + named.evidence.name + "' rewrites " +
                   kernel::describe(std::get<kernel::Eq>(instantiated->proposition.node).lhs) +
                   ", which does not occur in the goal",
               "the goal here is " + kernel::describe(*inner));
        return std::nullopt;
    }

    std::optional<kernel::ProofTerm> rest = prove(body, remaining, engine);
    if (!rest.has_value()) {
        return std::nullopt;
    }
    for (Transported& by : std::views::reverse(transported)) {
        rest = kernel::ProofTerm::equality_elimination(by.equality.type, by.equality.lhs, by.equality.rhs,
                                                       std::move(by.motive), std::move(by.evidence), std::move(*rest));
    }
    return quantify(binders, std::move(*rest));
}

} // namespace cppl::obligations::detail::generation
