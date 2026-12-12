#include "scope.hpp"

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// Adds `entry` to `scope`, and its sides where it is a conjunction not already
// in scope.
void offer(Scope& scope, InScope entry) {
    const bool conjunction = std::holds_alternative<k::And>(entry.proposition.node);
    const bool taken_apart = conjunction && std::ranges::any_of(scope, [&](const InScope& known) {
                                 return known.proposition == entry.proposition;
                             });
    const std::size_t index = scope.size();
    scope.push_back(std::move(entry));
    if (conjunction && !taken_apart) {
        const auto& sides = std::get<k::And>(scope[index].proposition.node);
        k::Proposition left = *sides.left;
        k::Proposition right = *sides.right;
        offer(scope, InScope{std::move(left), 0, index, false});
        offer(scope, InScope{std::move(right), 0, index, true});
    }
}

std::size_t eliminations_of(const Scope& scope, std::size_t index) {
    const InScope& entry = scope[index];
    if (entry.from == InScope::kStated) {
        return 0;
    }
    if (entry.premise == InScope::kStated) {
        return 1 + eliminations_of(scope, entry.from);
    }
    return 1 + eliminations_of(scope, entry.from) + eliminations_of(scope, entry.premise);
}

} // namespace

Scope scope_of(std::vector<k::Proposition> premises) {
    Scope scope;
    for (std::size_t index = 0; index < premises.size(); ++index) {
        offer(scope, InScope{std::move(premises[index]), static_cast<std::uint32_t>(premises.size() - 1 - index)});
    }
    std::vector<bool> used(scope.size(), false);
    for (bool progress = true; progress;) {
        progress = false;
        for (std::size_t index = 0; index < scope.size(); ++index) {
            used.resize(scope.size(), false);
            const auto* implication = std::get_if<k::Implies>(&scope[index].proposition.node);
            if (used[index] || implication == nullptr) {
                continue;
            }
            const auto premise = std::ranges::find_if(
                scope, [&](const InScope& entry) { return entry.proposition == *implication->premise; });
            if (premise == scope.end()) {
                continue;
            }
            used[index] = true;
            const auto proven = static_cast<std::size_t>(premise - scope.begin());
            k::Proposition conclusion = *implication->conclusion;
            offer(scope, InScope{std::move(conclusion), 0, index, false, proven});
            progress = true;
        }
    }
    return scope;
}

k::ProofTerm evidence_of(const Scope& scope, std::size_t index) {
    const InScope& entry = scope[index];
    if (entry.from == InScope::kStated) {
        return k::ProofTerm::hypothesis(k::HypothesisIndex{entry.hypothesis});
    }
    if (entry.premise == InScope::kStated) {
        return k::ProofTerm::conjunction_elimination(scope[entry.from].proposition, evidence_of(scope, entry.from),
                                                     entry.right);
    }
    return k::ProofTerm::implication_elimination(scope[entry.from].proposition, evidence_of(scope, entry.from),
                                                 evidence_of(scope, entry.premise));
}

std::vector<k::ArithmeticFact> facts_of(const Scope& scope) {
    std::vector<std::size_t> chosen;
    for (std::size_t index = 0; index < scope.size(); ++index) {
        if (!std::holds_alternative<k::Eq>(scope[index].proposition.node)) {
            continue;
        }
        const auto known = std::ranges::find_if(
            chosen, [&](std::size_t at) { return scope[at].proposition == scope[index].proposition; });
        if (known == chosen.end()) {
            chosen.push_back(index);
        } else if (eliminations_of(scope, index) < eliminations_of(scope, *known)) {
            *known = index;
        }
    }
    std::vector<k::ArithmeticFact> facts;
    facts.reserve(chosen.size());
    for (const std::size_t index : chosen) {
        facts.push_back(k::ArithmeticFact{scope[index].proposition, k::Box<k::ProofTerm>{evidence_of(scope, index)}});
    }
    return facts;
}

std::size_t eliminations(const k::ProofTerm& evidence) {
    if (const auto* conjunction = std::get_if<k::ConjunctionElimination>(&evidence.node)) {
        return 1 + eliminations(*conjunction->evidence);
    }
    if (const auto* implication = std::get_if<k::ImplicationElimination>(&evidence.node)) {
        return 1 + eliminations(*implication->evidence) + eliminations(*implication->premise);
    }
    return 0;
}

} // namespace cppl::automation
