#include "scope.hpp"

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "evidence_size.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// Scope is a finite closure over the written propositions. A repeated
// derived proposition does not add a new fact (A -> A, and cycles through
// several implications, previously grew duplicate derivations).
// Keep direct hypotheses even if a derived instance already exists, so the
// proof can still choose the cheapest evidence. Derived edges point only
// backwards, making each evidence a finite DAG before it is expanded.
constexpr std::size_t kMaxDerivedFacts = 512;
constexpr std::size_t kMaxEliminations = 128;

// The facts derived so far, and the nodes they hold.
struct Derived {
    std::size_t facts = 0;
    std::size_t nodes = 0;
    std::vector<std::size_t> costs;
};

std::size_t capped_cost(std::size_t left, std::size_t right) {
    return std::min(kMaxEliminations + 1, left + right + 1);
}

std::size_t cost_of(const InScope& entry, const std::vector<std::size_t>& costs) {
    if (entry.from == InScope::kStated)
        return 0;
    const auto cost = [&](std::size_t index) {
        return index < costs.size() ? costs[index] : kMaxEliminations + 1;
    };
    return capped_cost(cost(entry.from), entry.premise == InScope::kStated ? 0 : cost(entry.premise));
}

std::vector<std::size_t> costs_of(const Scope& scope) {
    std::vector<std::size_t> costs;
    costs.reserve(scope.size());
    for (const InScope& entry : scope)
        costs.push_back(cost_of(entry, costs));
    return costs;
}

// The nodes the evidence of each entry holds (`evidence_of`), counted no
// further than what one search keeps.
std::vector<std::size_t> evidence_nodes_of(const Scope& scope) {
    constexpr std::size_t cap = kMaxKeptEvidence + 1;
    std::vector<std::size_t> stated;
    std::vector<std::size_t> held;
    stated.reserve(scope.size());
    held.reserve(scope.size());
    for (const InScope& entry : scope) {
        stated.push_back(proposition_size(entry.proposition, cap));
        if (entry.from == InScope::kStated) {
            held.push_back(1);
            continue;
        }
        const std::size_t premise = entry.premise == InScope::kStated ? 0 : held[entry.premise];
        held.push_back(std::min(cap, 1 + stated[entry.from] + held[entry.from] + premise));
    }
    return held;
}

void offer(Scope& scope, InScope entry, Derived& derived) {
    const bool conjunction = std::holds_alternative<k::And>(entry.proposition.node);
    const auto& costs = derived.costs;
    const auto candidate = cost_of(entry, costs);
    bool improves = true;
    for (std::size_t i = 0; i < scope.size(); ++i) {
        if (scope[i].proposition == entry.proposition && costs[i] <= candidate) {
            improves = false;
            break;
        }
    }
    if (entry.from != InScope::kStated) {
        if (!improves || candidate > kMaxEliminations || derived.facts >= kMaxDerivedFacts)
            return;
        const std::size_t nodes = proposition_size(entry.proposition, kMaxScopeNodes + 1);
        if (derived.nodes + nodes > kMaxScopeNodes)
            return;
        ++derived.facts;
        derived.nodes += nodes;
    }
    const std::size_t index = scope.size();
    derived.costs.push_back(candidate);
    scope.push_back(std::move(entry));
    if (conjunction && improves) {
        offer(scope, scope[index].side(index, false), derived);
        offer(scope, scope[index].side(index, true), derived);
    }
}

} // namespace

InScope::InScope(k::Proposition statement, std::uint32_t number)
    : owner_(std::make_shared<const k::Proposition>(std::move(statement))),
      hypothesis(number) {}

InScope::InScope(const std::shared_ptr<const std::vector<k::Proposition>>& premises, std::size_t index)
    : owner_(premises, &(*premises)[index]),
      hypothesis(static_cast<std::uint32_t>(premises->size() - 1 - index)) {}

InScope::InScope(const InScope& parent, const k::Proposition& child, std::size_t source, bool side, std::size_t proof)
    : owner_(parent.owner_, &child),
      from(source),
      right(side),
      premise(proof) {}

InScope InScope::side(std::size_t source, bool second) const {
    const auto& pair = std::get<k::And>(proposition.node);
    return {*this, second ? *pair.right : *pair.left, source, second, kStated};
}

InScope InScope::conclusion(std::size_t source, std::size_t proof) const {
    return {*this, *std::get<k::Implies>(proposition.node).conclusion, source, false, proof};
}

Scope scope_of(const std::shared_ptr<const std::vector<k::Proposition>>& premises) {
    Scope scope;
    Derived derived;
    for (std::size_t index = 0; index < premises->size(); ++index) {
        offer(scope, InScope{premises, index}, derived);
    }
    std::vector<std::size_t> attempted(scope.size(), kMaxEliminations + 1);
    for (bool progress = true; progress && derived.facts < kMaxDerivedFacts;) {
        progress = false;
        for (std::size_t index = 0; index < scope.size(); ++index) {
            attempted.resize(scope.size(), kMaxEliminations + 1);
            const auto* implication = std::get_if<k::Implies>(&scope[index].proposition.node);
            if (implication == nullptr)
                continue;
            const auto& costs = derived.costs;
            std::optional<std::size_t> best;
            for (std::size_t i = 0; i < scope.size(); ++i) {
                if (scope[i].proposition != *implication->premise || costs[i] > kMaxEliminations)
                    continue;
                if (!best || costs[i] < costs[*best])
                    best = i;
                if (costs[i] == 0)
                    break;
            }
            if (!best)
                continue;
            const auto cost = capped_cost(costs[index], costs[*best]);
            if (cost > kMaxEliminations || cost >= attempted[index])
                continue;
            attempted[index] = cost;
            const auto proven = *best;
            const auto before = scope.size();
            offer(scope, scope[index].conclusion(index, proven), derived);
            progress = progress || scope.size() != before;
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

std::optional<k::ProofTerm> bounded_evidence_of(const Scope& scope, std::size_t index) {
    if (index >= scope.size())
        return std::nullopt;
    const auto costs = costs_of(scope);
    if (costs[index] > kMaxEliminations)
        return std::nullopt;
    return evidence_of(scope, index);
}

std::optional<k::ProofTerm> proof_in_scope(const Scope& scope, const k::Proposition& goal) {
    // Avoid expanding any candidate until a cheapest exact fact is selected.
    std::optional<std::size_t> best;
    const auto costs = costs_of(scope);
    for (std::size_t i = 0; i < scope.size(); ++i) {
        if (scope[i].proposition != goal || costs[i] > kMaxEliminations)
            continue;
        if (!best || costs[i] < costs[*best])
            best = i;
        if (costs[i] == 0)
            break;
    }
    return best ? std::optional{evidence_of(scope, *best)} : std::nullopt;
}

std::vector<k::ArithmeticFact> facts_of(const Scope& scope) {
    std::vector<std::size_t> chosen;
    const auto costs = costs_of(scope);
    for (std::size_t index = 0; index < scope.size(); ++index) {
        if (costs[index] > kMaxEliminations || !std::holds_alternative<k::Eq>(scope[index].proposition.node)) {
            continue;
        }
        const auto known = std::ranges::find_if(
            chosen, [&](std::size_t at) { return scope[at].proposition == scope[index].proposition; });
        if (known == chosen.end()) {
            chosen.push_back(index);
        } else if (costs[index] < costs[*known]) {
            *known = index;
        }
    }
    // Evidence restates every proposition it eliminates from, so facts behind a
    // long chain hold many times what the chain states. The ones that no longer
    // fit are left out, which only ever leaves a goal unproven.
    const auto nodes = evidence_nodes_of(scope);
    EvidenceBudget kept{kMaxKeptEvidence};
    std::vector<k::ArithmeticFact> facts;
    facts.reserve(chosen.size());
    for (const std::size_t index : chosen) {
        if (!kept.take(nodes[index]))
            continue;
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
