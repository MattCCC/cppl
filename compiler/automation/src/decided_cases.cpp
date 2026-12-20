#include "decided_cases.hpp"

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "evidence_size.hpp"
#include "selections.hpp"

#include <cstddef>
#include <optional>
#include <utility>
#include <variant>

namespace cppl::automation {

namespace {

namespace k = kernel;

// Refutations one proof search may attempt to decide selections. Each costs
// one search of linear arithmetic over the premises, and every selection whose
// condition holds none may be asked about at every case, so the bound keeps a
// goal of many undecided selections from asking without end.
constexpr std::size_t kMaxDecisions = 256;

// Cases on `selection`, whose context in the goal is `motive`: each branch
// supposes the condition's outcome and proves the goal with that branch in the
// selection's place, unless `refuted` already closes the branch it names.
std::optional<k::ProofTerm> split_on(const k::Term& selection, const k::Proposition& motive,
                                     const BooleanSearch& search,
                                     std::optional<std::pair<bool, k::ProofTerm>> refuted) {
    const auto& branch = std::get<k::Prim>(selection.node);
    const auto arm = [&](bool taken) -> std::optional<k::ProofTerm> {
        if (refuted && refuted->first == taken) {
            return std::move(refuted->second);
        }
        return search.supposing(k::predicate(branch.arguments[0], taken),
                                [&] { return search.prove(k::instantiate(motive, branch.arguments[taken ? 1 : 2])); });
    };
    auto when_true = arm(true);
    if (!when_true) {
        return std::nullopt;
    }
    auto when_false = arm(false);
    if (!when_false) {
        return std::nullopt;
    }
    return k::ProofTerm::conditional_elimination(k::Type{branch.type}, branch.arguments[0], branch.arguments[1],
                                                 branch.arguments[2], motive, std::move(*when_true),
                                                 std::move(*when_false));
}

} // namespace

std::optional<k::ProofTerm> decided_case_split(const k::Proposition& goal, const BooleanSearch& search,
                                               DecidedBudget& budget) {
    for (const k::Term& selection : decidable_selections(goal)) {
        const auto& branch = std::get<k::Prim>(selection.node);
        const auto motive = obligations::rewrite_context(goal, selection);
        if (!motive) {
            continue;
        }
        for (const bool excluded : {true, false}) {
            if (++budget.attempts > kMaxDecisions) {
                return std::nullopt;
            }
            auto refuted =
                search.supposing(k::predicate(branch.arguments[0], excluded), [&]() -> std::optional<k::ProofTerm> {
                    auto contradiction = search.arithmetic(k::Proposition::falsity());
                    if (!contradiction) {
                        return std::nullopt;
                    }
                    return k::ProofTerm::falsity_elimination(std::move(*contradiction));
                });
            if (refuted) {
                return split_on(selection, *motive, search, std::pair{excluded, std::move(*refuted)});
            }
        }
    }
    // No selection is decided: the outermost is taken cases on whole, so that
    // a choice nested in one of its branches is split only in that branch.
    const auto selection = outermost_selection(goal);
    if (!selection || ++budget.attempts > kMaxDecisions) {
        return std::nullopt;
    }
    const auto motive = obligations::rewrite_context(goal, *selection);
    if (!motive) {
        return std::nullopt;
    }
    return split_on(*selection, *motive, search, std::nullopt);
}

// SPEC: EQ-007, PROOF-002. In a nested guard, choosing the outer
// expression first leaves a premise that still contains all the inner
// choices. Eliminate a guard without choices first, simultaneously in
// all its occurrences. Each branch has to close by arithmetic or by
// another application of the same conditional rule.
std::optional<k::ProofTerm> nested_case_split(const k::Proposition& goal, const BooleanSearch& search,
                                              DecidedBudget& budget) {
    if (budget.attempts >= kMaxDecisions || !std::holds_alternative<k::Eq>(goal.node) ||
        proposition_size(goal, 513) > 512)
        return std::nullopt;
    const auto outer = outermost_selection(goal);
    if (!outer)
        return std::nullopt;
    const auto inner = decidable_selections(goal);
    if (inner.empty() || inner.front() == *outer)
        return std::nullopt;
    BooleanSearch cases = search;
    unsigned depth = 0;
    cases.prove = [&](const k::Proposition& child) -> std::optional<k::ProofTerm> {
        if (depth >= 24 || budget.attempts >= kMaxDecisions)
            return std::nullopt;
        ++budget.attempts;
        if (auto proof = search.arithmetic(child))
            return proof;
        const auto choices = decidable_selections(child);
        if (choices.empty())
            return std::nullopt;
        auto motive = obligations::rewrite_context(child, choices.front());
        if (!motive)
            return std::nullopt;
        ++depth;
        auto proof = split_on(choices.front(), *motive, cases, std::nullopt);
        --depth;
        return proof;
    };
    return cases.prove(goal);
}

} // namespace cppl::automation
