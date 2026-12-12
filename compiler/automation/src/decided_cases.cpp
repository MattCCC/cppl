#include "decided_cases.hpp"

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "selections.hpp"

#include <cstddef>
#include <optional>
#include <utility>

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

} // namespace cppl::automation
