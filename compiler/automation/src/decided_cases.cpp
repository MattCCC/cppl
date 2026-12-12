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
#include <variant>

namespace cppl::automation {

namespace {

namespace k = kernel;

// Refutations one proof search may attempt to decide selections. Each costs
// one search of linear arithmetic over the premises, and every selection whose
// condition holds none may be asked about at every case, so the bound keeps a
// goal of many undecided selections from asking without end.
constexpr std::size_t kMaxDecisions = 256;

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
            if (!refuted) {
                continue;
            }
            const bool taken = !excluded;
            auto kept = search.supposing(k::predicate(branch.arguments[0], taken), [&] {
                return search.prove(k::instantiate(*motive, branch.arguments[taken ? 1 : 2]));
            });
            if (!kept) {
                return std::nullopt;
            }
            k::ProofTerm when_true = taken ? std::move(*kept) : std::move(*refuted);
            k::ProofTerm when_false = taken ? std::move(*refuted) : std::move(*kept);
            return k::ProofTerm::conditional_elimination(k::Type{branch.type}, branch.arguments[0], branch.arguments[1],
                                                         branch.arguments[2], *motive, std::move(when_true),
                                                         std::move(when_false));
        }
    }
    return std::nullopt;
}

} // namespace cppl::automation
