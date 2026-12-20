#pragma once

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstddef>
#include <optional>

namespace cppl::automation {

// What one proof search has spent deciding selections: each attempt refutes
// the premises with one value of a condition supposed.
struct DecidedBudget {
    std::size_t attempts = 0;
};

// Evidence for `goal` by a case analysis on a selection whose condition the
// premises in scope decide: `x >= 1 ? x <= n : false`, where a premise states
// `x < 1`. The case the premises exclude is refuted by linear arithmetic over
// them; the other states the goal with that branch in place of the selection,
// as any case analysis on a selection does. The outermost such selection is
// taken first, so no case is taken inside a branch the premises exclude, as
// taking the innermost selection first does. Where the premises decide none,
// cases are taken on the outermost selection whole, so that a choice nested in
// one of its branches is taken cases on only in that branch. Nothing is
// assumed: the kernel checks the refutation, the case and the analysis joining
// them. Bounded by `budget`.
[[nodiscard]] std::optional<kernel::ProofTerm> decided_case_split(const kernel::Proposition& goal,
                                                                  const BooleanSearch& search, DecidedBudget& budget);

[[nodiscard]] std::optional<kernel::ProofTerm> nested_case_split(const kernel::Proposition& goal,
                                                                 const BooleanSearch& search, DecidedBudget& budget);

} // namespace cppl::automation
