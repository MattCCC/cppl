#pragma once

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <optional>

namespace cppl::automation {

// Evidence for `goal` by cases on a value a table of implications in scope is
// premised on: a loop invariant's `(step == 0 -> power == 1) && (step == 1 ->
// power == 10) && ...` says what `power` is only case by case. Cases are taken
// on `step <= c` for each value `c` the table names, smallest first: where
// arithmetic then shows `step == c`, each implication premised on it is used
// and its conclusion supposed; past the last value, arithmetic refutes the
// remaining case or the goal is proven there as it is. Every case is the
// kernel's conditional elimination on a comparison and every step in it the
// kernel's own, so nothing is assumed. An analysis begins only for a goal that
// mentions a variable the table's conclusions mention; one is open at a time,
// and a proof search begins a bounded number of them (`BooleanBudget::tables`).
[[nodiscard]] std::optional<kernel::ProofTerm> table_case_split(const kernel::Proposition& goal,
                                                                const BooleanSearch& search, BooleanBudget& budget);

} // namespace cppl::automation
