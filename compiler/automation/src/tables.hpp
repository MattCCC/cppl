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
// remaining case or the goal is proven there as it is. Where no table of values
// is in scope, one of ranges is taken the same way: `(x < 10 -> r == 1) && (x >=
// 10 && x < 20 -> r == 2) && (x >= 20 -> r == 3)` is settled by where `x` lies
// among the literals its premises compare it with. Every case is the
// kernel's conditional elimination on a comparison and every step in it the
// kernel's own, so nothing is assumed. An analysis begins only for a goal that
// mentions a variable the table's conclusions mention; one is open at a time,
// and a proof search begins a bounded number of them (`BooleanBudget::tables`).
[[nodiscard]] std::optional<kernel::ProofTerm> table_case_split(const kernel::Proposition& goal,
                                                                const BooleanSearch& search, BooleanBudget& budget);

// Evidence for `goal` by cases on the parts of premises `&&` and `||` connect,
// of implications in scope whose conclusions mention a variable `goal` does:
// `(lo <= x && x < hi -> r == 1) && (x < lo || hi <= x -> r == 0)` says what `r`
// is once `lo <= x` and `x < hi` are decided. Each part arithmetic does not
// decide is taken cases on, and with all of them decided each implication whose
// premise then holds is used, its conclusion supposed. Tried after everything
// else, for few parts, one analysis open at a time and a bounded number of them
// a proof search (`BooleanBudget::connected`).
[[nodiscard]] std::optional<kernel::ProofTerm> connected_case_split(const kernel::Proposition& goal,
                                                                    const BooleanSearch& search, BooleanBudget& budget);

} // namespace cppl::automation
