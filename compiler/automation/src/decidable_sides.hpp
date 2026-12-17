#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"

#include <optional>

namespace cppl::automation {

// Whether the proof search will construct a case analysis for the disjunctive
// `goal` no side of which holds alone, by a decidability principle it knows
// (`SPEC.md` 7.8): the order of one pair of terms, every value of a narrow
// machine type, or a first side stating an order or a floating test. With `values`,
// also distinct literals of one machine term (`decided_by_values`).
[[nodiscard]] bool can_decide(const kernel::Proposition& goal, bool values = false);

// The boolean term whose truth is exactly `proposition`, when the machine
// decides it: a comparison stated as `comparison == true`, or an equality of
// integers. Anything else has no decision procedure here.
[[nodiscard]] std::optional<kernel::Term> decide(const kernel::Proposition& proposition);

} // namespace cppl::automation
