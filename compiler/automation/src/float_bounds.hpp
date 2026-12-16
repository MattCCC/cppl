#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "float_order.hpp"
#include "float_rows.hpp"

#include <optional>
#include <vector>

namespace cppl::automation {

// A disjunction the goal may be taken by cases on, with its evidence: the sign
// of a product's operand that would bound the product, were it known.
struct FloatCases {
    kernel::Proposition disjunction;
    kernel::ProofTerm evidence;
};

struct FloatDecisions {
    std::vector<FloatDecision> decided;
    std::optional<FloatCases> cases;
};

// The float atoms of `goal` decided from literal bounds of their operands
// (RFC 0030, KERNEL.md 11). A bound is a premise in scope comparing a term
// with a literal, carried through `+`, `-`, `*`, `/` and unary `-` by the
// monotonicity rows of the kernel's float lemma table, and a term between two
// finite literals is finite by its `finite_between` row. Every step is a row
// instance the kernel checks with the rest of the evidence; nothing about
// floating values is assumed here, and an atom whose operands are not so
// bounded is decided by the orders in scope alone (float_order.hpp) or left as
// it is.
[[nodiscard]] FloatDecisions float_decisions(const kernel::Proposition& goal, const FloatSearch& search);

// The same for the float atoms the premises in scope state or compute from,
// each decided by the others: what no premise says as it stands. Where two
// disagree, as `x < 1` beside `!(x < 2)` on a path no value takes, the premises
// with these refute themselves.
[[nodiscard]] std::vector<FloatDecision> float_premise_decisions(const FloatSearch& search);

// Evidence for `goal` by cases on `cases`' disjunction, each case proven by
// the search with its side as a premise. Bounded by `budget`.
[[nodiscard]] std::optional<kernel::ProofTerm> float_cases(const kernel::Proposition& goal,
                                                           const std::optional<FloatCases>& cases,
                                                           const FloatSearch& search, FloatBudget& budget);

} // namespace cppl::automation
