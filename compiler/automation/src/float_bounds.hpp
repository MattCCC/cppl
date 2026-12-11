#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "float_rows.hpp"

#include <optional>
#include <vector>

namespace cppl::automation {

// A boolean float atom of a goal -- a classification of a term that is not a
// literal, or a comparison of one -- and the literal it equals, by `evidence`.
struct FloatDecision {
    kernel::Term atom;
    kernel::Term value;
    kernel::ProofTerm evidence;
};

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
// bounded is left as it is.
[[nodiscard]] FloatDecisions float_decisions(const kernel::Proposition& goal, const FloatSearch& search);

// Evidence for `goal` by cases on `cases`' disjunction, each case proven by
// the search with its side as a premise. Bounded by `budget`.
[[nodiscard]] std::optional<kernel::ProofTerm> float_cases(const kernel::Proposition& goal,
                                                           const std::optional<FloatCases>& cases,
                                                           const FloatSearch& search, FloatBudget& budget);

} // namespace cppl::automation
