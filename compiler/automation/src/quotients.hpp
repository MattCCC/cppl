#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "refuter.hpp"

#include <optional>
#include <span>
#include <utility>
#include <vector>

namespace cppl::automation {

// Evidence for `goal`, an equality of integers or `False` standing under
// `binders` with `facts` in scope, that needs what a truncated quotient
// by an unknown divisor is: the kernel's arithmetic leaves such a quotient
// unrelated to its operands, and decides the representability of a product of
// two unknowns only from their types (KERNEL.md 12).
//
// This search supplies those relations as further facts, each a row of the
// kernel's integer lemma table (RFC 0033) instantiated at terms of the goal and
// its facts, every premise established by a linear step: that a quotient times
// its divisor fits, so that a factor between zero and that quotient times the
// divisor fits too (the guard `a <= max / b` before `a * b`), as does that
// quotient times a factor between zero and the divisor, and that of two
// quotients of one dividend the one by the greater positive divisor is the
// nearer zero. A separate attempt relates the product to the remainder.
//
// Everything returned is a proposal: the kernel checks each row's instance and
// the whole evidence when it is used, and nothing here is believed.
[[nodiscard]] std::optional<kernel::ProofTerm> quotient_evidence(Refuter& refuter,
                                                                 std::span<const kernel::Type> binders,
                                                                 std::span<const kernel::ArithmeticFact> facts,
                                                                 const kernel::Proposition& goal);

// The dividends, with their types, of the signed quotients by unknown divisors
// `goal` mentions. The rows comparing two quotients of one dividend hold by its
// sign, so a goal left open where the sign is unknown may hold in either case.
[[nodiscard]] std::vector<std::pair<kernel::IntType, kernel::Term>> quotient_dividends(const kernel::Context& context,
                                                                                       const kernel::Proposition& goal);

} // namespace cppl::automation
