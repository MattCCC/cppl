#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <optional>
#include <span>

namespace cppl::automation {

// Evidence for `goal`, an equality of integers or `False` standing under
// `binders` with `facts` in scope, that needs what a signed truncated quotient
// by an unknown divisor is: the kernel's arithmetic leaves such a quotient
// unrelated to its operands, and decides the representability of a product of
// two unknowns only from their types (KERNEL.md 12).
//
// This search supplies those relations as further facts, each a row of the
// kernel's integer lemma table (RFC 0033) instantiated at terms of the goal and
// its facts, every premise established by a linear step: that a quotient times
// its divisor fits, so that a factor between zero and that quotient times the
// divisor fits too (the guard `a <= max / b` before `a * b`), and that a
// quotient by a divisor of at least 2 is at most the quotient by 2.
//
// Everything returned is a proposal: the kernel checks each row's instance and
// the whole evidence when it is used, and nothing here is believed.
[[nodiscard]] std::optional<kernel::ProofTerm> quotient_evidence(const kernel::Context& context,
                                                                 std::span<const kernel::Type> binders,
                                                                 std::span<const kernel::ArithmeticFact> facts,
                                                                 const kernel::Proposition& goal);

} // namespace cppl::automation
