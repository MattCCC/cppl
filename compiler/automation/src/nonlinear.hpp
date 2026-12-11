#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <optional>
#include <span>

namespace cppl::automation {

// Evidence for `goal`, an equality of integers or `False` standing under
// `binders` with `facts` in scope, where linear arithmetic alone does not
// close it because it is about products of unknowns.
//
// The kernel's arithmetic treats a product of unknowns as an opaque value of
// its type (KERNEL.md 12), so nothing it states relates `x * y` to `x` and `y`.
// This search supplies those relations as further facts, each a lemma proven
// by the kernel's own rules: monotonicity of a product over a bounded range,
// by unsigned induction (KERNEL.md 11, rule 15), and from it the McCormick
// inequalities and the bounds of a product of two ranges, the bounds of a
// square, and monotonicity in a nonnegative factor. The ranges are guessed
// from the facts and each is established by a linear step before a lemma is
// used at it. The definedness of a signed product, which the kernel decides
// only from the ranges its operands' types fix, is shown by rewriting each
// operand as its value converted through the narrowest type holding its
// proven range.
//
// Everything returned is a proposal: the kernel checks each lemma when it is
// built and the whole evidence when it is used, and nothing here is believed.
[[nodiscard]] std::optional<kernel::ProofTerm> nonlinear_evidence(const kernel::Context& context,
                                                                  std::span<const kernel::Type> binders,
                                                                  std::span<const kernel::ArithmeticFact> facts,
                                                                  const kernel::Proposition& goal);

} // namespace cppl::automation
