#pragma once

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <optional>

namespace cppl::automation {

// Evidence for `goal` that introduces its quantifiers and premises and closes
// the equality underneath by linear arithmetic over the premises. With
// `rewriting`, equalities among the premises, and equalities between variables
// that arithmetic establishes, are first used to rewrite the goal. With
// `decided_first`, a selection whose condition the premises decide is taken
// cases on before any other, and the outermost where none is (decided_cases.hpp);
// only an implication concluding that two terms the goal names are equal is
// tried; and distinct values of one machine term are taken cases on in either
// association, each side tried by arithmetic alone (disjunctions.hpp).
[[nodiscard]] std::optional<kernel::ProofTerm> arithmetic_evidence(const kernel::Context& context,
                                                                   const kernel::Proposition& goal, bool rewriting,
                                                                   bool decided_first);

} // namespace cppl::automation
