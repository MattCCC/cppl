#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <vector>

namespace cppl::automation {

inline constexpr std::size_t kMaxWitnessCandidates = 24;

// Distinct values explicitly excluded by top-level conjuncts. References
// have already been moved out of the existential's scope.
[[nodiscard]] std::vector<kernel::Term> excluded_witness_values(const kernel::Proposition& body);

// Terms worth trying as the witness of `goal` where the binders `scope` (the
// outermost first) are in scope and `premises` are stated: the value an
// equality of the body fixes for the bound variable (`y + c == t` fixes
// `t - c`), the terms the goal's body already names that do not mention its own
// bound variable, the terms the premises name, the variables in scope, and a
// few literals. Each candidate is
// a term of the goal's binder type at this depth, and none appears twice.
//
// This proposes and decides nothing: a candidate is only a guess, which the
// prover must establish the instance for, and which the kernel checks
// (SPEC.md EXISTS-003).
[[nodiscard]] std::vector<kernel::Term> witness_candidates(const kernel::Context& context,
                                                           const std::vector<kernel::Type>& scope,
                                                           const kernel::Exists& goal,
                                                           const std::vector<kernel::Proposition>& premises,
                                                           bool match_indices = false);

} // namespace cppl::automation
