#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <utility>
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

// Whether `proposition`, or a side of it as a conjunction, is an existential.
[[nodiscard]] bool states_existential(const kernel::Proposition& proposition);

// The existentials `proposition` states, itself or as a side of a conjunction,
// each with the evidence conjunction elimination reaches it by from `evidence`.
void existentials_of(const kernel::Proposition& proposition, kernel::ProofTerm evidence,
                     std::vector<std::pair<kernel::Proposition, kernel::ProofTerm>>& found);

} // namespace cppl::automation
