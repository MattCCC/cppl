#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "refuter.hpp"

#include <optional>

namespace cppl::automation {

// A bounded pass over conditional premises, leaving structured
// existential witnesses to the regular search.
[[nodiscard]] std::optional<kernel::ProofTerm> observation_evidence(Refuter& refuter, const kernel::Proposition& goal);

// Evidence for `goal` that introduces its quantifiers and premises and closes
// the equality underneath by linear arithmetic over the premises. With
// `rewriting`, equalities among the premises, and equalities between variables
// that arithmetic establishes, are first used to rewrite the goal. With
// `decided_first`, a selection whose condition the premises decide is taken
// cases on before any other, and the outermost where none is (decided_cases.hpp);
// only an implication concluding that two terms the goal names are equal is
// tried; and distinct values of one machine term are taken cases on in either
// association, each side tried by arithmetic alone (disjunctions.hpp).
[[nodiscard]] std::optional<kernel::ProofTerm> arithmetic_evidence(Refuter& refuter, const kernel::Proposition& goal,
                                                                   bool rewriting, bool decided_first);

// A bounded fallback using finite unsigned or guarded natural induction.
// A successful candidate is an ordinary proof term, independently checked.
[[nodiscard]] std::optional<kernel::ProofTerm> inductive_evidence(Refuter& refuter, const kernel::Proposition& goal);

// Decide finite word expressions by splitting their input bits. Every
// specialization and the result at every leaf are part of the proof.
[[nodiscard]] std::optional<kernel::ProofTerm> bitvector_evidence(Refuter& refuter, const kernel::Proposition& goal);

// Bounded Boolean search over guarded integer constraints. Every decision
// and theory propagation is reconstructed as ordinary core evidence.
[[nodiscard]] std::optional<kernel::ProofTerm> smt_evidence(Refuter& refuter, const kernel::Proposition& goal);

} // namespace cppl::automation
