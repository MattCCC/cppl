#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"

#include <cstddef>

namespace cppl::automation {

// The nodes `evidence` holds, with those of every term and proposition it
// restates, counted no further than `limit`.
[[nodiscard]] std::size_t evidence_size(const kernel::ProofTerm& evidence, std::size_t limit);

// The same of a proposition and its terms.
[[nodiscard]] std::size_t proposition_size(const kernel::Proposition& proposition, std::size_t limit);

// Evidence owns what it restates, so a fact shown from others holds a copy of
// the evidence of each, and a chain of such facts grows by a factor at every
// link. These bound what one linear step copies and what one search keeps;
// past either the evidence is not built and the goal is left unproven. The
// second is as many nodes as a document of evidence may hold forms.
inline constexpr std::size_t kMaxStepEvidence = std::size_t{1} << 21U;
inline constexpr std::size_t kMaxKeptEvidence = std::size_t{1} << 22U;

// A search supposes a premise by copying it, and every fact it derives from one
// is a copy of its own. These bound the nodes the facts derived in one scope
// hold and the nodes one goal's search copies in all; past the first no further
// fact is derived, and past the second the goal is left unproven.
inline constexpr std::size_t kMaxScopeNodes = std::size_t{1} << 20U;
inline constexpr std::size_t kMaxSearchedNodes = std::size_t{1} << 30U;
// The nodes of the questions one goal's search states to the refuter in all;
// past it the goal is left unproven. The proofs of the test suites stay under
// a sixth of it.
inline constexpr std::size_t kMaxStatedNodes = std::size_t{1} << 24U;

// What is left of such a bound.
class EvidenceBudget {
  public:
    explicit EvidenceBudget(std::size_t nodes) : left_(nodes) {}

    // Takes `size` nodes from what is left, or nothing where they do not fit.
    [[nodiscard]] bool take(std::size_t size);

  private:
    std::size_t left_;
};

} // namespace cppl::automation
