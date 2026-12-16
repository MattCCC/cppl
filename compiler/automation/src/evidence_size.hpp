#pragma once

#include "cppl/kernel/proof.hpp"

#include <cstddef>

namespace cppl::automation {

// The nodes `evidence` holds, with those of every term and proposition it
// restates, counted no further than `limit`.
[[nodiscard]] std::size_t evidence_size(const kernel::ProofTerm& evidence, std::size_t limit);

// Evidence owns what it restates, so a fact drawn from others holds a copy of
// the evidence of each, and a chain of such facts grows by a factor at every
// link. These bound what one linear step copies and what one search keeps;
// past either the evidence is not built and the goal is left unproven. The
// second is as many nodes as a document of evidence may hold forms.
inline constexpr std::size_t kMaxStepEvidence = std::size_t{1} << 21U;
inline constexpr std::size_t kMaxKeptEvidence = std::size_t{1} << 22U;

// What is left of such a bound.
class EvidenceBudget {
  public:
    explicit EvidenceBudget(std::size_t nodes) : left_(nodes) {}

    // Takes `copies` of `evidence` from what is left, or nothing where they do
    // not fit.
    [[nodiscard]] bool take(const kernel::ProofTerm& evidence, std::size_t copies = 1);

  private:
    std::size_t left_;
};

} // namespace cppl::automation
