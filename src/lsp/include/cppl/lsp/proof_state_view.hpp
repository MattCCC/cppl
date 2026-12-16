#pragma once

#include "cppl/lsp/document.hpp"
#include "cppl/lsp/protocol.hpp"

#include <cstddef>
#include <optional>

namespace cppl::lsp {

// The proof state at the statement whose keyword is at `offset`: what stands
// and what is left to prove where the statement is written, then what the
// statement leaves.
//
// The states are the ones generation recorded while it built the proof's
// evidence (obligations::ProofTrace), the same `cppl explain` prints. They
// decide nothing: a statement is said to close its goal only in a proof the
// kernel accepted, and otherwise only to offer evidence for it (TRUST.md 5.1).
//
// `std::nullopt` when no proof statement's keyword is there, when no state was
// recorded for it, or when the buffer has changed since it was verified.
[[nodiscard]] std::optional<Hover> proof_state_hover(const Document& document, std::size_t offset);

} // namespace cppl::lsp
