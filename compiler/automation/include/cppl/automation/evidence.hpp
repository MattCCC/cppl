#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <cstddef>
#include <limits>
#include <optional>
#include <string>
#include <vector>

namespace cppl::automation {

// Candidate evidence for a goal, together with the strategy that produced it.
//
// This layer proposes; it does not decide. Whatever it returns is handed to the
// kernel, and the kernel's answer is the result (AGENTS.md 19, TRUST.md 6).
struct Evidence {
    kernel::ProofTerm proof;
    std::string strategy;
    // The kernel's acceptance of `proof` for the goal it was proposed for, where
    // it was put to the kernel and accepted.
    std::optional<kernel::Acceptance> acceptance = std::nullopt;
    // What the search tried where no candidate holds, for the diagnostic of
    // the refused goal; it decides nothing.
    std::vector<std::string> notes = {};
};

class SearchCache;

// How much one goal's search may do before it gives up. The compiler searches
// with the defaults. A caller that tries very many goals, each for a short
// time, asks for less: it is then offered fewer proofs and no other ones.
struct Effort {
    // The systems of linear arithmetic the search may put to the refutation
    // search. Each is answered within fixed bounds of its own, so this bounds
    // what the whole search spends there.
    std::size_t refutations = std::numeric_limits<std::size_t>::max();
};

// `cache`, when given, is asked for an earlier answer to any goal the first
// strategy does not close, and told every answer a search finds; what it
// recalls is checked by the kernel like any candidate (search_cache.hpp).
[[nodiscard]] std::optional<Evidence> propose(const kernel::Context& context, const kernel::Proposition& goal,
                                              SearchCache* cache = nullptr, Effort effort = {});

// Submits every obligation to the kernel and records what came back.
//
// `transitions`, when given, receives the number of search steps composing the
// evidence took. The count is deterministic: the same program always costs the
// same, on any machine. A search that cannot make progress stops rather than
// continuing, so composition terminates on every input and never reads evidence
// that was not established.
//
// `accepted`, when given, receives one entry per result: the proof term the
// kernel accepted for a PROVEN result, exactly as it was submitted, and nothing
// for any other, so that the evidence can be written out and checked again
// (artifact::write_evidence).
//
// `cache`, when given, is offered to every search (propose). It changes how
// long a search takes and nothing about its result.
[[nodiscard]] std::vector<obligations::ObligationResult> verify(
    const obligations::Program& program, diagnostics::Engine& engine, std::size_t* transitions = nullptr,
    std::vector<std::optional<kernel::ProofTerm>>* accepted = nullptr, SearchCache* cache = nullptr);

} // namespace cppl::automation
