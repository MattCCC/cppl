#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"

#include <cstddef>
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
};

class LawSource;
class SearchCache;

// `cache`, when given, is asked for an earlier answer to any goal the first
// strategy does not close, and told every answer a search finds; what it
// recalls is checked by the kernel like any candidate (search_cache.hpp).
[[nodiscard]] std::optional<Evidence> propose(const kernel::Context& context, const kernel::Proposition& goal,
                                              SearchCache* cache = nullptr);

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
//
// `laws`, when given, is asked for evidence of a law no proof is written for and
// no strategy proves. What it offers is checked by the kernel like any candidate
// (law_source.hpp), and a law none of it proves is reported as without it.
[[nodiscard]] std::vector<obligations::ObligationResult> verify(
    const obligations::Program& program, diagnostics::Engine& engine, std::size_t* transitions = nullptr,
    std::vector<std::optional<kernel::ProofTerm>>* accepted = nullptr, SearchCache* cache = nullptr,
    const LawSource* laws = nullptr);

} // namespace cppl::automation
