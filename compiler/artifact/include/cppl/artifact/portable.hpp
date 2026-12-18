#pragma once

#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::artifact {

// Evidence for one goal, written so that another compilation can put it to its
// own kernel: an entry of the proof-search cache (proof_cache.hpp), and a law
// another translation unit proved (interface.hpp).
//
// A compilation numbers its definitions in the order it admits them, so what
// else a unit defines, and where, changes the number of a definition and
// nothing of what it means. Here a definition is numbered by where the goal
// first reaches it, each after the ones it calls, and one only the premises or
// the proof reach after those. A text is therefore the same whichever
// compilation asks, and changes with everything the goal depends on and with
// nothing else.
//
// The text is a proof evidence document of exactly one obligation, which
// `cppl-recheck` checks like any other. To a reader it is untrusted input:
// reading establishes only that it is, byte for byte, the text this compiler
// writes for the goal asked, under the definitions the reader has, with the
// premises and the proof it holds. Whether that proof proves the goal is
// decided by the kernel of whoever asks, never here.
struct PortableEvidence {
    // What the obligation says it is. Compared by whoever knows what it should
    // say; never believed.
    std::string id;
    std::string origin;
    std::string subject;
    // What the proof supposes, the first outermost, by the name its writer gives
    // it. A reader uses the proof only where it makes each of these assumptions
    // itself.
    std::vector<EvidencePremise> premises;
    std::string strategy;
    kernel::ProofTerm proof;
};

// The definitions of `context` that `goal`, and `proof` when given, depend on:
// each one either calls, and each one those call in turn, in the order of their
// portable numbers, which is an order each can be admitted in. Nothing when one
// of them is not in the context: a dependency that cannot be named is never
// reuse's to assume (TRUST.md TCB-CACHE-004).
[[nodiscard]] std::optional<std::vector<kernel::Definition>> portable_dependencies(const kernel::Context& context,
                                                                                   const kernel::Proposition& goal,
                                                                                   const kernel::ProofTerm* proof);

// The text of the question `goal` asks under `context`, with no answer: what an
// identity of the goal by content is taken over. Nothing when a dependency is
// missing.
[[nodiscard]] std::optional<std::string> portable_question(const kernel::Context& context,
                                                           const kernel::Proposition& goal);

// The same question and the local definition numbers in portable order.
// The search key needs both, so obtain them from one dependency walk.
struct SearchQuestion {
    std::string text;
    std::vector<std::uint32_t> definitions;
};

// For reporting only. Hash a single canonical portable judgment, without
// source coordinates, display IDs or strategy names. Include definitions
// reached only by premises or the proof, in the same order as in the hash.
struct EvidenceIdentity {
    source::Digest digest;
    std::vector<std::string> definitions;
};
[[nodiscard]] std::optional<EvidenceIdentity> evidence_identity(const kernel::Context& context,
                                                                const EvidenceObligation& entry);
[[nodiscard]] std::optional<SearchQuestion> search_question(const kernel::Context& context,
                                                            const kernel::Proposition& goal);

// The text of `evidence` for `goal` under `context`. Nothing when a dependency
// is missing, or when no reader would accept the text.
[[nodiscard]] std::optional<std::string> write_portable(const kernel::Context& context, const kernel::Proposition& goal,
                                                        const PortableEvidence& evidence);

// A proof-search answer has no premises or subject. Borrow its proof
// directly from the search, even if it is too large to record.
[[nodiscard]] std::optional<std::string> write_portable_answer(const kernel::Context& context,
                                                               const kernel::Proposition& goal, std::string_view id,
                                                               std::string_view origin, std::string_view strategy,
                                                               const kernel::ProofTerm& proof);
[[nodiscard]] std::optional<std::string> write_portable_answer(const kernel::Context& context,
                                                               const kernel::Proposition& goal, std::string_view id,
                                                               std::string_view origin, std::string_view strategy,
                                                               const kernel::ProofTerm& proof, std::size_t limit);

// The evidence `text` holds for `goal` under `context`, its premises and proof
// in the numbers `context` gives their definitions, or why it is not evidence
// for that goal there: the text is malformed, holds other than one proof, is of
// another goal, kernel or core, or depends on a definition that `context` lacks
// or states otherwise.
[[nodiscard]] std::expected<PortableEvidence, std::string> read_portable(std::string_view text,
                                                                         const kernel::Context& context,
                                                                         const kernel::Proposition& goal);

} // namespace cppl::artifact
