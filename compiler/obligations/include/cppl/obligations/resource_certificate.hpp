#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/state.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <vector>

// The producer of a function's resource certificate (SPEC.md MEM-016 to
// MEM-022, MEM-047 to MEM-052; RFC 0031 MSP-035, MSP-048).
//
// It takes the modeled program a body was lowered to and builds, node by node,
// the proof the checker asks of it: each node's input, the chunk its rule
// takes, how each proposition its rule owes is met, and the ghost steps of each
// edge. It builds them through the checker's own rules (`derive_node`,
// `derive_edge`, `arrive`), so a certificate is made against the rules it is
// checked by; the checker trusts none of it and derives everything again.
//
// Where routes meet, the lowering planned what each object's contents are:
// one version where every route gives them the same one, and otherwise a join
// version no write, beginning or end establishes. Each arriving edge revises
// its chunks to those versions, and forgets the initialization of an object
// that is initialized on some routes only; nothing else is given up there but
// the facts of objects no longer live and the context, which no rule of the
// programs lowered so far needs.
//
// A proposition a rule owes that the node's context does not hold is cited as
// an evidence obligation: the closure of it the checker builds (`closure`),
// returned in order for the compilation to prove. A certificate whose
// obligations the kernel has not proven is not evidence of anything.
namespace cppl::obligations {

// The leaves [lo, hi) of a region one planned chunk covers (SPEC.md MEM-057).
struct PlannedLeaves {
    std::uint32_t lo = 0;
    std::uint32_t hi = 0;

    friend bool operator==(const PlannedLeaves&, const PlannedLeaves&) = default;
};

// What a node's input holds of one automatic object, as the lowering planned
// it: the region of its storage, its objects' state and the version of their
// contents (SPEC.md MEM-048, MEM-050). An array whose elements are followed
// as runs is planned as one chunk per run, each with the `leaves` it covers,
// in leaf order; a chunk of all its region's leaves has none (MEM-057).
struct PlannedChunk {
    resource::RegionVar region;
    resource::ObjectState state = resource::ObjectState::Absent;
    resource::Version version;
    std::optional<PlannedLeaves> leaves = std::nullopt;
};

// The ghost steps that bring the chunks `from` holds of each region planned
// by `leaves` to the planned ones: split at every planned bound, initialized
// objects forgotten where the plan has them indeterminate, contents revised
// to the planned version, and the pieces of one planned chunk joined. The
// regions planned without `leaves` are left as they are. A refusal says the
// plan cannot be reached from `from` by the rules of MEM-018.
[[nodiscard]] std::expected<std::vector<resource::GhostStep>, std::string> layout_steps(
    const resource::ResourceState& from, std::span<const PlannedChunk> plan);

// The propositions a produced certificate cites as evidence, in the order of
// its `FromEvidence` positions from the first one given.
struct ProducedCertificate {
    std::vector<kernel::Proposition> obligations;
};

// Produces the node and edge proofs of `document.functions[function]`, whose
// program is already in place, from `plan`, one entry per node: the objects
// live at the node's entry. `first_obligation` is the position the first
// cited obligation will have in the evidence document. A refusal is the
// checker's rule that could not be met, naming the node or edge; it says the
// program's memory safety is not established, never that it is unsafe.
// Where a rule refuses an access whose objects an earlier `End` ended or
// whose storage a `Release` released, and `lapse` is given, it receives that
// node, as the checker finds it (`resource::lapse`): for diagnostics alone.
[[nodiscard]] std::expected<ProducedCertificate, std::string> produce_certificate(
    resource::Certificate& document, const kernel::Context& definitions, std::size_t function,
    std::span<const std::vector<PlannedChunk>> plan, std::uint32_t first_obligation,
    std::optional<resource::Lapse>* lapse = nullptr);

} // namespace cppl::obligations
