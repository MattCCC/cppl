#include "resource_gate.hpp"

#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#ifdef CPPL_CAPTURE_REPLAY
#include "cppl/obligations/replay_observation.hpp"
#endif
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "evidence_io.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver::detail {
namespace {

// Keep this first producer within the logical kernel's closure/term depth
// and the evidence reader's bounds. A larger program is not certified by
// skipping a node or truncating its obligations.
constexpr std::size_t kMaxStandaloneNodes = 512;
constexpr std::size_t kMaxStandaloneLogical = 96;
constexpr std::size_t kMaxStandaloneObligations = 2048;
constexpr std::size_t kMaxStandaloneLive = 128;

using Plan = std::vector<std::vector<obligations::PlannedChunk>>;

bool digest_spelling(std::string_view digest) {
    return digest.size() == 64 && std::ranges::all_of(digest, [](char value) {
               return (value >= '0' && value <= '9') || (value >= 'a' && value <= 'f');
           });
}

std::string implementation_of(std::string_view runtime_digest, std::string_view configuration,
                              std::string_view symbol) {
    source::Hasher identity;
    identity.update_field("cppl-compile-local-resource-v1");
    identity.update_field(runtime_digest);
    identity.update_field(configuration);
    identity.update_field(symbol);
    return identity.finish().to_hex();
}

std::expected<Plan, std::string> plan_of(const clangbridge::ResourceProgram& lowered) {
    const auto& program = lowered.program;
    if (program.nodes.empty() || program.nodes.size() > kMaxStandaloneNodes ||
        program.logical.size() > kMaxStandaloneLogical || lowered.live.size() != program.nodes.size() ||
        lowered.locations.size() != program.nodes.size()) {
        return std::unexpected("the standalone resource graph exceeds its bounds or has an incomplete node inventory");
    }
    if (!program.callees.empty() || program.contract.origin != resource::SummaryOrigin::Checked ||
        program.contract.pointer_parameters != 0 || program.contract.pointer_results != 0 ||
        program.contract.fresh_regions != 0 || program.contract.regions != 0 ||
        !program.contract.logical_parameters.empty() || !program.contract.ghost_parameters.empty() ||
        !program.contract.preconditions.empty() || !program.contract.normal.facts.empty() ||
        !program.contract.live.empty() ||
        (program.contract.exceptional.has_value() && !(*program.contract.exceptional == resource::Outcome{})) ||
        !(program.contract.pre == resource::ResourceState{}) ||
        !(program.contract.normal.state == resource::ResourceState{})) {
        return std::unexpected("a standalone resource certificate cannot rest on a callee or a contract assumption");
    }
    // Do not admit additional resource operations merely because a future
    // lowering learns to produce them. This compile-local gate has no source
    // contract or call correspondence yet. Dynamic storage is admitted as
    // `new` and `delete` of one scalar, whose allocation alone may exit by an
    // exception, which leaves holding nothing (MEM-056).
    for (const resource::Node& node : program.nodes) {
        const auto& op = node.operation;
        const auto* acquire = std::get_if<resource::Acquire>(&op);
        const bool dynamic = acquire != nullptr && acquire->storage == resource::StorageKind::Dynamic &&
                             acquire->form == resource::ReleaseForm::DeleteScalar && acquire->deallocator.empty();
        if (acquire != nullptr) {
            const bool automatic = acquire->storage == resource::StorageKind::Automatic &&
                                   acquire->form == resource::ReleaseForm::ScopeEnd && !acquire->may_return_null;
            if (!automatic && !dynamic) {
                return std::unexpected("the standalone slice admits automatic storage and scalar 'new' only");
            }
        } else if (const auto* release = std::get_if<resource::Release>(&op)) {
            if ((release->form != resource::ReleaseForm::ScopeEnd &&
                 release->form != resource::ReleaseForm::DeleteScalar) ||
                !release->deallocator.empty()) {
                return std::unexpected("the standalone slice releases automatic storage at scope exit and scalar "
                                       "'new' by 'delete' only");
            }
        } else if (!std::holds_alternative<resource::Unwind>(op) && !std::holds_alternative<resource::Terminate>(op) &&
                   !std::holds_alternative<resource::Assign>(op) && !std::holds_alternative<resource::Branch>(op) &&
                   !std::holds_alternative<resource::TestNull>(op) && !std::holds_alternative<resource::Begin>(op) &&
                   !std::holds_alternative<resource::Read>(op) && !std::holds_alternative<resource::Write>(op) &&
                   !std::holds_alternative<resource::End>(op) && !std::holds_alternative<resource::Copy>(op) &&
                   !std::holds_alternative<resource::Null>(op) && !std::holds_alternative<resource::Offset>(op) &&
                   !std::holds_alternative<resource::Return>(op)) {
            return std::unexpected(
                "the resource program contains an operation outside the standalone certificate slice");
        }
        if (node.edges.size() > 2 || std::ranges::any_of(node.edges, [&](const resource::Edge& edge) {
                return edge.target >= program.nodes.size() ||
                       (edge.kind == resource::EdgeKind::Exceptional && !dynamic);
            })) {
            return std::unexpected("the standalone resource graph contains an invalid or exceptional edge");
        }
    }
    Plan plan;
    plan.reserve(lowered.live.size());
    for (const auto& live : lowered.live) {
        if (live.size() > kMaxStandaloneLive) {
            return std::unexpected("the standalone resource plan exceeds its live-object bound");
        }
        std::vector<obligations::PlannedChunk> chunks;
        chunks.reserve(live.size());
        for (const auto& object : live) {
            if (object.region.value >= program.regions || object.version.value >= program.versions ||
                std::ranges::any_of(
                    chunks, [&](const obligations::PlannedChunk& chunk) { return chunk.region == object.region; })) {
                return std::unexpected("the standalone resource plan contains a duplicate or out-of-range identity");
            }
            // Guarded resources are held by no chunk until a test opens them
            // (MEM-014, MEM-056).
            if (object.guarded) {
                continue;
            }
            if (object.runs.empty()) {
                chunks.push_back({object.region, object.state, object.version});
                continue;
            }
            // An array's elements, planned run by run; the producer refuses
            // runs that do not follow one another, the checker the rest (MEM-057).
            if (object.runs.size() > kMaxStandaloneLive || chunks.size() + object.runs.size() > kMaxStandaloneLive) {
                return std::unexpected("the standalone resource plan exceeds its live-object bound");
            }
            for (const auto& run : object.runs) {
                if (run.version.value >= program.versions) {
                    return std::unexpected("the standalone resource plan contains an out-of-range identity");
                }
                chunks.push_back({object.region, run.state, run.version, obligations::PlannedLeaves{run.lo, run.hi}});
            }
        }
        plan.push_back(std::move(chunks));
    }
    return plan;
}

std::expected<artifact::EvidenceDocument, std::string> prove_owed(const kernel::Context& context,
                                                                  const obligations::ProducedCertificate& produced,
                                                                  std::string_view symbol,
                                                                  const source::SourceLocation& location) {
    if (produced.obligations.size() > kMaxStandaloneObligations) {
        return std::unexpected("the standalone resource certificate exceeds its obligation bound");
    }
    auto document = no_evidence();
    document.definitions = context.definitions();
    document.obligations.reserve(produced.obligations.size());
    for (std::size_t index = 0; index < produced.obligations.size(); ++index) {
        const auto& goal = produced.obligations[index];
        const auto candidate = automation::propose(context, goal);
        if (!candidate) {
            return std::unexpected("no proof candidate for resource obligation " + std::to_string(index));
        }
        const auto checked = kernel::check(context, goal, candidate->proof, kernel::CoreLimits{});
#ifdef CPPL_CAPTURE_REPLAY
        obligations::observe_auxiliary_check("resource certificate obligation", context, goal, candidate->proof,
                                             location, checked.has_value());
#endif
        if (!checked || !checked->matches_context(context) || !(checked->proposition() == goal)) {
            return std::unexpected("the logical kernel refused resource obligation " + std::to_string(index) + ": " +
                                   (checked ? std::string("mismatched judgment") : checked.error().detail));
        }
        artifact::EvidenceObligation entry;
        entry.id = "resource:" + std::to_string(index);
        entry.origin = "resource certificate obligation";
        entry.subject = std::string(symbol);
        entry.location = {location.file, location.line, location.column};
        entry.strategy = candidate->strategy;
        entry.goal = goal;
        entry.proof = candidate->proof;
        document.obligations.push_back(std::move(entry));
    }
    return document;
}

} // namespace

std::expected<void, std::string> certify_runtime_function(const clangbridge::ResourceProgram& lowered,
                                                          std::string_view runtime_digest,
                                                          std::string_view configuration,
                                                          const source::SourceLocation& location) {
    if (!digest_spelling(runtime_digest) || configuration.empty() || lowered.program.contract.symbol.empty()) {
        return std::unexpected("the runtime resource program lacks its source or semantic identity");
    }
    auto plan = plan_of(lowered);
    if (!plan) {
        return std::unexpected(std::move(plan.error()));
    }
    const kernel::Context context;
    resource::Certificate certificate;
    certificate.binding = {std::string(resource::kResourceCalculusVersion),
                           std::string(kernel::kKernelVersion),
                           std::string(kernel::kFormalCoreVersion),
                           std::string(configuration),
                           {}};
    resource::FunctionCertificate function;
    function.program = lowered.program;
    function.program.contract.implementation =
        implementation_of(runtime_digest, configuration, function.program.contract.symbol);
    certificate.functions.push_back(std::move(function));
    const auto produced = obligations::produce_certificate(certificate, context, 0, *plan, 0);
    if (!produced) {
        return std::unexpected("resource certificate production refused: " + produced.error());
    }
    const auto evidence = prove_owed(context, *produced, lowered.program.contract.symbol, location);
    if (!evidence) {
        return std::unexpected(evidence.error());
    }
    const std::string evidence_text = artifact::write_evidence(*evidence);
    if (evidence_text.size() > artifact::kMaxEvidenceBytes) {
        return std::unexpected("the resource proof evidence exceeds its serialization bound");
    }
    certificate.binding.evidence = artifact::evidence_digest(evidence_text);
    const std::string certificate_text = artifact::write_certificate(certificate);
    if (certificate_text.size() > artifact::kMaxCertificateBytes) {
        return std::unexpected("the resource certificate exceeds its serialization bound");
    }
    // Replay the canonical bytes, rather than treating the producer's node
    // states or its logical proof search results as a memory-safety verdict.
    const auto decoded = artifact::read_certificate(certificate_text);
    if (!decoded) {
        return std::unexpected("resource certificate decoding refused: " + decoded.error());
    }
    if (decoded->functions.size() != 1 || !decoded->imports.empty() || decoded->binding != certificate.binding ||
        !(decoded->functions.front().program == certificate.functions.front().program) ||
        artifact::write_certificate(*decoded) != certificate_text) {
        return std::unexpected("the decoded resource certificate does not preserve this runtime program and evidence");
    }
    const auto verdict = artifact::check_certificate(*decoded, evidence_text);
    if (verdict.assurance != resource::Assurance::Checked || !verdict.assumptions.empty()) {
        return std::unexpected("independent resource checking refused unconditional coverage: " + verdict.refusal);
    }
    return {};
}

} // namespace cppl::driver::detail
