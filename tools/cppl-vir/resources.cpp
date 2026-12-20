#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/json/json.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/source/digest.hpp"
#include "decode.hpp"
#include "resource_link.hpp"
#include "wire.hpp"

#include <algorithm>
#include <string>
#include <string_view>
#include <utility>

namespace cppl::interchange {
namespace {
using json::Array;
using json::Object;
using json::Value;

std::string assumption(resource::Assumption::Kind kind) {
    using Kind = resource::Assumption::Kind;
    switch (kind) {
        case Kind::ImportedSummary:
            return "imported-summary";
        case Kind::AssertedSummary:
            return "asserted-summary";
        case Kind::TrustedBoundary:
            return "trusted-boundary";
        case Kind::RelativeEvidence:
            return "relative-evidence";
    }
    throw json::Error("unknown resource assumption");
}

// Certificate labels are byte strings. Never publish ill-formed JSON or
// collapse two distinct byte strings onto one replacement character.
bool printable(std::string_view text) {
    return std::ranges::all_of(text, [](char c) { return c >= ' ' && c <= '~'; });
}
} // namespace

Output capabilities() {
    Array features;
    for (const auto& feature : detail::features())
        features.emplace_back(feature);
    Array adapters;
#ifdef CPPL_VIR_SOURCE_ADAPTERS
    adapters = {"lower-c",  "lower-cpp", "lower-cppl", "archive-cppl", "bind-c",
                "bind-cpp", "bind-cppl", "ffi-c",      "ffi-cpp"};
#endif
    const Value report =
        Object{{"format", "cppl-vir-capabilities-1"},
               {"module", "cppl-vir-1"},
               {"package", "cppl-vir-package-1"},
               {"kernel", std::string(kernel::kKernelVersion)},
               {"core", std::string(kernel::kFormalCoreVersion)},
               {"verifier", verifier_digest()},
               {"calculus", std::string(resource::kResourceCalculusVersion)},
               {"certificate", std::to_string(artifact::kCertificateVersion)},
               {"resourceLink", "cppl-vir-resource-link-1"},
               {"goals", "cppl-vir-goals-1"},
               {"bundle", "cppl-vir-bundle-2"},
               {"unit", "cppl-vir-unit-1"},
               {"graph", "cppl-vir-graph-1"},
               {"rpc", "2.0"},
               {"abi", "1"},
               {"semantics", semantics()},
               {"capabilities", std::move(features)},
               {"sourceAdapters", std::move(adapters)},
               {"limits", Object{{"moduleBytes", std::to_string(module_limit)},
                                 {"packageBytes", std::to_string(package_limit)},
                                 {"imports", std::to_string(dependency_limit)},
                                 {"rpcBytes", std::to_string(rpc_limit)},
                                 {"bundleBytes", std::to_string(bundle_limit)},
                                 {"identifier", "64"},
                                 {"collection", "64"},
                                 {"declarations", "64"},
                                 {"expressions", "2048"},
                                 {"expressionDepth", "32"},
                                 {"parameters", "16"},
                                 {"preconditions", "8"},
                                 {"branches", "8"},
                                 {"calls", "8"},
                                 {"loopState", "8"},
                                 {"loopDepth", "4"},
                                 {"expandedControlNodes", "64"},
                                 {"variantAlternatives", "8"},
                                 {"loopInvariants", "8"},
                                 {"certificateBytes", std::to_string(artifact::kMaxCertificateBytes)},
                                 {"resourceEvidenceBytes", std::to_string(artifact::kMaxEvidenceBytes)}}}};
    return {true, report.dump()};
}

ResourceUnit replay_resources(std::string_view bytes, std::string_view evidence) {
    auto certificate = artifact::read_certificate(bytes);
    if (!certificate || certificate->functions.empty())
        throw json::Error("expected a canonical nonempty resource certificate");
    // A resource rule can depend on only part of the evidence. Also require
    // the whole logical document to replay, as cppl-recheck does (MEM-021).
    auto logical = artifact::read_evidence(evidence);
    if (!logical || !artifact::recheck(*logical).passed())
        throw json::Error("resource evidence failed kernel replay");
    logical->obligations.clear();
    const auto definitions = source::hash_bytes(artifact::write_evidence(*logical)).to_hex();
    const auto verdict = artifact::check_certificate(*certificate, evidence);
    if (verdict.assurance == resource::Assurance::Rejected)
        throw json::Error(printable(verdict.refusal) ? verdict.refusal : "resource checker rejected certificate");
    const bool conditional = verdict.assurance == resource::Assurance::Conditional;
    if ((!conditional && verdict.assurance != resource::Assurance::Checked) ||
        conditional != !verdict.assumptions.empty())
        throw json::Error("inconsistent resource assumption inventory");

    Array assumptions;
    for (const auto& entry : verdict.assumptions) {
        if (!printable(entry.name) || !printable(entry.function))
            throw json::Error("non-printable resource assumption");
        assumptions.emplace_back(
            Object{{"kind", assumption(entry.kind)}, {"name", entry.name}, {"function", entry.function}});
    }
    Array functions;
    for (const auto& function : certificate->functions) {
        const auto& contract = function.program.contract;
        if (!printable(contract.symbol) || !printable(contract.implementation))
            throw json::Error("non-printable resource identity");
        functions.emplace_back(Object{{"symbol", contract.symbol}, {"implementation", contract.implementation}});
    }
    const auto& binding = certificate->binding;
    if (!printable(binding.configuration))
        throw json::Error("non-printable resource configuration");
    const Value result = Object{{"format", "cppl-vir-resources-1"},
                                {"success", true},
                                {"scope", "submitted-certificate-only"},
                                {"sourceCorrespondence", "UNVERIFIED"},
                                {"assurance", conditional ? "CONDITIONAL" : "CHECKED"},
                                {"certificateDigest", source::hash_bytes(bytes).to_hex()},
                                {"evidenceDigest", binding.evidence},
                                {"kernel", binding.kernel},
                                {"core", binding.core},
                                {"calculus", binding.calculus},
                                {"configuration", binding.configuration},
                                {"functions", std::move(functions)},
                                {"assumptions", std::move(assumptions)}};
    return {std::move(*certificate), result, definitions};
}

Output resources(std::string_view bytes, std::string_view evidence) {
    return {true, replay_resources(bytes, evidence).report.dump()};
}

} // namespace cppl::interchange
