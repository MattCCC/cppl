#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/json/json.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/verifier_semantics.hpp"
#include "decode.hpp"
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
    adapters = {"lower-c", "lower-cpp", "lower-cppl", "archive-cppl"};
#endif
    const Value report =
        Object{{"format", "cppl-vir-capabilities-1"},
               {"module", "cppl-vir-1"},
               {"package", "cppl-vir-package-1"},
               {"kernel", std::string(kernel::kKernelVersion)},
               {"core", std::string(kernel::kFormalCoreVersion)},
               {"verifier", source::Digest{driver::kVerifierSemanticsDigest}.to_hex()},
               {"calculus", std::string(resource::kResourceCalculusVersion)},
               {"certificate", std::to_string(artifact::kCertificateVersion)},
               {"semantics", semantics()},
               {"capabilities", std::move(features)},
               {"sourceAdapters", std::move(adapters)},
               {"limits", Object{{"moduleBytes", std::to_string(module_limit)},
                                 {"packageBytes", std::to_string(package_limit)},
                                 {"imports", std::to_string(dependency_limit)},
                                 {"certificateBytes", std::to_string(artifact::kMaxCertificateBytes)},
                                 {"resourceEvidenceBytes", std::to_string(artifact::kMaxEvidenceBytes)}}}};
    return {true, report.dump()};
}

Output resources(std::string_view bytes, std::string_view evidence) {
    const auto certificate = artifact::read_certificate(bytes);
    if (!certificate || certificate->functions.empty())
        return refusal({"expected a canonical nonempty resource certificate"});
    // A resource rule can depend on only part of the evidence. Also require
    // the whole logical document to replay, as cppl-recheck does (MEM-021).
    const auto logical = artifact::read_evidence(evidence);
    if (!logical || !artifact::recheck(*logical).passed())
        return refusal({"resource evidence failed kernel replay"});
    const auto verdict = artifact::check_certificate(*certificate, evidence);
    if (verdict.assurance == resource::Assurance::Rejected)
        return refusal({printable(verdict.refusal) ? verdict.refusal : "resource checker rejected certificate"});
    const bool conditional = verdict.assurance == resource::Assurance::Conditional;
    if ((!conditional && verdict.assurance != resource::Assurance::Checked) ||
        conditional != !verdict.assumptions.empty())
        return refusal({"inconsistent resource assumption inventory"});

    Array assumptions;
    for (const auto& entry : verdict.assumptions) {
        if (!printable(entry.name) || !printable(entry.function))
            return refusal({"non-printable resource assumption"});
        assumptions.emplace_back(
            Object{{"kind", assumption(entry.kind)}, {"name", entry.name}, {"function", entry.function}});
    }
    Array functions;
    for (const auto& function : certificate->functions) {
        const auto& contract = function.program.contract;
        if (!printable(contract.symbol) || !printable(contract.implementation))
            return refusal({"non-printable resource identity"});
        functions.emplace_back(Object{{"symbol", contract.symbol}, {"implementation", contract.implementation}});
    }
    const auto& binding = certificate->binding;
    if (!printable(binding.configuration))
        return refusal({"non-printable resource configuration"});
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
    return {true, result.dump()};
}

} // namespace cppl::interchange
