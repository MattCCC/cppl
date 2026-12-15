#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {

std::string evidence_digest(std::string_view text) {
    return source::hash_bytes(text).to_hex();
}

resource::Evidence certificate_evidence(std::string_view text, const EvidenceDocument& document,
                                        const Recheck& rechecked) {
    resource::Evidence evidence;
    evidence.digest = evidence_digest(text);
    // Evidence the kernel could not check names no definitions, and the
    // checker refuses every certificate bound to it (MEM-021).
    if (rechecked.refused.has_value() || rechecked.obligations.size() != document.obligations.size()) {
        return evidence;
    }
    evidence.context = &rechecked.context;
    evidence.obligations.reserve(document.obligations.size());
    for (std::size_t index = 0; index < document.obligations.size(); ++index) {
        const EvidenceObligation& obligation = document.obligations[index];
        resource::EvidenceEntry entry;
        entry.goal = obligation.goal;
        switch (rechecked.obligations[index].status) {
            case RecheckStatus::Proven:
                entry.status = resource::EvidenceEntry::Status::Proven;
                break;
            case RecheckStatus::ProvenRelative:
                entry.status = resource::EvidenceEntry::Status::ProvenRelative;
                for (const EvidencePremise& premise : obligation.premises) {
                    entry.premises.push_back(premise.name);
                }
                break;
            case RecheckStatus::Trusted:
            case RecheckStatus::Rejected:
                entry.status = resource::EvidenceEntry::Status::Unproven;
                break;
        }
        evidence.obligations.push_back(std::move(entry));
    }
    return evidence;
}

std::vector<resource::Summary> library_catalog(const resource::Certificate& certificate) {
    std::vector<resource::models::SpecializationKey> keys;
    for (const resource::Summary& imported : certificate.imports) {
        if (imported.origin != resource::SummaryOrigin::Asserted) {
            continue;
        }
        if (std::optional<resource::models::SpecializationKey> key =
                resource::models::parse_key(imported.implementation);
            key.has_value()) {
            keys.push_back(std::move(*key));
        }
    }
    return resource::models::library_summaries(certificate.binding.configuration, keys);
}

resource::Verdict check_certificate(const resource::Certificate& certificate, std::string_view text) {
    const auto document = read_evidence(text);
    if (!document) {
        return {resource::Assurance::Rejected, {}, "MEM-021: invalid bound logical evidence: " + document.error()};
    }
    const auto rechecked = recheck(*document);
    if (rechecked.refused || rechecked.obligations.size() != document->obligations.size()) {
        return {resource::Assurance::Rejected,
                {},
                "MEM-021: the bound logical evidence could not be replayed: " +
                    rechecked.refused.value_or("incomplete logical evidence inventory")};
    }
    return resource::check(certificate, certificate_evidence(text, *document, rechecked), library_catalog(certificate));
}

resource::Verdict check_certificate(const resource::Certificate& certificate, std::string_view text,
                                    const EvidenceDocument& /*document*/, const Recheck& /*rechecked*/) {
    return check_certificate(certificate, text);
}

} // namespace cppl::artifact
