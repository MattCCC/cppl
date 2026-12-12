#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <string>
#include <string_view>
#include <utility>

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

} // namespace cppl::artifact
