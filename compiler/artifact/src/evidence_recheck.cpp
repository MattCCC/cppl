#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"

#include <algorithm>
#include <string>
#include <utility>

namespace cppl::artifact {

bool Recheck::passed() const {
    return !refused.has_value() && std::ranges::none_of(obligations, [](const RecheckedObligation& obligation) {
        return obligation.status == RecheckStatus::Rejected;
    });
}

Recheck recheck(const EvidenceDocument& document) {
    Recheck result;
    // Another kernel or core may give the same terms another meaning, so a
    // document is checked only by the ones that accepted it (TRUST.md
    // TCB-VERSION-*).
    if (document.kernel != kernel::kKernelVersion) {
        result.refused = "the evidence was accepted by kernel '" + document.kernel + "', and this one is '" +
                         std::string(kernel::kKernelVersion) + "'";
        return result;
    }
    if (document.core != kernel::kFormalCoreVersion) {
        result.refused = "the evidence was accepted under core '" + document.core + "', and this one is '" +
                         std::string(kernel::kFormalCoreVersion) + "'";
        return result;
    }

    kernel::Context& context = result.context;
    for (const kernel::Definition& definition : document.definitions) {
        if (const auto admitted = context.define(definition); !admitted) {
            result.refused = "the kernel refused definition " + std::to_string(definition.id.value) + " '" +
                             definition.name + "': " + admitted.error().detail;
            return result;
        }
    }

    result.obligations.reserve(document.obligations.size());
    for (const EvidenceObligation& obligation : document.obligations) {
        RecheckedObligation checked;
        if (!obligation.proof.has_value()) {
            // An explicit assumption is checked against nothing. It names no
            // premise of its own; one that did would be claiming a proof.
            if (obligation.premises.empty()) {
                checked.status = RecheckStatus::Trusted;
            } else {
                checked.detail = "an explicit assumption is recorded as resting on premises";
            }
            result.obligations.push_back(std::move(checked));
            continue;
        }
        // A claim resting on a premise is reported with the premise's name,
        // so a premise with none is one the verdict could not name.
        if (std::ranges::any_of(obligation.premises,
                                [](const EvidencePremise& premise) { return premise.name.empty(); })) {
            checked.detail = "a premise it rests on has no name";
            result.obligations.push_back(std::move(checked));
            continue;
        }
        const kernel::Proposition proposition = checked_proposition(obligation);
        const kernel::CheckResult accepted =
            kernel::check(context, proposition, *obligation.proof, kernel::CoreLimits{});
        if (!accepted.has_value()) {
            checked.detail = accepted.error().detail;
        } else if (!accepted->matches_context(context)) {
            checked.detail = "the kernel acceptance belongs to another context revision";
        } else if (!(accepted->proposition() == proposition)) {
            checked.detail = "the kernel accepted a different proposition than the obligation states";
        } else {
            checked.status = obligation.premises.empty() ? RecheckStatus::Proven : RecheckStatus::ProvenRelative;
        }
        result.obligations.push_back(std::move(checked));
    }
    return result;
}

} // namespace cppl::artifact
