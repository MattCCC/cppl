// The proof evidence reader and the recheck (TRUST.md "Independent
// rechecking"): every document cppl-recheck reads comes from a file anyone may
// have written.
//
// Each input is read twice: as it is, and as the body of a document whose
// header names this kernel and core, so the search reaches the definitions and
// proofs behind the header and puts them to the kernel instead of stopping at a
// version mismatch.
//
// Properties: the reader refuses with a reason or accepts only canonical text,
// which reads back the same; and the recheck of what it accepts gives one
// verdict per obligation, never PROVEN without a proof the kernel accepted and
// never TRUSTED for an obligation that carries a proof.

#include "cppl/artifact/evidence.hpp"

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/testing/fuzz.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>

namespace {

void check(const std::string& text) {
    using cppl::testing::fuzz::require;
    namespace artifact = cppl::artifact;

    const auto read = artifact::read_evidence(text);
    if (!read) {
        require(!read.error().empty(), "a refusal says why");
        return;
    }
    require(artifact::write_evidence(*read) == text, "only canonical text is accepted");

    const artifact::Recheck result = artifact::recheck(*read);
    if (result.refused) {
        require(result.obligations.empty() && !result.passed(), "a refused document has no verdicts and fails");
        return;
    }
    require(result.obligations.size() == read->obligations.size(), "one verdict per obligation");
    cppl::kernel::Context context;
    for (const cppl::kernel::Definition& definition : read->definitions) {
        require(context.define(definition).has_value(), "a document whose definition is refused is refused");
    }
    for (std::size_t index = 0; index < result.obligations.size(); ++index) {
        const artifact::EvidenceObligation& obligation = read->obligations[index];
        switch (result.obligations[index].status) {
            case artifact::RecheckStatus::Proven:
            case artifact::RecheckStatus::ProvenRelative:
                require(obligation.proof.has_value(), "PROVEN only with a proof");
                require((result.obligations[index].status == artifact::RecheckStatus::ProvenRelative) ==
                            !obligation.premises.empty(),
                        "RELATIVE exactly when the proof rests on a premise");
                require(
                    std::ranges::none_of(obligation.premises,
                                         [](const artifact::EvidencePremise& premise) { return premise.name.empty(); }),
                    "never proven relative to a premise with no name");
                require(obligation.proof.has_value() &&
                            cppl::kernel::check(context, artifact::checked_proposition(obligation), *obligation.proof,
                                                cppl::kernel::CoreLimits{})
                                .has_value(),
                        "PROVEN only when the kernel accepts the proof");
                break;
            case artifact::RecheckStatus::Trusted:
                require(!obligation.proof.has_value() && obligation.premises.empty(),
                        "TRUSTED only for an assumption that names no proof and no premise");
                break;
            case artifact::RecheckStatus::Rejected:
                require(!result.passed(), "a rejection fails the recheck");
                break;
        }
    }
}

} // namespace

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    const std::string input = cppl::testing::fuzz::text({data, size});
    check(input);
    const std::string kernel(cppl::kernel::kKernelVersion);
    const std::string core(cppl::kernel::kFormalCoreVersion);
    check("(cppl-evidence 1\n(kernel " + std::to_string(kernel.size()) + ":" + kernel + ")\n(core " +
          std::to_string(core.size()) + ":" + core + ")\n" + input);
    return 0;
}
