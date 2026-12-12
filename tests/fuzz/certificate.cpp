// The resource certificate reader and the independent resource checker
// (TRUST.md 15.1): every certificate cppl-recheck --resource reads comes from a
// file anyone may have written.
//
// Each input is read twice: as it is, and as the body of a certificate whose
// header names this calculus, kernel and core and the evidence it is checked
// with, so the search reaches the functions behind the header and puts them to
// the checker instead of stopping at the binding.
//
// Properties: the reader refuses with a reason or accepts only canonical text,
// which reads back the same; and the checker's verdict on what it accepts is
// consistent: a rejection says why, an acceptance does not, a checked verdict
// rests on nothing and a conditional one names what it rests on.

#include "cppl/artifact/certificate.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/fuzz.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

namespace {

// The digest every certificate the search writes binds.
const std::string kDigest(64, '0');

std::string spelled(std::string_view text) {
    return std::to_string(text.size()) + ":" + std::string(text);
}

void check(const std::string& text) {
    using cppl::testing::fuzz::require;
    namespace artifact = cppl::artifact;
    namespace resource = cppl::resource;

    const auto read = artifact::read_certificate(text);
    if (!read) {
        require(!read.error().empty(), "a refusal says why");
        return;
    }
    require(artifact::write_certificate(*read) == text, "only canonical text is accepted");

    const cppl::kernel::Context definitions;
    const resource::Evidence evidence{kDigest, &definitions, {}};
    const resource::Verdict verdict = resource::check(*read, evidence);
    switch (verdict.assurance) {
        case resource::Assurance::Rejected:
            require(!verdict.refusal.empty(), "a rejection says why");
            break;
        case resource::Assurance::Checked:
            require(verdict.refusal.empty() && verdict.assumptions.empty(), "a checked verdict rests on nothing");
            break;
        case resource::Assurance::Conditional:
            require(verdict.refusal.empty() && !verdict.assumptions.empty(),
                    "a conditional verdict names what it rests on");
            break;
    }
}

} // namespace

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    const std::string input = cppl::testing::fuzz::text({data, size});
    check(input);
    check("(cppl-resource-certificate 1\n(binding " + spelled(cppl::resource::kResourceCalculusVersion) + " " +
          spelled(cppl::kernel::kKernelVersion) + " " + spelled(cppl::kernel::kFormalCoreVersion) + " " +
          spelled("std=c++20") + " " + spelled(kDigest) + ")\n" + input);
    return 0;
}
