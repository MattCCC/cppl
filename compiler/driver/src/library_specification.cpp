#include "library_specification.hpp"

#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "cppl/source/representation.hpp"
#include "pipeline.hpp"
#include "target.hpp"

#include <algorithm>
#include <array>
#include <optional>
#include <string>
#include <string_view>

namespace cppl::driver::detail {

resource::models::LibraryMacros library_definitions(std::string_view dump) {
    resource::models::LibraryMacros macros;
    macros.cplusplus = defined_value(dump, "__cplusplus");
    macros.glibcxx_release = defined_value(dump, "_GLIBCXX_RELEASE");
    macros.glibcxx_debug = defined_value(dump, "_GLIBCXX_DEBUG");
    macros.glibcxx_cxx11_abi = defined_value(dump, "_GLIBCXX_USE_CXX11_ABI");
    macros.libcpp_version = defined_value(dump, "_LIBCPP_VERSION");
    macros.libcpp_abi_version = defined_value(dump, "_LIBCPP_ABI_VERSION");
    macros.msvc_stl_version = defined_value(dump, "_MSVC_STL_VERSION");
    return macros;
}

// SPEC: STDMODEL-001, STDMODEL-018. The public summaries describe the
// standard. Record separately which libc++ release is assumed to implement
// them. The usual fixed point and exported interfaces carry both dependencies.
std::optional<std::string> bind_library_specification(const PipelineRequest& request, obligations::Program& program) {
    const auto uses_library = [](const obligations::ContractVerification& contract) {
        return !contract.imported && !contract.library_models.empty();
    };
    if (!std::ranges::any_of(program.contracts, uses_library))
        return std::nullopt;
    if (!request.library_macros)
        return "the unit's library configuration is unavailable";
    const auto dump = request.library_macros();
    if (!dump)
        return dump.error();
    const auto macros = library_definitions(*dump);
    if (!macros.libcpp_version && !macros.libcpp_abi_version) {
        if (std::ranges::find(request.clang_arguments, "-stdlib=libc++") != request.clang_arguments.end())
            return "the selected libc++ headers do not state a release and ABI";
        return std::nullopt;
    }
    const auto release = resource::models::libcxx_release(macros);
    if (!release)
        return release.error();
    using K = source::RepresentationKind;
    constexpr std::array releases{K::Libcxx16, K::Libcxx17, K::Libcxx18, K::Libcxx19,
                                  K::Libcxx20, K::Libcxx21, K::Libcxx22};
    static_assert(resource::models::kOldestLibcxx == 16 &&
                  releases.size() == resource::models::kNewestLibcxx - resource::models::kOldestLibcxx + 1);
    const auto binding = releases[*release - resource::models::kOldestLibcxx];
    for (auto& contract : program.contracts) {
        if (uses_library(contract))
            contract.library_models.push_back(binding);
    }
    return std::nullopt;
}

} // namespace cppl::driver::detail
