#pragma once

#include "cppl/driver/trust_report.hpp"
#include "cppl/obligations/trust.hpp"

#include <algorithm>
#include <array>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

// TCB-LAYERS-001, TCB-CORE-010 through TCB-CORE-015. This describes
// dependencies of the assurances in this build. The claims and their
// evidence keep the actual assumptions separate, including unused Laws.
inline constexpr std::string_view kProofAuthority = "cppl_kernel";
inline constexpr std::array<std::string_view, 0> kPrimitiveAxioms{};

struct TrustLayer {
    std::string_view name;
    std::vector<std::string_view> components;
};

[[nodiscard]] inline std::array<TrustLayer, 5> trust_layers(const TrustSummary& summary) {
    TrustLayer logical{"logical",
                       {kProofAuthority, "core_typing", "substitution", "normalization", "arithmetic_certificates",
                        "checker_toolchain", "cxx_standard_library"}};
    TrustLayer correspondence{"correspondence",
                              {"clang_semantics", "bridge", "elaboration", "obligation_construction"}};
    TrustLayer runtime{"runtime", {"erasure_check", "abi_correspondence", "clang_llvm", "target_abi"}};
    TrustLayer reuse{"artifact_reuse", {"evidence_encoding", "semantic_identity", "claim_inventory"}};
    TrustLayer reporting{"reporting", {"verdict", "trust_closure", "claim_provenance", "report_rendering"}};

    if (summary.memory_safety && summary.memory_safety->decided) {
        correspondence.components.emplace_back("memory_profile_lowering");
        correspondence.components.emplace_back("resource_checker");
    }
    if (!summary.runtime_sites.empty() || std::ranges::any_of(summary.claims, obligations::rests_on_runtime_checks) ||
        std::ranges::any_of(summary.imports,
                            [](const obligations::ImportedDependency& record) { return !record.runtime.empty(); }))
        runtime.components.emplace_back("runtime_validation");
    if (std::ranges::any_of(summary.claims, obligations::rests_on_library_models) ||
        std::ranges::any_of(summary.imports,
                            [](const obligations::ImportedDependency& record) { return !record.models.empty(); }))
        correspondence.components.emplace_back("library_models");
    if (summary.interfaces_imported != 0 || !summary.imports.empty())
        reuse.components.emplace_back("interface_reader");
    if (!summary.imports.empty()) {
        reuse.components.emplace_back("contract_provenance");
        reuse.components.emplace_back("implementation_binding");
        if (summary.link && summary.link->loaded != 0)
            runtime.components.emplace_back("loaded_library_identity");
    }
    return {std::move(logical), std::move(correspondence), std::move(runtime), std::move(reuse), std::move(reporting)};
}

} // namespace cppl::driver::detail
