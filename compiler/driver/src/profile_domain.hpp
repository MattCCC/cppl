#pragma once

// How a build under a memory safety profile assembles its domain and decides
// its claim (RFC 0031 MSP-041 to MSP-044): each unit's runtime-bearing
// definitions, what the units declare and import, and what the command links.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/clang/runtime_domain.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/memory_safety.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/trust_report.hpp"
#include "profile_inputs.hpp"
#include "resource_contracts.hpp"

#include <filesystem>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

// Adds the runtime-bearing definitions of one compiled unit to `domain`:
// `analyzed` is its runtime program or preprocessed text, and `unsafe` the
// unsafe boundaries its C++L declares. A nonempty runtime digest binds the
// exact erased file the driver will compile; only then can the standalone
// resource gate establish coverage. A unit the scan cannot analyze is excluded.
// The library model configuration is recorded independently (STDOBL-063).
// `inputs.resource_contracts` are the summaries derived from what the unit's
// verified definitions state of resources, which the gate ties to their
// runtime definitions (SPEC.md MEM-059). `inputs.terminating` is what the
// unit's ordinary verification established of its verified definitions'
// loops, which the admission of a modeled program that may iterate requires
// (SPEC.md MEM-060).
void scan_unit(const Options& options, const Input& input, const std::string& analyzed,
               const std::vector<UnsafeBoundary>& unsafe, Domain& domain, std::string_view runtime_digest,
               BoundaryScan* boundaries, const ProfileInputs& inputs = {});

// Adds what the units declare or import that a claim may rest on (MSP-025,
// MSP-043), and what the command adds that the domain cannot account for:
// the scope a link gives the claim, each link input no evidence binds, each
// option that changes what is linked or how the program starts, and each
// option that instruments every definition with code nothing checks
// (MSP-042, MSP-043, MSP-050).
void close_domain(const Options& options, const TrustSummary& summary, Domain& domain);

// Each unit of a profile link must agree on code the linker can coalesce.
void check_shared_definitions(const Options& options, const std::vector<std::string>& programs,
                              const std::filesystem::path& scratch, std::string_view target, Domain& domain);

// Decides the claim and reports every refusal it rests on, each by name and
// with the rule it fails (RFC 0031 section 10), then the claim itself where it
// is not Checked memory safety: as an error where it is Rejected, which fails
// the compile, and as a warning otherwise.
[[nodiscard]] Claim decide(const Domain& domain, diagnostics::Engine& engine);

} // namespace cppl::driver::detail
