#pragma once

// How a build under a memory safety profile assembles its domain and decides
// its claim (RFC 0031 MSP-041 to MSP-044): each unit's runtime-bearing
// definitions, what the units declare and import, and what the command links.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/memory_safety.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/trust_report.hpp"

#include <string>
#include <vector>

namespace cppl::driver::detail {

// Adds the runtime-bearing definitions of one compiled unit to `domain`:
// `analyzed` is the program Clang compiles for it, its runtime program or its
// preprocessed text, and `unsafe` the unsafe boundaries its C++L declares.
// Nothing is covered yet, so each definition is refused by name unless it is
// a declared unsafe boundary. A unit the scan cannot analyze is excluded. The
// configuration the library models are bound to in the unit is read and
// recorded, or why none is (SPEC.md STDOBL-063).
void scan_unit(const Options& options, const Input& input, const std::string& analyzed,
               const std::vector<UnsafeBoundary>& unsafe, Domain& domain);

// Adds what the units declare or import that a claim may rest on (MSP-025,
// MSP-043), and what the command adds that the domain cannot account for:
// the scope a link gives the claim, each link input no evidence binds, each
// option that changes what is linked or how the program starts, and each
// option that instruments every definition with code nothing checks
// (MSP-042, MSP-043, MSP-050).
void close_domain(const Options& options, const TrustSummary& summary, Domain& domain);

// Decides the claim and reports every refusal it rests on, each by name and
// with the rule it fails (RFC 0031 section 10), then the claim itself where it
// is not Checked memory safety: as an error where it is Rejected, which fails
// the compile, and as a warning otherwise.
[[nodiscard]] Claim decide(const Domain& domain, diagnostics::Engine& engine);

} // namespace cppl::driver::detail
