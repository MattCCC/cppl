#pragma once

// The trust report as text, which `--cppl-trust-report` prints (TRUST.md 36).
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/driver/options.hpp"
#include "cppl/driver/trust_report.hpp"

namespace cppl::driver::detail {

// Prints what the compile proved, assumed and left to runtime to standard
// output, and under a memory safety profile, the claim the profile makes.
void print_trust_report(const Options& options, const TrustSummary& summary);

} // namespace cppl::driver::detail
