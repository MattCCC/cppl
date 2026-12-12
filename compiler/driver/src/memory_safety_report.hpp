#pragma once

// The memory safety profile's claim as the text trust report and `cppl prove`
// print it (RFC 0031 MSP-038, MSP-039, MSP-052). The JSON document renders the
// same domain and claim (trust_report.cpp), and both name an outcome by
// `describe(Outcome)` and judge a part by `judge`, so they cannot disagree.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/driver/memory_safety.hpp"

#include <ostream>

namespace cppl::driver::detail {

// The section `--cppl-trust-report` adds under a profile: the policy, the
// claim and its scope, every definition with what it establishes and why,
// the open entry points, what the units declare, and the baseline.
void print_memory_safety(const MemorySafety& safety, std::ostream& out);

// The one line `cppl prove` adds under a profile: the claim.
void print_memory_safety_status(const MemorySafety& safety, std::ostream& out);

} // namespace cppl::driver::detail
