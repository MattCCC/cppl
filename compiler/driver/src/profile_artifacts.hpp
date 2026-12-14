#pragma once

// The memory safety record of a verification interface (SPEC.md MEM-053,
// MEM-054, RFC 0031 MSP-042, MSP-043): what a compile under a profile writes
// into the interface it emits, and how a compile under a profile judges each
// interface it imports by it, so that no artifact weakens the policy that
// governs.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/artifact/interface.hpp"
#include "cppl/driver/memory_safety.hpp"
#include "cppl/driver/options.hpp"

#include <expected>
#include <string>

namespace cppl::driver::detail {

// What the compile claimed, as its interface records it: the policy, the
// claim, its scope, the baseline, each runtime-bearing definition with its
// outcome and whether it is an entry point, and every program-specific
// dependency beyond the baseline it declares or a definition rests on.
// Refused, with the reason, for a claim no interface is written for: one not
// decided, or Rejected (MEM-042).
[[nodiscard]] std::expected<artifact::MemorySafetyRecord, std::string> safety_record(const MemorySafety& safety);

// Adds each verification interface the command imports to `domain` as a
// declared dependency, or excludes it, which makes the claim Rejected: one
// that cannot be read, and one written under a policy weaker than the one
// that governs, an interface with no record having been written under the
// ordinary rules (MEM-054).
void judge_imports(const Options& options, Domain& domain);

} // namespace cppl::driver::detail
