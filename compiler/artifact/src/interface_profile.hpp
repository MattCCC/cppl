#pragma once

// The memory safety section of a verification interface (since format version 4,
// SPEC.md MEM-053, RFC 0031 MSP-042, MSP-043): the policy a unit was compiled
// under, the claim its compile decided, the scope of that claim, the baseline
// it names, each runtime-bearing definition of its domain with its outcome,
// and each program-specific dependency beyond the baseline. interface.cpp
// writes and reads the rest of the format and calls these where the section
// stands, after the binding section and before the first `source`. A unit
// compiled under the ordinary rules has no section, so its interface is the
// text it would be without the profile.
//
// This header is a private implementation detail of cppl_artifact.

#include "cppl/artifact/interface.hpp"
#include "interface_text.hpp"

#include <expected>
#include <optional>
#include <string>

namespace cppl::artifact::detail {

// The section's lines, each ending in a newline, with repeated items in
// canonical order and exact duplicates dropped, or nothing when no profile
// governed; or why it could not be read back as written: an empty name, a
// definition recorded twice, more items than a reader accepts, or a claim
// stronger than its parts.
[[nodiscard]] std::expected<std::string, std::string> safety_text(const Interface& recorded);

// Reads the section into `recorded` when the next line opens it: `profile`,
// `claim`, `scope` and `baseline`, then the `definition` lines and the
// `assumes` lines, each kind in canonical order. A claim stronger than its
// parts is refused.
[[nodiscard]] std::expected<void, ParseError> parse_safety(Parser& parser, Interface& recorded);

// Why a record's claim is stronger than its parts, if it is: stronger than a
// definition's outcome, Checked with an open entry point, or, under
// memory-safe-strict, resting on what that policy refuses (SPEC.md MEM-038,
// MEM-039, MEM-041, MEM-043).
[[nodiscard]] std::optional<std::string> safety_problem(const MemorySafetyRecord& record);

} // namespace cppl::artifact::detail
