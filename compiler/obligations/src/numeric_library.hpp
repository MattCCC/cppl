#pragma once

#include "cppl/obligations/contracts.hpp"
#include "cppl/source/representation.hpp"

#include <optional>
#include <string>

namespace cppl::obligations::detail {

// Whether the summary of `library`, whose result is of the type `summary` has,
// is one `numeric_summary` states: a function of one number, or the least, the
// greatest or the clamp of floating values.
[[nodiscard]] bool is_numeric_summary(const source::LibraryCall& library, const LibrarySummary& summary);

// States what `summary`'s operation owes and returns, its parameters and result
// already given, or why they are not those it is modeled for (TRUST.md
// TCB-LIB-015).
[[nodiscard]] std::optional<std::string> numeric_summary(LibrarySummary& summary);

} // namespace cppl::obligations::detail
