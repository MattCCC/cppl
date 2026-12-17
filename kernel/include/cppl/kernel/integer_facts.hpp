#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <optional>
#include <span>

namespace cppl::kernel {

// The number of rows of the integer lemma table: every row is below it
// (formal/rocq/IntFacts.v's `int_rows` and `int_row_beyond`).
inline constexpr std::uint32_t kIntRows = 10;

// Row `row` of the integer lemma table at `types` (RFC 0033, KERNEL.md 11;
// formal/rocq/IntFacts.v's `int_row`), or nothing when no row has that number
// and those types. The domain of each row is specified in KERNEL.md.
[[nodiscard]] std::optional<Proposition> int_row(std::uint32_t row, std::span<const Type> types);

} // namespace cppl::kernel
