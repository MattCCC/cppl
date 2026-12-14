#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <optional>
#include <span>

namespace cppl::kernel {

// The number of rows of the integer lemma table: every row is below it
// (formal/rocq/IntFacts.v's `int_rows` and `int_row_beyond`).
inline constexpr std::uint32_t kIntRows = 6;

// Row `row` of the integer lemma table at `types` (RFC 0033, KERNEL.md 11;
// formal/rocq/IntFacts.v's `int_row`), or nothing when no row has that number
// and those types. Every row is stated at one signed machine integer type.
[[nodiscard]] std::optional<Proposition> int_row(std::uint32_t row, std::span<const Type> types);

} // namespace cppl::kernel
