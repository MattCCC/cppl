#pragma once

// A hash of linear rows that is itself linear in the row: equal rows hash
// equally and a row's negation hashes to the negation of its hash, so a search
// for a row or its opposite compares only the rows of one hash. Two rows of
// one hash are still compared value by value before either is taken for the
// other.

#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>

namespace cppl::refutation {

// An odd weight for the coefficient of `variable`, spread over all 64 bits.
[[nodiscard]] inline std::uint64_t row_weight(std::size_t variable) {
    std::uint64_t mixed = (static_cast<std::uint64_t>(variable) + 1U) * 0x9e3779b97f4a7c15U;
    mixed = (mixed ^ (mixed >> 30U)) * 0xbf58476d1ce4e5b9U;
    mixed = (mixed ^ (mixed >> 27U)) * 0x94d049bb133111ebU;
    return (mixed ^ (mixed >> 31U)) | 1U;
}

// The hash of the row whose variable part hashes to `part`, with `constant`.
[[nodiscard]] inline std::uint64_t row_hash(std::uint64_t part, kernel::Wide constant) {
    return part + (static_cast<std::uint64_t>(constant) * 0xd6e8feb86659fd93U);
}

} // namespace cppl::refutation
