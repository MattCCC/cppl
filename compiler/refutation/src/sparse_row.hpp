#pragma once

// Linear rows as the refutation search combines them: only the coefficients
// that are not zero, since a row mentions few of a system's unknowns.

#include "cppl/kernel/types.hpp"
#include "row_hash.hpp"

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <utility>
#include <vector>

namespace cppl::refutation {

using Wide = kernel::Wide;

// A value that is not zero, at its position.
struct Entry {
    std::uint32_t index = 0;
    Wide value = 0;

    friend bool operator==(const Entry&, const Entry&) = default;
};

// In increasing order of position.
using Entries = std::vector<Entry>;

[[nodiscard]] inline Wide value_at(const Entries& entries, std::size_t index) {
    const auto found =
        std::ranges::lower_bound(entries, index, {}, [](const Entry& entry) { return std::size_t{entry.index}; });
    return found != entries.end() && found->index == index ? found->value : Wide{0};
}

// `terms` in order of position, the last value given for one standing.
[[nodiscard]] inline Entries entries_of(const std::vector<std::pair<std::uint32_t, Wide>>& terms) {
    Entries entries;
    entries.reserve(terms.size());
    for (const auto& [index, value] : terms) {
        const auto place = std::ranges::lower_bound(entries, index, {}, &Entry::index);
        if (place != entries.end() && place->index == index) {
            place->value = value;
        } else {
            entries.insert(place, Entry{index, value});
        }
    }
    std::erase_if(entries, [](const Entry& entry) { return entry.value == 0; });
    return entries;
}

// The hash of a row's variable part, as `row_hash` takes it.
[[nodiscard]] inline std::uint64_t part_hash(const Entries& entries) {
    std::uint64_t hash = 0;
    for (const Entry& entry : entries) {
        hash += static_cast<std::uint64_t>(entry.value) * row_weight(entry.index);
    }
    return hash;
}

// Whether each is the other negated. A value no negation represents is the
// opposite of none.
[[nodiscard]] inline bool opposite(const Entries& lhs, const Entries& rhs) {
    return std::ranges::equal(lhs, rhs, [](const Entry& left, const Entry& right) {
        return left.index == right.index && right.value != std::numeric_limits<Wide>::min() &&
               left.value == -right.value;
    });
}

[[nodiscard]] inline Wide magnitude(Wide value) {
    return value < 0 && value != std::numeric_limits<Wide>::min() ? -value : value;
}

[[nodiscard]] inline bool fits_a_word(Wide value) {
    return static_cast<std::int64_t>(value) == value;
}

// The kernel divides in 64-bit pieces; a machine divides two words at once.
[[nodiscard]] inline Wide quotient(Wide numerator, Wide denominator) {
    if (fits_a_word(numerator) && fits_a_word(denominator) && denominator != -1) {
        return static_cast<std::int64_t>(numerator) / static_cast<std::int64_t>(denominator);
    }
    return kernel::divide(numerator, denominator);
}

[[nodiscard]] inline Wide floor_divide(Wide numerator, Wide denominator) {
    const Wide truncated = quotient(numerator, denominator);
    return truncated * denominator != numerator && (numerator < 0) != (denominator < 0) ? truncated - 1 : truncated;
}

[[nodiscard]] inline Wide gcd(Wide lhs, Wide rhs) {
    lhs = magnitude(lhs);
    rhs = magnitude(rhs);
    while (rhs != 0) {
        if (fits_a_word(lhs) && fits_a_word(rhs) && lhs >= 0 && rhs > 0) {
            auto divided = static_cast<std::uint64_t>(lhs);
            auto divisor = static_cast<std::uint64_t>(rhs);
            while (divisor != 0) {
                divided = std::exchange(divisor, divided % divisor);
            }
            return static_cast<Wide>(divided);
        }
        const Wide rest = kernel::remainder(lhs, rhs);
        lhs = rhs;
        rhs = rest;
    }
    return lhs;
}

// Divides every value of `entries` by `divisor`, which divides each.
inline void divide_all(Entries& entries, Wide divisor) {
    for (Entry& entry : entries) {
        entry.value = quotient(entry.value, divisor);
    }
}

// The positions of rows by their hash. Those of one hash are met in the order
// opposite to the one they were added in.
class RowTable {
  public:
    static constexpr std::size_t kNone = std::numeric_limits<std::size_t>::max();

    // Empties the table for the rows at positions below `count`.
    void reset(std::size_t count) {
        heads_.assign(std::bit_ceil(2 * count + 1), kNone);
        next_.assign(count, kNone);
    }
    void add(std::uint64_t hash, std::size_t position) {
        std::size_t& head = heads_[bucket(hash)];
        next_[position] = std::exchange(head, position);
    }
    // The first position to look at for `hash`, and the one after `position`.
    // Rows of other hashes are met too.
    [[nodiscard]] std::size_t first(std::uint64_t hash) const {
        return heads_[bucket(hash)];
    }
    [[nodiscard]] std::size_t after(std::size_t position) const {
        return next_[position];
    }

  private:
    [[nodiscard]] std::size_t bucket(std::uint64_t hash) const {
        return static_cast<std::size_t>(hash ^ (hash >> 32U)) & (heads_.size() - 1);
    }

    std::vector<std::size_t> heads_;
    std::vector<std::size_t> next_;
};

} // namespace cppl::refutation
