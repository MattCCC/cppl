#include "integer_rounding.hpp"

#include "cppl/kernel/linear.hpp"
#include "row_hash.hpp"
#include "sparse_row.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::refutation {

namespace {

namespace k = kernel;

// `coefficients · x + constant <= 0`.
struct Row {
    Entries coefficients;
    Wide constant = 0;
};

// Whether a row of `active` already says `form <= bound`, or more.
bool stated(const std::vector<k::LinearConstraint>& active, const Cut& cut) {
    return std::ranges::any_of(active, [&](const k::LinearConstraint& constraint) {
        return constraint.constant >= -Wide{cut.bound} &&
               std::ranges::equal(constraint.terms, cut.form, [](const auto& lhs, const auto& rhs) {
                   return lhs.first == rhs.first && lhs.second == Wide{rhs.second};
               });
    });
}

constexpr std::size_t kMaxCandidateCuts = 256;

// The cut of `g·f + c <= 0` where `g >= 2` divides every coefficient and not
// `c`: `f <= floor(-c / g)`. None where the numbers leave 64 bits.
std::optional<Cut> cut_of(const Row& row) {
    Wide divisor = 0;
    for (const Entry& entry : row.coefficients) {
        divisor = gcd(divisor, entry.value);
        if (divisor == 1) {
            return std::nullopt;
        }
    }
    if (divisor < 2 || row.constant == std::numeric_limits<Wide>::min() ||
        quotient(row.constant, divisor) * divisor == row.constant) {
        return std::nullopt;
    }
    Cut cut;
    cut.form.reserve(row.coefficients.size());
    for (const auto& [variable, value] : row.coefficients) {
        const Wide coefficient = quotient(value, divisor);
        if (coefficient > std::numeric_limits<std::int64_t>::max() ||
            coefficient < std::numeric_limits<std::int64_t>::min()) {
            return std::nullopt;
        }
        cut.form.emplace_back(variable, static_cast<std::int64_t>(coefficient));
    }
    // g·f <= -c, so f <= floor(-c / g).
    const Wide bound = floor_divide(-row.constant, divisor);
    if (bound >= std::numeric_limits<std::int64_t>::max() || bound <= std::numeric_limits<std::int64_t>::min()) {
        return std::nullopt;
    }
    cut.bound = static_cast<std::int64_t>(bound);
    return cut;
}

// Takes `factor` times `equal` from `row`; false where a value leaves the
// core's integers.
[[nodiscard]] bool subtract(Row& row, Wide factor, const Row& equal) {
    const auto minus = [&](Wide& value, Wide taken) {
        Wide product = 0;
        return !__builtin_mul_overflow(factor, taken, &product) && !__builtin_sub_overflow(value, product, &value);
    };
    Entries coefficients;
    coefficients.reserve(row.coefficients.size() + equal.coefficients.size());
    auto own = row.coefficients.begin();
    for (const Entry& entry : equal.coefficients) {
        while (own != row.coefficients.end() && own->index < entry.index) {
            coefficients.push_back(*own++);
        }
        const bool shared = own != row.coefficients.end() && own->index == entry.index;
        Entry rest{entry.index, shared ? (own++)->value : Wide{0}};
        if (!minus(rest.value, entry.value)) {
            return false;
        }
        if (rest.value != 0) {
            coefficients.push_back(rest);
        }
    }
    coefficients.insert(coefficients.end(), own, row.coefficients.end());
    row.coefficients = std::move(coefficients);
    return minus(row.constant, equal.constant);
}

} // namespace

std::vector<Cut> integer_cuts(const std::vector<k::LinearConstraint>& active) {
    std::vector<Row> rows;
    rows.reserve(active.size());
    for (const k::LinearConstraint& constraint : active) {
        rows.push_back(Row{entries_of(constraint.terms), constraint.constant});
    }
    // The least bound found for each form.
    std::map<std::vector<std::pair<std::uint32_t, std::int64_t>>, std::int64_t> found;
    const auto offer = [&](const Row& row) {
        if (auto cut = cut_of(row)) {
            const auto [entry, inserted] = found.try_emplace(std::move(cut->form), cut->bound);
            if (!inserted) {
                entry->second = std::min(entry->second, cut->bound);
            }
        }
    };
    const auto cuts = [&] {
        std::vector<Cut> all;
        for (const auto& [form, bound] : found) {
            Cut cut{form, bound};
            if (!stated(active, cut)) {
                all.push_back(std::move(cut));
            }
        }
        return all;
    };
    for (std::size_t index = 0; index < rows.size() && found.size() < kMaxCandidateCuts; ++index) {
        offer(rows[index]);
    }
    RowTable stated_rows;
    while (found.size() < kMaxCandidateCuts) {
        // A row divided by a factor of all its numbers says the same: that
        // makes `4x - 100y = 0` the equality `x - 25y = 0`, which then
        // substitutes `x`.
        for (Row& row : rows) {
            Wide divisor = row.constant;
            for (const Entry& entry : row.coefficients) {
                if (divisor == 1) {
                    break;
                }
                divisor = gcd(divisor, entry.value);
            }
            if (divisor >= 2) {
                divide_all(row.coefficients, divisor);
                row.constant = quotient(row.constant, divisor);
            }
        }
        // Added last to first, so that the first stated of the rows of one hash
        // is met first.
        std::vector<std::uint64_t> hash(rows.size());
        stated_rows.reset(rows.size());
        for (std::size_t index = rows.size(); index-- > 0;) {
            hash[index] = row_hash(part_hash(rows[index].coefficients), rows[index].constant);
            stated_rows.add(hash[index], index);
        }
        // An equality `e = 0` stated as `e <= 0` and `-e <= 0`, and an unknown
        // of coefficient 1 in `e`.
        std::optional<std::pair<std::size_t, std::size_t>> equality;
        std::size_t unknown = 0;
        for (std::size_t index = 0; index < rows.size() && !equality; ++index) {
            const Row& row = rows[index];
            const auto unit = std::ranges::find(row.coefficients, Wide{1}, &Entry::value);
            if (unit == row.coefficients.end() || row.constant == std::numeric_limits<Wide>::min()) {
                continue;
            }
            std::size_t partner = stated_rows.first(std::uint64_t{0} - hash[index]);
            while (partner != RowTable::kNone && (rows[partner].constant != -row.constant ||
                                                  !opposite(rows[partner].coefficients, row.coefficients))) {
                partner = stated_rows.after(partner);
            }
            if (partner != RowTable::kNone) {
                equality = std::pair{index, partner};
                unknown = unit->index;
            }
        }
        if (!equality) {
            break;
        }
        // unknown = -(the rest of e): each other row gains its coefficient of
        // the unknown times -e, which cancels the unknown in it.
        const Row equal = rows[equality->first];
        std::vector<Row> next;
        next.reserve(rows.size());
        // Only a row the substitution changes can round to a cut not already
        // found: dividing a row by a factor of all its numbers leaves its cut.
        std::vector<std::size_t> changed;
        for (std::size_t index = 0; index < rows.size(); ++index) {
            if (index == equality->first || index == equality->second) {
                continue;
            }
            Row row = std::move(rows[index]);
            const Wide factor = value_at(row.coefficients, unknown);
            if (factor != 0 && !subtract(row, factor, equal)) {
                return cuts();
            }
            if (!row.coefficients.empty()) {
                if (factor != 0) {
                    changed.push_back(next.size());
                }
                next.push_back(std::move(row));
            }
        }
        rows = std::move(next);
        for (std::size_t index = 0; index < changed.size() && found.size() < kMaxCandidateCuts; ++index) {
            offer(rows[changed[index]]);
        }
    }
    return cuts();
}

k::LinearConstraint at_most(const Cut& cut) {
    k::LinearConstraint constraint{{}, -Wide{cut.bound}};
    for (const auto& [variable, coefficient] : cut.form) {
        constraint.terms.emplace_back(variable, Wide{coefficient});
    }
    return constraint;
}

} // namespace cppl::refutation
