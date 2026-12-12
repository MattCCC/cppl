#include "integer_rounding.hpp"

#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/types.hpp"
#include "row_hash.hpp"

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
using Wide = k::Wide;

[[nodiscard]] bool multiply(Wide lhs, Wide rhs, Wide& out) {
    return !__builtin_mul_overflow(lhs, rhs, &out);
}

Wide magnitude(Wide value) {
    return value < 0 && value != std::numeric_limits<Wide>::min() ? -value : value;
}

Wide gcd(Wide lhs, Wide rhs) {
    lhs = magnitude(lhs);
    rhs = magnitude(rhs);
    while (rhs != 0) {
        const Wide rest = k::remainder(lhs, rhs);
        lhs = rhs;
        rhs = rest;
    }
    return lhs;
}

// `coefficients · x + constant <= 0`.
struct Row {
    std::vector<Wide> coefficients;
    Wide constant = 0;
};

bool vanishes(const Row& row) {
    return std::ranges::all_of(row.coefficients, [](Wide value) { return value == 0; });
}

bool opposite(const Row& lhs, const Row& rhs) {
    return lhs.constant == -rhs.constant &&
           std::ranges::equal(lhs.coefficients, rhs.coefficients, [](Wide left, Wide right) { return left == -right; });
}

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
    for (const Wide value : row.coefficients) {
        divisor = gcd(divisor, value);
        if (divisor == 1) {
            return std::nullopt;
        }
    }
    if (divisor < 2 || row.constant == std::numeric_limits<Wide>::min() || k::remainder(row.constant, divisor) == 0) {
        return std::nullopt;
    }
    Cut cut;
    for (std::size_t variable = 0; variable < row.coefficients.size(); ++variable) {
        const Wide coefficient = k::divide(row.coefficients[variable], divisor);
        if (coefficient == 0) {
            continue;
        }
        if (coefficient > std::numeric_limits<std::int64_t>::max() ||
            coefficient < std::numeric_limits<std::int64_t>::min()) {
            return std::nullopt;
        }
        cut.form.emplace_back(static_cast<std::uint32_t>(variable), static_cast<std::int64_t>(coefficient));
    }
    // g·f <= -c, so f <= floor(-c / g).
    const Wide quotient = k::divide(-row.constant, divisor);
    const Wide bound = k::remainder(-row.constant, divisor) < 0 ? quotient - 1 : quotient;
    if (bound >= std::numeric_limits<std::int64_t>::max() || bound <= std::numeric_limits<std::int64_t>::min()) {
        return std::nullopt;
    }
    cut.bound = static_cast<std::int64_t>(bound);
    return cut;
}

} // namespace

std::vector<Cut> integer_cuts(const std::vector<k::LinearConstraint>& active, std::size_t variables) {
    std::vector<Row> rows;
    rows.reserve(active.size());
    for (const k::LinearConstraint& constraint : active) {
        Row row{std::vector<Wide>(variables, 0), constraint.constant};
        for (const auto& [variable, coefficient] : constraint.terms) {
            row.coefficients[variable] = coefficient;
        }
        rows.push_back(std::move(row));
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
    while (found.size() < kMaxCandidateCuts) {
        // A row divided by a factor of all its numbers says the same: that
        // makes `4x - 100y = 0` the equality `x - 25y = 0`, which then
        // substitutes `x`.
        for (Row& row : rows) {
            Wide divisor = row.constant;
            for (std::size_t variable = 0; variable < variables && divisor != 1; ++variable) {
                divisor = gcd(divisor, row.coefficients[variable]);
            }
            if (divisor >= 2) {
                for (Wide& value : row.coefficients) {
                    value = k::divide(value, divisor);
                }
                row.constant = k::divide(row.constant, divisor);
            }
        }
        // Each row's hash with its position, the first stated first.
        std::vector<std::uint64_t> hash(rows.size());
        std::vector<std::pair<std::uint64_t, std::size_t>> stated;
        stated.reserve(rows.size());
        for (std::size_t index = 0; index < rows.size(); ++index) {
            hash[index] = row_hash(part_hash(rows[index].coefficients), rows[index].constant);
            stated.emplace_back(hash[index], index);
        }
        std::ranges::sort(stated);
        // An equality `e = 0` stated as `e <= 0` and `-e <= 0`, and an unknown
        // of coefficient 1 in `e`.
        std::optional<std::pair<std::size_t, std::size_t>> equality;
        std::size_t unknown = 0;
        for (std::size_t index = 0; index < rows.size() && !equality; ++index) {
            const Row& row = rows[index];
            const std::uint64_t wanted = std::uint64_t{0} - hash[index];
            auto entry = std::ranges::lower_bound(stated, std::pair{wanted, std::size_t{0}});
            if (entry == stated.end() || entry->first != wanted || row.constant == std::numeric_limits<Wide>::min() ||
                std::ranges::contains(row.coefficients, std::numeric_limits<Wide>::min())) {
                continue;
            }
            std::optional<std::size_t> partner;
            for (; entry != stated.end() && entry->first == wanted; ++entry) {
                if (opposite(rows[entry->second], row)) {
                    partner = entry->second;
                    break;
                }
            }
            if (!partner || *partner == index) {
                continue;
            }
            for (std::size_t variable = 0; variable < variables; ++variable) {
                if (row.coefficients[variable] == 1) {
                    equality = std::pair{index, *partner};
                    unknown = variable;
                    break;
                }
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
            const Wide factor = row.coefficients[unknown];
            if (factor != 0) {
                for (std::size_t variable = 0; variable < variables; ++variable) {
                    Wide product = 0;
                    if (!multiply(factor, equal.coefficients[variable], product) ||
                        __builtin_sub_overflow(row.coefficients[variable], product, &row.coefficients[variable])) {
                        return cuts();
                    }
                }
                Wide product = 0;
                if (!multiply(factor, equal.constant, product) ||
                    __builtin_sub_overflow(row.constant, product, &row.constant)) {
                    return cuts();
                }
            }
            if (!vanishes(row)) {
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
