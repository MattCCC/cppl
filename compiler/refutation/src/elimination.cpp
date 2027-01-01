#include "elimination.hpp"

#include "cppl/kernel/linear.hpp"
#include "row_hash.hpp"
#include "sparse_row.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::refutation {

namespace {

namespace k = kernel;

// A constraint during elimination, with the nonnegative multiples of the
// original constraints it was combined from.
struct Row {
    Entries coefficients;
    Wide constant = 0;
    Entries origin;
    // The hash of `coefficients`.
    std::uint64_t part = 0;
};

void reduce(Row& row) {
    Wide divisor = row.constant;
    for (const Entries* entries : {&row.coefficients, &row.origin}) {
        for (const Entry& entry : *entries) {
            if (divisor == 1) {
                return;
            }
            divisor = gcd(divisor, entry.value);
        }
    }
    if (divisor <= 1) {
        return;
    }
    divide_all(row.coefficients, divisor);
    divide_all(row.origin, divisor);
    row.constant = quotient(row.constant, divisor);
}

// `first` times `times_first` plus `second` times `times_second`; false where
// a value leaves the core's integers.
[[nodiscard]] bool mix(Wide first, Wide times_first, Wide second, Wide times_second, Wide& into) {
    Wide right = 0;
    return !__builtin_mul_overflow(times_first, first, &into) &&
           !__builtin_mul_overflow(times_second, second, &right) && !__builtin_add_overflow(into, right, &into);
}

[[nodiscard]] bool mix(const Entries& first, Wide times_first, const Entries& second, Wide times_second,
                       Entries& into) {
    into.reserve(first.size() + second.size());
    auto left = first.begin();
    auto right = second.begin();
    while (left != first.end() || right != second.end()) {
        const bool from_left = right == second.end() || (left != first.end() && left->index <= right->index);
        const bool from_right = left == first.end() || (right != second.end() && right->index <= left->index);
        Entry entry{from_left ? left->index : right->index, 0};
        if (!mix(from_left ? left->value : Wide{0}, times_first, from_right ? right->value : Wide{0}, times_second,
                 entry.value)) {
            return false;
        }
        if (entry.value != 0) {
            into.push_back(entry);
        }
        left += from_left ? 1 : 0;
        right += from_right ? 1 : 0;
    }
    return true;
}

// `upper` and `lower` combined so that `variable`, positive in the first and
// negative in the second, cancels: each scaled by the other's coefficient over
// their common divisor, the least that cancels it. None where a value leaves
// the core's integers.
std::optional<Row> combined(const Row& upper, const Row& lower, std::size_t variable) {
    const Wide above = value_at(upper.coefficients, variable);
    const Wide below = value_at(lower.coefficients, variable);
    if (below == std::numeric_limits<Wide>::min()) {
        return std::nullopt;
    }
    const Wide common = gcd(above, below);
    const Wide a = quotient(above, common);
    const Wide b = quotient(-below, common);
    Row row;
    if (!mix(upper.coefficients, b, lower.coefficients, a, row.coefficients) ||
        !mix(upper.origin, b, lower.origin, a, row.origin) ||
        !mix(upper.constant, b, lower.constant, a, row.constant)) {
        return std::nullopt;
    }
    reduce(row);
    row.part = part_hash(row.coefficients);
    return row;
}

// An equality the rows state, `e <= 0` and `-e <= 0`, and a variable of it to
// substitute away: the one fewest rows mention, as the positions of the row in
// which it is positive and of the one in which it is negative.
struct Substitution {
    std::size_t variable = 0;
    std::size_t positive = 0;
    std::size_t negative = 0;
};

std::optional<Substitution> substitution(const std::vector<Row>& rows, const std::vector<bool>& gone,
                                         RowTable& stated) {
    stated.reset(rows.size());
    // Added last to first, so that the first stated of the rows of one hash is
    // met first.
    for (std::size_t index = rows.size(); index-- > 0;) {
        stated.add(row_hash(rows[index].part, rows[index].constant), index);
    }
    std::vector<std::size_t> mentions;
    std::optional<Substitution> chosen;
    for (std::size_t index = 0; index < rows.size(); ++index) {
        const Row& row = rows[index];
        if (row.constant == std::numeric_limits<Wide>::min()) {
            continue;
        }
        const std::uint64_t wanted = std::uint64_t{0} - row_hash(row.part, row.constant);
        std::size_t partner = stated.first(wanted);
        while (partner != RowTable::kNone &&
               (rows[partner].constant != -row.constant || !opposite(rows[partner].coefficients, row.coefficients))) {
            partner = stated.after(partner);
        }
        if (partner == RowTable::kNone || partner == index) {
            continue;
        }
        if (mentions.empty()) {
            mentions.assign(gone.size(), 0);
            for (const Row& other : rows) {
                for (const Entry& entry : other.coefficients) {
                    ++mentions[entry.index];
                }
            }
        }
        for (const auto& [variable, coefficient] : row.coefficients) {
            if (gone[variable] || coefficient <= 0 || (chosen && mentions[variable] >= mentions[chosen->variable])) {
                continue;
            }
            chosen = Substitution{variable, index, partner};
            // Both sides of the equality mention this variable. No later
            // candidate can improve on two, and ties keep the first one.
            if (mentions[variable] == 2) {
                return chosen;
            }
        }
    }
    return chosen;
}

// The variable whose elimination combines the fewest pairs of rows.
std::optional<std::size_t> cheapest(const std::vector<Row>& rows, const std::vector<bool>& gone) {
    std::vector<std::pair<std::size_t, std::size_t>> signs(gone.size());
    for (const Row& row : rows) {
        for (const Entry& entry : row.coefficients) {
            ++(entry.value > 0 ? signs[entry.index].first : signs[entry.index].second);
        }
    }
    std::optional<std::size_t> chosen;
    std::size_t least = 0;
    for (std::size_t variable = 0; variable < gone.size(); ++variable) {
        const auto [positive, negative] = signs[variable];
        if (gone[variable] || positive + negative == 0) {
            continue;
        }
        const std::size_t cost = positive * negative;
        if (cost == 0) {
            return variable;
        }
        if (!chosen || cost < least) {
            chosen = variable;
            least = cost;
        }
    }
    return chosen;
}

// Of rows with the same variable part, the one with the largest constant
// implies the others. It stands where the first of them stood; of rows as
// strong, the first is kept.
void strongest(std::vector<Row>& rows, RowTable& parts, std::vector<std::size_t>& kept, std::vector<Row>& result) {
    parts.reset(rows.size());
    kept.assign(rows.size(), RowTable::kNone);
    for (std::size_t index = 0; index < rows.size(); ++index) {
        std::size_t same = parts.first(rows[index].part);
        while (same != RowTable::kNone &&
               (rows[same].part != rows[index].part || rows[same].coefficients != rows[index].coefficients)) {
            same = parts.after(same);
        }
        if (same == RowTable::kNone) {
            parts.add(rows[index].part, index);
            kept[index] = index;
        } else {
            if (rows[index].constant > rows[kept[same]].constant) {
                kept[same] = index;
            }
        }
    }
    result.clear();
    result.reserve(rows.size());
    for (const std::size_t index : kept) {
        if (index != RowTable::kNone) {
            result.push_back(std::move(rows[index]));
        }
    }
}

} // namespace

std::optional<std::vector<Wide>> eliminate(const std::vector<k::LinearConstraint>& active, std::size_t variables,
                                           bool substituting, bool& abandoned) {
    abandoned = false;
    std::vector<Row> rows;
    rows.reserve(active.size());
    for (std::size_t index = 0; index < active.size(); ++index) {
        Row row{entries_of(active[index].terms), active[index].constant, {{static_cast<std::uint32_t>(index), 1}}, 0};
        row.part = part_hash(row.coefficients);
        rows.push_back(std::move(row));
    }

    RowTable table;
    std::vector<bool> gone(variables, false);
    std::vector<const Row*> positive;
    std::vector<const Row*> negative;
    std::vector<Row> next;
    std::vector<std::size_t> kept;
    bool distinct = false;
    while (true) {
        for (const Row& row : rows) {
            if (row.coefficients.empty() && row.constant > 0) {
                std::vector<Wide> multipliers(active.size(), 0);
                for (const Entry& entry : row.origin) {
                    multipliers[entry.index] = entry.value;
                }
                return multipliers;
            }
        }

        const std::optional<Substitution> substituted =
            substituting ? substitution(rows, gone, table) : std::optional<Substitution>{};
        const std::optional<std::size_t> chosen = substituted ? substituted->variable : cheapest(rows, gone);
        if (!chosen) {
            return std::nullopt;
        }
        const std::size_t variable = *chosen;
        gone[variable] = true;

        positive.clear();
        negative.clear();
        next.clear();
        next.reserve(rows.size());
        for (std::size_t index = 0; index < rows.size(); ++index) {
            Row& row = rows[index];
            if (substituted && (index == substituted->positive || index == substituted->negative)) {
                continue;
            }
            const Wide coefficient = value_at(row.coefficients, variable);
            if (coefficient > 0) {
                positive.push_back(&row);
            } else if (coefficient < 0) {
                negative.push_back(&row);
            } else {
                next.push_back(std::move(row));
            }
        }
        // Once duplicates have been removed, discarding rows without
        // adding any combinations cannot introduce a duplicate.
        if (distinct && (substituted ? positive.empty() && negative.empty() : positive.empty() || negative.empty())) {
            rows.swap(next);
            continue;
        }
        // False where the elimination is abandoned.
        const auto combine = [&](const Row& upper, const Row& lower) {
            auto row = combined(upper, lower, variable);
            if (!row) {
                return false;
            }
            if (!row->coefficients.empty() || row->constant > 0) {
                next.push_back(std::move(*row));
            }
            return true;
        };
        if (substituted) {
            // Each row is combined with the side of the equality that cancels
            // the variable in it.
            for (const Row* row : positive) {
                abandoned = abandoned || !combine(*row, rows[substituted->negative]);
            }
            for (const Row* row : negative) {
                abandoned = abandoned || !combine(rows[substituted->positive], *row);
            }
        } else {
            // A variable bounded on one side only can always be chosen to
            // satisfy the rows that mention it, so those rows say nothing more.
            for (const Row* upper : positive) {
                for (const Row* lower : negative) {
                    abandoned = abandoned || !combine(*upper, *lower) || next.size() > kMaxRows;
                }
            }
        }
        if (abandoned) {
            return std::nullopt;
        }
        strongest(next, table, kept, rows);
        distinct = true;
    }
}

std::optional<Interval> project(const std::vector<k::LinearConstraint>& active, std::size_t variables,
                                std::size_t keep) {
    // Of the rows with one variable part, the strongest, standing for `count` of
    // them: the bound is on how many pairs the elimination combines.
    struct Standing {
        Entries coefficients;
        Wide constant = 0;
        std::uint64_t part = 0;
        std::size_t count = 1;
    };
    RowTable parts;
    const auto merge = [&](std::vector<Standing>& rows, std::vector<Standing>& distinct) {
        distinct.clear();
        distinct.reserve(rows.size());
        parts.reset(rows.size());
        for (Standing& row : rows) {
            std::size_t same = parts.first(row.part);
            while (same != RowTable::kNone &&
                   (distinct[same].part != row.part || distinct[same].coefficients != row.coefficients)) {
                same = parts.after(same);
            }
            if (same == RowTable::kNone) {
                parts.add(row.part, distinct.size());
                distinct.push_back(std::move(row));
            } else {
                distinct[same].constant = std::max(distinct[same].constant, row.constant);
                distinct[same].count += row.count;
            }
        }
    };
    std::vector<Standing> rows;
    std::vector<Standing> next;
    next.reserve(active.size());
    for (const k::LinearConstraint& constraint : active) {
        Standing row{entries_of(constraint.terms), constraint.constant, 0, 1};
        row.part = part_hash(row.coefficients);
        next.push_back(std::move(row));
    }
    merge(next, rows);
    std::vector<const Standing*> upper;
    std::vector<const Standing*> lower;
    for (std::size_t variable = 0; variable < variables; ++variable) {
        if (variable == keep) {
            continue;
        }
        next.clear();
        next.reserve(rows.size());
        upper.clear();
        lower.clear();
        std::size_t held = 0;
        std::size_t positives = 0;
        std::size_t negatives = 0;
        for (Standing& row : rows) {
            const Wide coefficient = value_at(row.coefficients, variable);
            if (coefficient > 0) {
                positives += row.count;
                upper.push_back(&row);
            } else if (coefficient < 0) {
                negatives += row.count;
                lower.push_back(&row);
            } else {
                held += row.count;
                next.push_back(std::move(row));
            }
        }
        if (upper.empty() || lower.empty()) {
            // Only a subset of the already distinct rows survives.
            rows.swap(next);
            continue;
        }
        // All pairs count, even those producing equal rows. Check the
        // whole product before materialising any of them.
        if (held > kMaxRows || positives > (kMaxRows - held) / negatives) {
            return std::nullopt;
        }
        next.reserve(next.size() + upper.size() * lower.size());
        for (const Standing* up : upper) {
            const Wide a = value_at(up->coefficients, variable);
            for (const Standing* down : lower) {
                const Wide b = value_at(down->coefficients, variable);
                Standing row{{}, 0, 0, up->count * down->count};
                if (b == std::numeric_limits<Wide>::min() ||
                    !mix(up->coefficients, -b, down->coefficients, a, row.coefficients) ||
                    !mix(up->constant, -b, down->constant, a, row.constant)) {
                    return std::nullopt;
                }
                // part_hash is linear in the coefficients modulo 2^64.
                row.part = static_cast<std::uint64_t>(-b) * up->part + static_cast<std::uint64_t>(a) * down->part;
                next.push_back(std::move(row));
            }
        }
        merge(next, rows);
    }
    Interval interval;
    for (const Standing& row : rows) {
        const Wide coefficient = value_at(row.coefficients, keep);
        if (coefficient > 0) {
            // coefficient * keep <= -constant
            const Wide bound = floor_divide(-row.constant, coefficient);
            interval.highest = interval.highest ? std::min(*interval.highest, bound) : bound;
        } else if (coefficient < 0) {
            // keep >= constant / -coefficient
            const Wide bound = -floor_divide(-row.constant, -coefficient);
            interval.lowest = interval.lowest ? std::max(*interval.lowest, bound) : bound;
        }
    }
    return interval;
}

} // namespace cppl::refutation
