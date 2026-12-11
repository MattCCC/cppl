#include "cppl/refutation/refute.hpp"

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::refutation {

namespace {

namespace k = kernel;
using Wide = k::Wide;

constexpr std::size_t kMaxRows = 4096;
constexpr std::size_t kMaxSearchNodes = 512;
constexpr Wide kMaxPinnedRange = 16;
// The values around zero a multiple too wide to walk is examined at.
constexpr Wide kPinnedWindow = 1;

[[nodiscard]] bool add(Wide& into, Wide value) {
    return !__builtin_add_overflow(into, value, &into);
}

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

// A constraint during elimination, with the nonnegative multiples of the
// original constraints it was combined from.
struct Row {
    std::vector<Wide> coefficients;
    Wide constant = 0;
    std::vector<Wide> origin;
};

bool vanishes(const Row& row) {
    return std::ranges::all_of(row.coefficients, [](Wide value) { return value == 0; });
}

void reduce(Row& row) {
    Wide divisor = row.constant;
    for (const Wide value : row.coefficients)
        divisor = gcd(divisor, value);
    for (const Wide value : row.origin)
        divisor = gcd(divisor, value);
    if (divisor <= 1) {
        return;
    }
    for (Wide& value : row.coefficients)
        value = k::divide(value, divisor);
    for (Wide& value : row.origin)
        value = k::divide(value, divisor);
    row.constant = k::divide(row.constant, divisor);
}

// `upper` and `lower` combined so that `variable`, positive in the first and
// negative in the second, cancels: each scaled by the other's coefficient over
// their common divisor, the least that cancels it. None where a value leaves
// the core's integers.
std::optional<Row> combined(const Row& upper, const Row& lower, std::size_t variable) {
    const Wide common = gcd(upper.coefficients[variable], lower.coefficients[variable]);
    const Wide a = k::divide(upper.coefficients[variable], common);
    const Wide b = k::divide(-lower.coefficients[variable], common);
    Row row{std::vector<Wide>(upper.coefficients.size(), 0), 0, std::vector<Wide>(upper.origin.size(), 0)};
    const auto mix = [&](Wide first, Wide second, Wide& into) {
        Wide right = 0;
        return multiply(b, first, into) && multiply(a, second, right) && add(into, right);
    };
    for (std::size_t index = 0; index < row.coefficients.size(); ++index) {
        if (!mix(upper.coefficients[index], lower.coefficients[index], row.coefficients[index])) {
            return std::nullopt;
        }
    }
    for (std::size_t index = 0; index < row.origin.size(); ++index) {
        if (!mix(upper.origin[index], lower.origin[index], row.origin[index])) {
            return std::nullopt;
        }
    }
    if (!mix(upper.constant, lower.constant, row.constant)) {
        return std::nullopt;
    }
    reduce(row);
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

std::optional<Substitution> substitution(const std::vector<Row>& rows, const std::vector<bool>& gone) {
    std::map<std::pair<std::vector<Wide>, Wide>, std::size_t> stated;
    for (std::size_t index = 0; index < rows.size(); ++index) {
        stated.try_emplace(std::pair{rows[index].coefficients, rows[index].constant}, index);
    }
    std::vector<std::size_t> mentions(gone.size(), 0);
    for (const Row& row : rows) {
        for (std::size_t variable = 0; variable < gone.size(); ++variable) {
            mentions[variable] += row.coefficients[variable] != 0 ? 1u : 0u;
        }
    }
    std::optional<Substitution> chosen;
    for (std::size_t index = 0; index < rows.size(); ++index) {
        std::vector<Wide> opposite = rows[index].coefficients;
        bool representable = true;
        for (Wide& value : opposite) {
            representable = representable && value != std::numeric_limits<Wide>::min();
            value = -value;
        }
        if (!representable || rows[index].constant == std::numeric_limits<Wide>::min()) {
            continue;
        }
        const auto partner = stated.find(std::pair{std::move(opposite), -rows[index].constant});
        if (partner == stated.end() || partner->second == index) {
            continue;
        }
        for (std::size_t variable = 0; variable < gone.size(); ++variable) {
            const Wide coefficient = rows[index].coefficients[variable];
            if (gone[variable] || coefficient <= 0 || (chosen && mentions[variable] >= mentions[chosen->variable])) {
                continue;
            }
            chosen = Substitution{variable, index, partner->second};
        }
    }
    return chosen;
}

// Fourier-Motzkin elimination. Returns the multiples of `active` that sum to a
// positive constant, if the rational relaxation is already infeasible. With
// `substituting`, a variable an equality states is eliminated first, by
// substituting the equality into each other row that mentions it: that is the
// same projection, and leaves at most as many rows as it was given, where
// combining every pair would multiply them at each step. `abandoned` is set
// when the rows outgrow the bound or a value the core's integers, so that the
// relaxation is neither refuted nor shown feasible.
std::optional<std::vector<Wide>> eliminate(const std::vector<k::LinearConstraint>& active, std::size_t variables,
                                           bool substituting, bool& abandoned) {
    abandoned = false;
    std::vector<Row> rows;
    rows.reserve(active.size());
    for (std::size_t index = 0; index < active.size(); ++index) {
        Row row{std::vector<Wide>(variables, 0), active[index].constant, std::vector<Wide>(active.size(), 0)};
        for (const auto& [variable, coefficient] : active[index].terms) {
            row.coefficients[variable] = coefficient;
        }
        row.origin[index] = 1;
        rows.push_back(std::move(row));
    }

    std::vector<bool> gone(variables, false);
    while (true) {
        for (const Row& row : rows) {
            if (vanishes(row) && row.constant > 0) {
                return row.origin;
            }
        }

        std::optional<std::size_t> chosen;
        const std::optional<Substitution> substituted =
            substituting ? substitution(rows, gone) : std::optional<Substitution>{};
        std::size_t cheapest = 0;
        for (std::size_t variable = 0; !substituted && variable < variables; ++variable) {
            if (gone[variable]) {
                continue;
            }
            std::size_t positive = 0;
            std::size_t negative = 0;
            for (const Row& row : rows) {
                positive += row.coefficients[variable] > 0 ? 1u : 0u;
                negative += row.coefficients[variable] < 0 ? 1u : 0u;
            }
            if (positive + negative == 0) {
                gone[variable] = true;
                continue;
            }
            const std::size_t cost = positive * negative;
            if (!chosen || cost < cheapest) {
                chosen = variable;
                cheapest = cost;
            }
        }
        if (substituted) {
            chosen = substituted->variable;
        }
        if (!chosen) {
            return std::nullopt;
        }
        const std::size_t variable = *chosen;
        gone[variable] = true;

        std::vector<const Row*> positive;
        std::vector<const Row*> negative;
        std::vector<Row> next;
        for (std::size_t index = 0; index < rows.size(); ++index) {
            const Row& row = rows[index];
            if (substituted && (index == substituted->positive || index == substituted->negative)) {
                continue;
            }
            if (row.coefficients[variable] > 0) {
                positive.push_back(&row);
            } else if (row.coefficients[variable] < 0) {
                negative.push_back(&row);
            } else {
                next.push_back(row);
            }
        }
        // Substituting, each row is combined with the side of the equality
        // that cancels the variable in it.
        if (substituted) {
            const Row* equal_above = &rows[substituted->positive];
            const Row* equal_below = &rows[substituted->negative];
            std::vector<std::pair<const Row*, const Row*>> pairs;
            pairs.reserve(positive.size() + negative.size());
            for (const Row* row : positive) {
                pairs.emplace_back(row, equal_below);
            }
            for (const Row* row : negative) {
                pairs.emplace_back(equal_above, row);
            }
            positive.clear();
            negative.clear();
            for (const auto& [upper, lower] : pairs) {
                auto row = combined(*upper, *lower, variable);
                if (!row) {
                    abandoned = true;
                    return std::nullopt;
                }
                if (vanishes(*row) && row->constant <= 0) {
                    continue;
                }
                next.push_back(std::move(*row));
            }
        }
        // A variable bounded on one side only can always be chosen to satisfy
        // the rows that mention it, so those rows say nothing more.
        for (const Row* upper : positive) {
            for (const Row* lower : negative) {
                auto row = combined(*upper, *lower, variable);
                if (!row) {
                    abandoned = true;
                    return std::nullopt;
                }
                if (vanishes(*row) && row->constant <= 0) {
                    continue;
                }
                next.push_back(std::move(*row));
                if (next.size() > kMaxRows) {
                    abandoned = true;
                    return std::nullopt;
                }
            }
        }

        // Of rows with the same variable part, the one with the largest
        // constant implies the others.
        std::map<std::vector<Wide>, std::size_t> strongest;
        rows.clear();
        for (Row& row : next) {
            const auto [entry, inserted] = strongest.try_emplace(row.coefficients, rows.size());
            if (inserted) {
                rows.push_back(std::move(row));
            } else if (row.constant > rows[entry->second].constant) {
                rows[entry->second] = std::move(row);
            }
        }
    }
}

Wide floor_divide(Wide numerator, Wide denominator) {
    Wide quotient = k::divide(numerator, denominator);
    if (k::remainder(numerator, denominator) != 0 && (numerator < 0) != (denominator < 0)) {
        --quotient;
    }
    return quotient;
}

// The integers `keep` may take under `active` over the rationals, found by
// eliminating every other variable: the least and greatest, where bounded. A
// hint for where to split, and nothing more; the kernel checks every case.
struct Interval {
    std::optional<Wide> lowest;
    std::optional<Wide> highest;
};

std::optional<Interval> project(const std::vector<k::LinearConstraint>& active, std::size_t variables,
                                std::size_t keep) {
    std::vector<std::pair<std::vector<Wide>, Wide>> rows;
    rows.reserve(active.size());
    for (const k::LinearConstraint& constraint : active) {
        std::vector<Wide> coefficients(variables, 0);
        for (const auto& [variable, coefficient] : constraint.terms) {
            coefficients[variable] = coefficient;
        }
        rows.emplace_back(std::move(coefficients), constraint.constant);
    }
    for (std::size_t variable = 0; variable < variables; ++variable) {
        if (variable == keep) {
            continue;
        }
        std::vector<std::pair<std::vector<Wide>, Wide>> next;
        std::vector<const std::pair<std::vector<Wide>, Wide>*> upper;
        std::vector<const std::pair<std::vector<Wide>, Wide>*> lower;
        for (const auto& row : rows) {
            if (row.first[variable] > 0) {
                upper.push_back(&row);
            } else if (row.first[variable] < 0) {
                lower.push_back(&row);
            } else {
                next.push_back(row);
            }
        }
        for (const auto* up : upper) {
            for (const auto* down : lower) {
                const Wide a = up->first[variable];
                const Wide b = -down->first[variable];
                std::vector<Wide> combined(variables, 0);
                for (std::size_t index = 0; index < variables; ++index) {
                    Wide left = 0;
                    Wide right = 0;
                    if (!multiply(b, up->first[index], left) || !multiply(a, down->first[index], right) ||
                        !add(left, right)) {
                        return std::nullopt;
                    }
                    combined[index] = left;
                }
                Wide left = 0;
                Wide right = 0;
                if (!multiply(b, up->second, left) || !multiply(a, down->second, right) || !add(left, right)) {
                    return std::nullopt;
                }
                next.emplace_back(std::move(combined), left);
                if (next.size() > kMaxRows) {
                    return std::nullopt;
                }
            }
        }
        rows = std::move(next);
    }
    Interval interval;
    for (const auto& [coefficients, constant] : rows) {
        const Wide coefficient = coefficients[keep];
        if (coefficient > 0) {
            // coefficient * keep <= -constant
            const Wide bound = floor_divide(-constant, coefficient);
            interval.highest = interval.highest ? std::min(*interval.highest, bound) : bound;
        } else if (coefficient < 0) {
            // keep >= constant / -coefficient
            const Wide bound = -floor_divide(-constant, -coefficient);
            interval.lowest = interval.lowest ? std::max(*interval.lowest, bound) : bound;
        }
    }
    return interval;
}

class Search {
  public:
    explicit Search(const k::ArithmeticSystem& system)
        : system_(system),
          active_(system.constraints),
          split_(system.disjunctions.size(), false),
          pinned_(system.variables.size(), false) {}

    std::optional<k::ArithmeticCertificate> solve() {
        if (++nodes_ > kMaxSearchNodes) {
            return std::nullopt;
        }
        // Substituting equalities first, and combining every pair of rows
        // only where that is abandoned.
        bool abandoned = false;
        if (auto multipliers = eliminate(active_, system_.variables.size(), true, abandoned)) {
            return farkas(*multipliers);
        }
        if (abandoned) {
            if (auto multipliers = eliminate(active_, system_.variables.size(), false, abandoned)) {
                return farkas(*multipliers);
            }
        }
        for (std::size_t index = 0; index < system_.disjunctions.size(); ++index) {
            if (split_[index]) {
                continue;
            }
            split_[index] = true;
            auto first = descend(system_.disjunctions[index][0]);
            std::optional<k::ArithmeticCertificate> second;
            if (first) {
                second = descend(system_.disjunctions[index][1]);
            }
            split_[index] = false;
            if (!first || !second) {
                return std::nullopt;
            }
            return k::ArithmeticCertificate{k::DisjunctionCases{static_cast<std::uint32_t>(index),
                                                                k::Box<k::ArithmeticCertificate>{std::move(*first)},
                                                                k::Box<k::ArithmeticCertificate>{std::move(*second)}}};
        }
        for (std::size_t index = 0; index < system_.variables.size(); ++index) {
            const k::ArithmeticVariable& variable = system_.variables[index];
            if (variable.role != k::VariableRole::Wrap || pinned_[index] || variable.lowest > variable.highest ||
                variable.highest - variable.lowest >= kMaxPinnedRange) {
                continue;
            }
            pinned_[index] = true;
            auto result = pin(static_cast<std::uint32_t>(index), variable.lowest, variable.highest);
            pinned_[index] = false;
            return result;
        }
        // A multiple whose range is too wide to walk, or unknown, and a
        // quotient, which is an integer the constraints may pin only as one,
        // are examined over the values the standing constraints leave them,
        // or around zero where those are too many: below the window, each
        // value in it, and above it. The cases cover every integer, so this
        // adds no assumption; it only lets the constraints decide a value the
        // relaxation over the rationals leaves fractional.
        for (std::size_t index = 0; index < system_.variables.size(); ++index) {
            const k::ArithmeticVariable& variable = system_.variables[index];
            const auto* primitive = std::get_if<k::Prim>(&variable.term.node);
            const bool quotient =
                variable.role == k::VariableRole::Value && primitive != nullptr && primitive->op == k::PrimOp::Quotient;
            if ((variable.role != k::VariableRole::Wrap && !quotient) || pinned_[index]) {
                continue;
            }
            const auto window = window_of(index);
            if (!window) {
                continue;
            }
            pinned_[index] = true;
            auto result = pin(static_cast<std::uint32_t>(index), window->first, window->second);
            pinned_[index] = false;
            return result;
        }
        return std::nullopt;
    }

  private:
    // Where to examine a variable value by value: the integers the standing
    // constraints leave it, when they are few; otherwise, for a multiple, the
    // values around zero within its hint. None for a quotient the constraints
    // do not narrow, since nothing then says where its value lies.
    std::optional<std::pair<Wide, Wide>> window_of(std::size_t index) const {
        const k::ArithmeticVariable& variable = system_.variables[index];
        if (const auto interval = project(active_, system_.variables.size(), index);
            interval && interval->lowest && interval->highest) {
            // No integer between the bounds: any one value splits the line
            // into cases the rationals already refute.
            if (*interval->lowest > *interval->highest) {
                return std::pair{*interval->highest, *interval->highest};
            }
            if (*interval->highest - *interval->lowest < kMaxPinnedRange) {
                return std::pair{*interval->lowest, *interval->highest};
            }
        }
        if (variable.role != k::VariableRole::Wrap) {
            return std::nullopt;
        }
        Wide lowest = -kPinnedWindow;
        Wide highest = kPinnedWindow;
        if (variable.lowest <= variable.highest) {
            lowest = std::max(lowest, variable.lowest);
            highest = std::min(highest, variable.highest);
            if (lowest > highest) {
                lowest = highest = variable.lowest;
            }
        }
        return std::pair{lowest, highest};
    }

    // The multiple is below its range, or it is each value in turn, or it is
    // above its range. The kernel checks that every case is refuted.
    std::optional<k::ArithmeticCertificate> pin(std::uint32_t variable, Wide lowest, Wide highest) {
        return split(
            variable, lowest - 1, [&] { return solve(); }, [&] { return pin_from(variable, lowest, highest); });
    }

    // Standing: variable >= value.
    std::optional<k::ArithmeticCertificate> pin_from(std::uint32_t variable, Wide value, Wide highest) {
        return split(
            variable, value, [&] { return solve(); },
            [&] { return value >= highest ? solve() : pin_from(variable, value + 1, highest); });
    }

    // variable <= value | variable >= value + 1
    std::optional<k::ArithmeticCertificate> split(
        std::uint32_t variable, Wide value, const std::function<std::optional<k::ArithmeticCertificate>()>& below,
        const std::function<std::optional<k::ArithmeticCertificate>()>& above) {
        if (value > std::numeric_limits<std::int64_t>::max() - 1 ||
            value < std::numeric_limits<std::int64_t>::min() + 1) {
            return std::nullopt;
        }
        k::LinearConstraint at_most{{{variable, Wide{1}}}, -value};
        k::LinearConstraint at_least{{{variable, Wide{-1}}}, value + 1};
        active_.push_back(std::move(at_most));
        auto first = below();
        active_.pop_back();
        if (!first) {
            return std::nullopt;
        }
        active_.push_back(std::move(at_least));
        auto second = above();
        active_.pop_back();
        if (!second) {
            return std::nullopt;
        }
        return k::ArithmeticCertificate{k::IntegerSplit{{{variable, std::int64_t{1}}},
                                                        static_cast<std::int64_t>(-value),
                                                        k::Box<k::ArithmeticCertificate>{std::move(*first)},
                                                        k::Box<k::ArithmeticCertificate>{std::move(*second)}}};
    }

    std::optional<k::ArithmeticCertificate> descend(const k::LinearConstraint& added) {
        active_.push_back(added);
        auto result = solve();
        active_.pop_back();
        return result;
    }

    static std::optional<k::ArithmeticCertificate> farkas(const std::vector<Wide>& multipliers) {
        k::FarkasSum sum;
        for (std::size_t index = 0; index < multipliers.size(); ++index) {
            if (multipliers[index] == 0) {
                continue;
            }
            if (multipliers[index] < 0) {
                return std::nullopt;
            }
            sum.multipliers.emplace_back(static_cast<std::uint32_t>(index), multipliers[index]);
        }
        if (sum.multipliers.empty()) {
            return std::nullopt;
        }
        return k::ArithmeticCertificate{std::move(sum)};
    }

    const k::ArithmeticSystem& system_;
    std::vector<k::LinearConstraint> active_;
    std::vector<bool> split_;
    std::vector<bool> pinned_;
    std::size_t nodes_ = 0;
};

} // namespace

std::optional<kernel::ArithmeticCertificate> refute(const kernel::ArithmeticSystem& system) {
    Search search(system);
    return search.solve();
}

} // namespace cppl::refutation
