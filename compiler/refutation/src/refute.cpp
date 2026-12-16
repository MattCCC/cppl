#include "cppl/refutation/refute.hpp"

#include "assignment.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/term.hpp"
#include "elimination.hpp"
#include "integer_rounding.hpp"
#include "sparse_row.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::refutation {

namespace {

namespace k = kernel;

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

// Passes over the standing constraints for rows to round one search may make.
// A claim that holds needs rounding at few nodes; one that does not would
// otherwise round at every node it spends, and past this bound is searched
// over the rationals and the splits below alone.
constexpr std::size_t kMaxRoundings = 128;

// The bounds each variable has from the rows that name it alone, and each
// row's bound on `target` given those of its other variables: the least and
// greatest integer the rows leave `target`, where they bound it. Arithmetic
// that would leave the core's integers bounds nothing.
Interval propagated(const std::vector<k::LinearConstraint>& active, const k::ArithmeticSystem& system,
                    std::size_t target) {
    std::vector<Interval> alone(system.variables.size());
    for (const k::LinearConstraint& row : active) {
        if (row.terms.size() != 1) {
            continue;
        }
        const auto& [variable, coefficient] = row.terms.front();
        Interval& bound = alone[variable];
        if (coefficient > 0) {
            const Wide highest = floor_divide(-row.constant, coefficient);
            bound.highest = bound.highest ? std::min(*bound.highest, highest) : highest;
        } else if (coefficient < 0) {
            const Wide lowest = -floor_divide(-row.constant, -coefficient);
            bound.lowest = bound.lowest ? std::max(*bound.lowest, lowest) : lowest;
        }
    }
    Interval result = alone[target];
    if (const k::ArithmeticVariable& variable = system.variables[target]; variable.lowest <= variable.highest) {
        result.lowest = result.lowest ? std::max(*result.lowest, variable.lowest) : variable.lowest;
        result.highest = result.highest ? std::min(*result.highest, variable.highest) : variable.highest;
    }
    for (const k::LinearConstraint& row : active) {
        Wide own = 0;
        Wide least = row.constant; // the row's least value apart from `target`
        bool bounded = true;
        for (const auto& [variable, coefficient] : row.terms) {
            if (variable == target) {
                own = coefficient;
                continue;
            }
            const auto& extreme = coefficient > 0 ? alone[variable].lowest : alone[variable].highest;
            Wide product = 0;
            bounded = bounded && extreme && multiply(coefficient, *extreme, product) && add(least, product);
        }
        if (own == 0 || !bounded) {
            continue;
        }
        // own * target + least <= 0
        if (own > 0) {
            const Wide highest = floor_divide(-least, own);
            result.highest = result.highest ? std::min(*result.highest, highest) : highest;
        } else {
            const Wide lowest = -floor_divide(-least, -own);
            result.lowest = result.lowest ? std::max(*result.lowest, lowest) : lowest;
        }
    }
    return result;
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
        if (auto refuted = relaxation_refuted()) {
            return refuted;
        }
        // An assignment satisfying the whole system leaves nothing to search
        // for, which the cases below would each have to find for themselves.
        if (nodes_ == 1) {
            solution_ = solution(system_);
            if (solution_) {
                return std::nullopt;
            }
        }
        // Rows rounded over the integers that refute the rationals with the
        // standing constraints: a wrap whose bounds leave it no integer, or
        // a remainder by 4 of a multiple of 400 that is not 0. Each is taken
        // as a split whose other case contradicts the row it rounds.
        if (auto cuts = refuting_cuts()) {
            return apply(*cuts, 0);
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

    // The assignment satisfying the system the search ended at, if it did.
    std::optional<std::vector<Wide>>& found_solution() {
        return solution_;
    }

  private:
    // The cuts, none already standing, that the rationals use to refute the
    // standing constraints with every such cut added; none if they do not.
    std::optional<std::vector<Cut>> refuting_cuts() {
        std::vector<Cut> cuts = rounded();
        if (cuts.empty()) {
            return std::nullopt;
        }
        const std::size_t standing = active_.size();
        for (const Cut& cut : cuts) {
            active_.push_back(at_most(cut));
        }
        bool abandoned = false;
        const auto multipliers = eliminate(active_, system_.variables.size(), true, abandoned);
        active_.resize(standing);
        if (!multipliers) {
            return std::nullopt;
        }
        std::vector<Cut> used;
        for (std::size_t index = 0; index < cuts.size(); ++index) {
            if ((*multipliers)[standing + index] != 0) {
                used.push_back(std::move(cuts[index]));
            }
        }
        if (used.empty()) {
            return std::nullopt;
        }
        return used;
    }

    // The cuts the standing constraints allow, within the bound on passes.
    std::vector<Cut> rounded() {
        if (roundings_ >= kMaxRoundings) {
            return {};
        }
        ++roundings_;
        return integer_cuts(active_);
    }

    // Takes `cuts[from..]` in turn: in the case above each, the row it rounds
    // is contradicted; below each, the next is taken, and then the rationals
    // refute the constraints with every one standing.
    std::optional<k::ArithmeticCertificate> apply(const std::vector<Cut>& cuts, std::size_t from) {
        if (from == cuts.size()) {
            return solve();
        }
        return split(cuts[from].form, cuts[from].bound, [&] { return apply(cuts, from + 1); }, [&] { return solve(); });
    }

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
        return split({{variable, std::int64_t{1}}}, static_cast<std::int64_t>(value), below, above);
    }

    // form <= value | form >= value + 1
    std::optional<k::ArithmeticCertificate> split(
        const std::vector<std::pair<std::uint32_t, std::int64_t>>& form, std::int64_t value,
        const std::function<std::optional<k::ArithmeticCertificate>()>& below,
        const std::function<std::optional<k::ArithmeticCertificate>()>& above) {
        if (value >= std::numeric_limits<std::int64_t>::max() || value <= std::numeric_limits<std::int64_t>::min()) {
            return std::nullopt;
        }
        k::LinearConstraint at_most{{}, -Wide{value}};
        k::LinearConstraint at_least{{}, Wide{value} + 1};
        for (const auto& [variable, coefficient] : form) {
            at_most.terms.emplace_back(variable, Wide{coefficient});
            at_least.terms.emplace_back(variable, -Wide{coefficient});
        }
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
        return k::ArithmeticCertificate{k::IntegerSplit{form, -value,
                                                        k::Box<k::ArithmeticCertificate>{std::move(*first)},
                                                        k::Box<k::ArithmeticCertificate>{std::move(*second)}}};
    }

  public:
    // Every wrap the rows leave one integer, pinned to it before anything
    // else, then the search: a comparison of machine integers wraps their
    // difference, and its disequality refutes nothing until that wrap is
    // known, which splitting disjunctions in order reaches last. The rows
    // themselves refute every other value, so the pins add no case.
    std::optional<k::ArithmeticCertificate> settle() {
        std::vector<std::pair<std::uint32_t, Wide>> fixed;
        for (std::size_t index = 0; index < system_.variables.size(); ++index) {
            if (system_.variables[index].role != k::VariableRole::Wrap) {
                continue;
            }
            const Interval interval = propagated(active_, system_, index);
            if (interval.lowest && interval.highest && *interval.lowest == *interval.highest) {
                fixed.emplace_back(static_cast<std::uint32_t>(index), *interval.highest);
            }
        }
        return pin_fixed(fixed, 0);
    }

  private:
    std::optional<k::ArithmeticCertificate> descend(const k::LinearConstraint& added) {
        active_.push_back(added);
        auto result = solve();
        active_.pop_back();
        return result;
    }

    // The rational relaxation of the standing rows, refuted: substituting
    // equalities first, and combining every pair of rows only where that is
    // abandoned.
    std::optional<k::ArithmeticCertificate> relaxation_refuted() const {
        bool abandoned = false;
        if (auto multipliers = eliminate(active_, system_.variables.size(), true, abandoned)) {
            return farkas(*multipliers);
        }
        if (abandoned) {
            if (auto multipliers = eliminate(active_, system_.variables.size(), false, abandoned)) {
                return farkas(*multipliers);
            }
        }
        return std::nullopt;
    }

    // variable <= value - 1 | variable >= value, and then variable <= value |
    // variable >= value + 1, where the rows refute the outer two.
    std::optional<k::ArithmeticCertificate> pin_fixed(const std::vector<std::pair<std::uint32_t, Wide>>& fixed,
                                                      std::size_t next) {
        if (next == fixed.size()) {
            return solve();
        }
        const auto [variable, value] = fixed[next];
        pinned_[variable] = true;
        auto result = split(
            variable, value - 1, [&] { return solve(); },
            [&] {
                return split(variable, value, [&] { return pin_fixed(fixed, next + 1); }, [&] { return solve(); });
            });
        pinned_[variable] = false;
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
    std::size_t roundings_ = 0;
    std::optional<std::vector<Wide>> solution_;
};

} // namespace

std::optional<kernel::ArithmeticCertificate> refute(const kernel::ArithmeticSystem& system) {
    return examine(system).certificate;
}

Outcome examine(const kernel::ArithmeticSystem& system) {
    Search search(system);
    if (auto refuted = search.solve()) {
        return {std::move(refuted), std::nullopt};
    }
    if (search.found_solution()) {
        return {std::nullopt, std::move(search.found_solution())};
    }
    // Where splitting disjunctions in order, and pinning only after, refutes
    // nothing within its bound, the system is searched again, settled, with a
    // bound of its own. A refutation found before is found exactly as before.
    if (system.disjunctions.empty()) {
        return {};
    }
    Search settled(system);
    return {settled.settle(), std::nullopt};
}

} // namespace cppl::refutation
