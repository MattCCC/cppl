#include "assignment.hpp"

#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::refutation {

namespace {

namespace k = kernel;
using Wide = k::Wide;

// The one integer of the core without a negation.
constexpr Wide kLeast = std::numeric_limits<Wide>::min();
// Where a value no constraint bounds is looked for.
constexpr Wide kFarthest = Wide{1} << 66;
// Values tried, in all.
constexpr std::size_t kMaxTrials = 64;
// Passes over the constraints after each value tried.
constexpr std::size_t kMaxPasses = 12;

// The integers a variable may still take.
struct Domain {
    Wide low = -kFarthest;
    Wide high = kFarthest;

    [[nodiscard]] bool single() const {
        return low == high;
    }
};

class Assignment {
  public:
    explicit Assignment(const k::ArithmeticSystem& system) : system_(system) {}

    [[nodiscard]] std::optional<std::vector<Wide>> found() {
        State state{std::vector<Domain>(system_.variables.size()), std::vector<Side>(system_.disjunctions.size())};
        for (std::size_t index = 0; index < system_.variables.size(); ++index) {
            const k::ArithmeticVariable& variable = system_.variables[index];
            const Domain hinted{std::max(variable.lowest, -kFarthest), std::min(variable.highest, kFarthest)};
            if (variable.role == k::VariableRole::Wrap && hinted.low <= hinted.high) {
                state.domains[index] = hinted;
            }
        }
        if (!narrowed(state) || !assign(std::move(state))) {
            return std::nullopt;
        }
        return std::move(values_);
    }

  private:
    // Which side of a disjunction is taken to hold.
    enum class Side : std::uint8_t { Open, First, Second };

    struct State {
        std::vector<Domain> domains;
        std::vector<Side> sides;
    };

    // The least value of `row` over `domains`, where the core's integers hold
    // every intermediate.
    static bool least(const k::LinearConstraint& row, const std::vector<Domain>& domains, Wide& value) {
        value = row.constant;
        for (const auto& [variable, coefficient] : row.terms) {
            const Domain& domain = domains[variable];
            Wide product = 0;
            if (__builtin_mul_overflow(coefficient, coefficient > 0 ? domain.low : domain.high, &product) ||
                __builtin_add_overflow(value, product, &value)) {
                return false;
            }
        }
        return true;
    }

    // Takes from each variable of `row` the values `row <= 0` excludes. False
    // where one has none left.
    static bool narrow(const k::LinearConstraint& row, std::vector<Domain>& domains, bool& changed) {
        Wide lowest = 0;
        if (!least(row, domains, lowest) || lowest == kLeast) {
            return true;
        }
        if (lowest > 0) {
            return false;
        }
        for (const auto& [variable, coefficient] : row.terms) {
            if (coefficient == kLeast) {
                continue;
            }
            Domain& domain = domains[variable];
            // |coefficient| * (how far the variable is from its end) <= -lowest
            const Wide scale = coefficient > 0 ? coefficient : -coefficient;
            const Wide width = domain.high - domain.low;
            Wide farthest = 0;
            if (!__builtin_mul_overflow(scale, width, &farthest) && farthest <= -lowest) {
                continue;
            }
            const Wide reach = k::divide(-lowest, scale);
            if (reach < width) {
                (coefficient > 0 ? domain.high : domain.low) =
                    coefficient > 0 ? domain.low + reach : domain.high - reach;
                changed = true;
            }
        }
        return true;
    }

    // Applies every constraint, and the side of each disjunction the domains
    // leave, until nothing changes or the passes are used up.
    bool narrowed(State& state) const {
        bool changed = true;
        for (std::size_t pass = 0; changed && pass < kMaxPasses; ++pass) {
            changed = false;
            for (const k::LinearConstraint& row : system_.constraints) {
                if (!narrow(row, state.domains, changed)) {
                    return false;
                }
            }
            for (std::size_t index = 0; index < system_.disjunctions.size(); ++index) {
                const std::array<k::LinearConstraint, 2>& sides = system_.disjunctions[index];
                if (state.sides[index] == Side::Open) {
                    Wide first = 0;
                    Wide second = 0;
                    const bool first_out = least(sides[0], state.domains, first) && first > 0;
                    const bool second_out = least(sides[1], state.domains, second) && second > 0;
                    if (first_out && second_out) {
                        return false;
                    }
                    if (!first_out && !second_out) {
                        continue;
                    }
                    state.sides[index] = first_out ? Side::Second : Side::First;
                }
                if (!narrow(sides[state.sides[index] == Side::First ? 0 : 1], state.domains, changed)) {
                    return false;
                }
            }
        }
        return true;
    }

    // Gives the variable with the fewest values left each of a few of them in
    // turn, and the rest theirs under it.
    bool assign(State state) {
        std::size_t chosen = state.domains.size();
        for (std::size_t index = 0; index < state.domains.size(); ++index) {
            const Domain& domain = state.domains[index];
            if (!domain.single() &&
                (chosen == state.domains.size() ||
                 domain.high - domain.low < state.domains[chosen].high - state.domains[chosen].low)) {
                chosen = index;
            }
        }
        if (chosen == state.domains.size()) {
            if (!holds(state)) {
                return false;
            }
            for (const Domain& domain : state.domains) {
                values_.push_back(domain.low);
            }
            return true;
        }
        const Domain domain = state.domains[chosen];
        std::vector<Wide> tried;
        for (const Wide near :
             {Wide{0}, Wide{1}, domain.low, domain.high, domain.low + (domain.high - domain.low) / 2}) {
            const Wide value = std::clamp(near, domain.low, domain.high);
            if (std::ranges::contains(tried, value)) {
                continue;
            }
            if (++trials_ > kMaxTrials) {
                return false;
            }
            tried.push_back(value);
            State next = state;
            next.domains[chosen] = Domain{value, value};
            if (narrowed(next) && assign(std::move(next))) {
                return true;
            }
        }
        return false;
    }

    // Whether the one value each variable has left satisfies the system.
    [[nodiscard]] bool holds(const State& state) const {
        const auto satisfies = [&](const k::LinearConstraint& row) {
            Wide value = 0;
            return least(row, state.domains, value) && value <= 0;
        };
        return std::ranges::all_of(system_.constraints, satisfies) &&
               std::ranges::all_of(system_.disjunctions,
                                   [&](const auto& sides) { return satisfies(sides[0]) || satisfies(sides[1]); });
    }

    const k::ArithmeticSystem& system_;
    std::size_t trials_ = 0;
    std::vector<Wide> values_;
};

} // namespace

std::optional<std::vector<Wide>> solution(const k::ArithmeticSystem& system) {
    return Assignment(system).found();
}

} // namespace cppl::refutation
