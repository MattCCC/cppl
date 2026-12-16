#pragma once

#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <optional>
#include <vector>

namespace cppl::refutation {

// The most rows an elimination holds at once.
inline constexpr std::size_t kMaxRows = 4096;

// Fourier-Motzkin elimination. Returns the multiples of `active` that sum to a
// positive constant, if the rational relaxation is already infeasible. With
// `substituting`, a variable an equality states is eliminated first, by
// substituting the equality into each other row that mentions it: that is the
// same projection, and leaves at most as many rows as it was given, where
// combining every pair would multiply them at each step. `abandoned` is set
// when the rows outgrow the bound or a value the core's integers, so that the
// relaxation is neither refuted nor shown feasible.
[[nodiscard]] std::optional<std::vector<kernel::Wide>> eliminate(const std::vector<kernel::LinearConstraint>& active,
                                                                 std::size_t variables, bool substituting,
                                                                 bool& abandoned);

// The integers a variable may take: the least and greatest, where bounded.
struct Interval {
    std::optional<kernel::Wide> lowest;
    std::optional<kernel::Wide> highest;
};

// Where `active` leaves the variable `keep` over the rationals, found by
// eliminating every other one. A hint for where to split, and nothing more; the
// kernel checks every case. None where the rows outgrow the bound, or a value
// the core's integers.
[[nodiscard]] std::optional<Interval> project(const std::vector<kernel::LinearConstraint>& active,
                                              std::size_t variables, std::size_t keep);

} // namespace cppl::refutation
