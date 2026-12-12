#pragma once

// Rows the integers say more of than the rationals do (KERNEL.md 13). A row
// `g·f + c <= 0` whose unknowns' coefficients share a factor `g >= 2` that its
// constant does not bounds `f` by `floor(-c / g)` over the integers, which the
// rationals do not: that a multiple of 400 leaves no remainder by 4 is such a
// bound. The refutation search takes each as a split of the integers, `f <=
// bound` or `f >= bound + 1`, whose second case contradicts the row; the
// kernel checks both. Nothing here is trusted.

#include "cppl/kernel/linear.hpp"

#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

namespace cppl::refutation {

// `form <= bound`, with `form`'s unknowns in increasing order.
struct Cut {
    std::vector<std::pair<std::uint32_t, std::int64_t>> form;
    std::int64_t bound = 0;
};

// The cuts the rows of `active` allow, and those of the rows derived from them
// by substituting each equality for an unknown of coefficient 1, none of
// which a row of `active` already states. Bounded in number.
[[nodiscard]] std::vector<Cut> integer_cuts(const std::vector<kernel::LinearConstraint>& active, std::size_t variables);

// `form - bound <= 0`.
[[nodiscard]] kernel::LinearConstraint at_most(const Cut& cut);

} // namespace cppl::refutation
