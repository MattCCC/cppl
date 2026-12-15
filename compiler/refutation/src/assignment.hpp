#pragma once

// An integer assignment that satisfies an arithmetic system. A system with one
// has no refutation, so finding one ends the search for a certificate without
// changing what that search returns. The assignment is looked for within a
// fixed number of steps and checked row by row over exact integers before it
// counts; finding none says nothing about the system.

#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/types.hpp"

#include <optional>
#include <vector>

namespace cppl::refutation {

// The value of each variable in an assignment that satisfies every constraint
// of `system` and a side of each of its disjunctions, where one is found.
[[nodiscard]] std::optional<std::vector<kernel::Wide>> solution(const kernel::ArithmeticSystem& system);

} // namespace cppl::refutation
