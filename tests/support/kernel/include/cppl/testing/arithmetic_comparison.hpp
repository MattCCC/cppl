#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"

#include <algorithm>
#include <expected>

namespace cppl::testing {

// Compare the entire ordered representation, including producer hints and
// the precise refusal. Satisfiability alone would miss renumbered variables.
inline bool same_arithmetic_result(const std::expected<kernel::ArithmeticSystem, kernel::CoreError>& a,
                                   const std::expected<kernel::ArithmeticSystem, kernel::CoreError>& b) {
    if (!a || !b) {
        return !a && !b && a.error().kind == b.error().kind && a.error().detail == b.error().detail;
    }
    const auto same_variable = [](const kernel::ArithmeticVariable& x, const kernel::ArithmeticVariable& y) {
        return x.role == y.role && x.type == y.type && x.term == y.term && x.lowest == y.lowest &&
               x.highest == y.highest;
    };
    return std::ranges::equal(a->variables, b->variables, same_variable) && a->constraints == b->constraints &&
           a->disjunctions == b->disjunctions;
}

} // namespace cppl::testing
