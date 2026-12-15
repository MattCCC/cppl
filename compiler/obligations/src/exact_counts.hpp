#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <utility>

namespace cppl::obligations::detail::exact_counts {

// Storage bounds and rankings are relations on integer values, not C++
// binary expressions. In particular usual arithmetic conversions must not
// turn a negative index into a large unsigned index or wrap an extent.
// Convert to the existing unbounded integer domain without narrowing.
inline kernel::Term value(kernel::IntType from, kernel::Term term) {
    if (kernel::is_unbounded(from))
        return term;
    return kernel::Term::primitive(kernel::PrimOp::Convert, kernel::kMathInteger, {std::move(term)});
}

inline kernel::Proposition nonnegative(const kernel::Term& term) {
    return kernel::predicate(kernel::Term::primitive(kernel::PrimOp::LessEqual, kernel::kMathInteger,
                                                     {kernel::Term::literal(kernel::kMathInteger, 0), term}),
                             true);
}

inline kernel::Proposition at_most(kernel::Term required, kernel::Term available) {
    auto nonnegative_required = nonnegative(required);
    auto enough = kernel::predicate(kernel::Term::primitive(kernel::PrimOp::LessEqual, kernel::kMathInteger,
                                                            {std::move(required), std::move(available)}),
                                    true);
    return kernel::Proposition::conjunction(std::move(nonnegative_required), std::move(enough));
}

inline kernel::Proposition inside(kernel::Term index, kernel::Term extent) {
    auto nonnegative_index = nonnegative(index);
    auto below = kernel::predicate(
        kernel::Term::primitive(kernel::PrimOp::Less, kernel::kMathInteger, {std::move(index), std::move(extent)}),
        true);
    return kernel::Proposition::conjunction(std::move(nonnegative_index), std::move(below));
}

} // namespace cppl::obligations::detail::exact_counts
