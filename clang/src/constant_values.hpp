#pragma once

#include "cppl/source/refinement_index.hpp"

#include <clang-c/Index.h>
#include <optional>

// The integers an expression is decided to be wherever it is evaluated
// (constant_values.cpp).
namespace cppl::clangbridge::detail {

// The integer `expression` is at every evaluation of it, where C++ guarantees
// one and evaluating it does nothing else, or nothing. That Clang folds it is no
// such guarantee: it folds an operation that is undefined, drops what a comma
// operator does first and reads a constant whose initializer is none.
std::optional<source::RefinementIndex> constant_value(CXCursor expression);

// During static initialization every variable read must already be initialized.
bool constant_at_startup(CXCursor expression);

} // namespace cppl::clangbridge::detail
