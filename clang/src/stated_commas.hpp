#pragma once

#include "collect.hpp"
#include "cppl/clang/ast.hpp"

#include <vector>

namespace cppl::clangbridge::detail {

// The refusals of the propositions `collector` selected that are written as a
// comma expression, each once and at its comma (stated_commas.cpp; SPEC.md
// SPECEXPR-009).
[[nodiscard]] std::vector<Diagnostic> stated_comma_refusals(const Collector& collector);

} // namespace cppl::clangbridge::detail
