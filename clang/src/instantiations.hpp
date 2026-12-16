#pragma once

#include "collect.hpp"
#include "cppl/clang/ast.hpp"

#include <clang-c/Index.h>
#include <vector>

// Which specializations of a unit's verified templates C++ instantiated
// (instantiations.cpp).
namespace cppl::clangbridge::detail {

// Adds to `collector` every specialization of a verified function template, and
// every instantiated member of a verified class template, that `unit`
// instantiates, with the specializations of their contracts, and pairs each
// member template's contract with the body that names it. What cannot be shown
// to have been found is returned as a refusal (SPEC.md TEMPLATE-001).
[[nodiscard]] std::vector<Diagnostic> collect_instantiations(CXIndex index, CXTranslationUnit unit,
                                                             Collector& collector);

} // namespace cppl::clangbridge::detail
