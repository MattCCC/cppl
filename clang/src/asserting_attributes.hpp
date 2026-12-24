#pragma once

#include "collect.hpp"
#include "cppl/clang/ast.hpp"

#include <clang-c/Index.h>
#include <string_view>
#include <vector>

// Attributes that assert a fact of a verified function the compiler then
// assumes (asserting_attributes.cpp, where each is documented).
namespace cppl::clangbridge::detail {

// Whether an attribute written `name`, in any spelling, stands on `declaration`
// itself.
[[nodiscard]] bool has_attribute(CXCursor declaration, std::string_view name);

// Each attribute on a declaration of a function `collector` found verified, on
// any redeclaration and on a parameter included, that asserts a fact nothing
// proves, refused where it stands (SPEC.md DECLCOVER-021).
[[nodiscard]] std::vector<Diagnostic> asserting_attribute_refusals(const Collector& collector);

} // namespace cppl::clangbridge::detail
