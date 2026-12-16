#pragma once

#include "collect.hpp"
#include "cppl/clang/bridge.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <vector>

// Refinements written as template arguments of the standard library's modeled
// class templates (library_arguments.cpp).
namespace cppl::clangbridge::detail {

// Which modeled templates a written type or an expression may not name at a
// refined argument where it stands; one nested in another never may.
enum class LibraryTemplates : std::uint8_t {
    Sums,     // optional, variant and expected
    Contents, // the sums, and the sequences
    Every,    // these, and pair, tuple and array
};

[[nodiscard]] std::optional<RefinedTemplateArgument> refined_library_argument(
    CXCursor cursor, LibraryTemplates refused, const std::vector<Selection::Refinement>& known, bool nested = false,
    unsigned depth = 0);

// The same for a declaration or an expression of a verified declaration or
// body, refusing what no other rule does where it stands.
[[nodiscard]] std::optional<RefinedTemplateArgument> refined_library_use(
    CXCursor cursor, const std::vector<Selection::Refinement>& known);

} // namespace cppl::clangbridge::detail
