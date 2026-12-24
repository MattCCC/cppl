#pragma once

#include "collect.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <vector>

// Functions and variables of the program under a symbol the compiler takes for
// the library's or for its own (symbol_refusals.cpp).
namespace cppl::clangbridge::detail {

// A function or variable the program defines under such a symbol.
struct TakenDefinition {
    CXCursor declaration = clang_getNullCursor();
    // Whom the compiler takes it for, as a clause.
    std::string clause;
    // What its author can do instead.
    std::string remedy;
};

// Each one the unit defines outside a system header, but for what `selection`
// names as generated for the analysis. Nothing where Clang could not enumerate
// what the unit declares.
[[nodiscard]] std::optional<std::vector<TakenDefinition>> taken_definitions(CXIndex index, CXTranslationUnit unit,
                                                                            const Selection& selection);

// A refusal of each of those, and of each function `collector` found verified
// under such a symbol, wherever it is defined (SPEC.md DECLCOVER-031).
[[nodiscard]] std::vector<Diagnostic> symbol_refusals(CXIndex index, CXTranslationUnit unit,
                                                      const Collector& collector);

} // namespace cppl::clangbridge::detail
