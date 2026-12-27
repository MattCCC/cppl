#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <string_view>

// Equality and lexicographic order between standard products, and
// ordering two optional values (SPEC.md Annex J.1, J.3, J.6).
namespace cppl::clangbridge::detail {

struct ProductComparison {
    CXCursor left = clang_getNullCursor();
    CXCursor right = clang_getNullCursor();
    source::RepresentationKind family = source::RepresentationKind::None;
    bool equality = true; // `==`, and `!=` otherwise
    std::optional<BinaryOp> order = std::nullopt;
};

// The comparison the call `cursor` makes through the operator the library
// declares; nothing where it is another call.
[[nodiscard]] std::optional<ProductComparison> product_comparison(CXCursor cursor);

// Both operands must be settled before looking at any component.
Expr comparison_value(const ProductComparison& comparison, CXCursor cursor, const Signature& signature,
                      const Locals& locals, unsigned depth);

// Whether the program may apply a function `name` of its own, such as
// `operator==` or `swap`, to values of the class or enumeration `type`, which
// the library would then call for two values it holds: one taking that type, or
// a template, declared anywhere but in a namespace of the library's, which no
// program adds one to.
[[nodiscard]] bool overloads(CXType type, std::string_view name);

} // namespace cppl::clangbridge::detail
