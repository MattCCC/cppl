#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>

// The proof-only mathematical integers `@Z` and `@N` as the bridge reads them
// (SPEC.md 19.1), documented in domains.cpp.
namespace cppl::clangbridge::detail {

// Whether a canonical type is one of the two domains the projector declared for
// the analysis text, and which: true for `@N`, false for `@Z`.
std::optional<bool> mathematical_domain(CXType canonical);

// The expression a domain operation, a conversion into a domain, or a cast out
// of one denotes, or nothing when the cursor is none of them.
std::optional<Expr> domain_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                      unsigned depth);

// Whether C++ checks the initializer of the constant `variable` to be a
// constant expression, so that the value Clang computes for it is the one it
// holds.
bool initializer_is_checked(CXCursor variable);

} // namespace cppl::clangbridge::detail
