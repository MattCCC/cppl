#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"

#include <clang-c/Index.h>
#include <expected>
#include <optional>
#include <string>

// The calls of the compiler's `__builtin_expect(e, c)` (SPEC.md ARITH-019),
// and how the bridge finds that `c` is an integer constant expression
// (expectations.cpp).
namespace cppl::clangbridge::detail {

// The expression whose value the call `cursor` of `__builtin_expect(e, c)`
// returns: `e`, converted to `long` as Clang converted it. The expectation `c`
// is a hint to the optimizer and changes no value. An error says why `c` may
// not be evaluated, and nothing says that `cursor` is no call of the builtin.
//
// A `c` that is not a literal is only noted here. `parse` asks Clang about each
// one noted before it returns the unit, and refuses the unit for any that is
// not an integer constant expression.
std::optional<std::expected<CXCursor, std::string>> expected_value(CXCursor cursor);

// What `parse` returns of a unit, before the expectations noted in it are asked
// about (bridge.cpp). Only `parse` calls it.
std::expected<TranslationUnit, std::string> parse_unit(const ParseRequest& request);

} // namespace cppl::clangbridge::detail
