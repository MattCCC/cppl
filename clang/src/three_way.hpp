#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <expected>
#include <optional>
#include <string>

// A three-way comparison's result compared with literal 0 (three_way.cpp,
// where each is documented).
namespace cppl::clangbridge::detail {

// The comparison of the two operands of a built-in `<=>` that a test of its
// result with literal 0 performs.
struct ThreeWayTest {
    BinaryOp op = BinaryOp::Unsupported;
    CXCursor left = clang_getNullCursor();
    CXCursor right = clang_getNullCursor();
};

[[nodiscard]] std::optional<std::expected<ThreeWayTest, std::string>> three_way_test(CXCursor call);

// Ordering of two values by a library operator, including the C++20
// rewrite to a comparison of the library's operator<=> with zero.
[[nodiscard]] std::optional<ThreeWayTest> library_order(CXCursor call);

Expr build_three_way_test(const ThreeWayTest& test, CXCursor call, const Signature& signature, const Locals& locals,
                          unsigned depth);

} // namespace cppl::clangbridge::detail
