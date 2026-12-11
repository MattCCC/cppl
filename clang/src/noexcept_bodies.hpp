#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>

// A verified function declared not to throw (noexcept_bodies.cpp, where the
// refusal is documented).
namespace cppl::clangbridge::detail {

// Why the body `body` of the verified function `function` is refused, when
// the function is declared not to throw and an exception may still reach its
// end: the first `throw`, or call of a function not declared not to throw, in
// source order, outside the unsafe blocks and the declarations the projector
// marked with `prefix`.
std::optional<std::string> noexcept_escape(CXCursor function, CXCursor body, const std::string& prefix);

} // namespace cppl::clangbridge::detail
