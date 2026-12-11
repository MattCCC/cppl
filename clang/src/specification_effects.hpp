#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>

// A side effect written in a specification (specification_effects.cpp, where
// the refusal is documented).
namespace cppl::clangbridge::detail {

// Why the specification expression the projector stated as the function body
// `body` is refused, when evaluating it would write: the first assignment,
// compound assignment, increment or decrement in source order.
std::optional<std::string> specification_effect(CXCursor body);

// Why the body `body` of a verified function is refused, when a clause written
// in it, a declaration the projector marked with `prefix`, would write.
std::optional<std::string> clause_effect(CXCursor body, const std::string& prefix);

} // namespace cppl::clangbridge::detail
