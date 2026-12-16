#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <vector>

// A verified function declared not to throw (noexcept_bodies.cpp, where the
// refusal is documented).
namespace cppl::clangbridge::detail {

// Why the body `body` of the verified function `function` is refused, when
// the function is declared not to throw and an exception may still reach its
// end: the first `throw`, or call of a function not declared not to throw, that
// no `catch (...)` around it catches, outside the unsafe blocks and the
// declarations the projector marked with `prefix`.
std::optional<std::string> noexcept_escape(CXCursor function, CXCursor body, const std::string& prefix);

// Visits with `visitor` what of `statement`, a `try` statement whose last
// handler is `catch (...)`, an exception may still leave it by: its handlers,
// and the body of each lambda its block writes, which may run elsewhere. False,
// with nothing visited, for any other statement ([except.handle]).
bool scan_caught(CXCursor statement, CXCursorVisitor visitor, CXClientData data);

// The unsafe blocks `body` holds that an exception may leave it from: every one
// but those a `catch (...)` around them catches.
std::vector<CXCursor> uncaught_unsafe_blocks(CXCursor body, const std::string& prefix);

} // namespace cppl::clangbridge::detail
