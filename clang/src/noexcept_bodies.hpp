#pragma once

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

// A verified function declared not to throw (noexcept_bodies.cpp, where the
// refusal is documented).
namespace cppl::clangbridge::detail {

// A caller can omit an exceptional edge only for a resolved non-throwing
// declaration. An unresolved computed specification must still be checked
// for termination inside the definition (EXCEPT-001, EXCEPT-002).
[[nodiscard]] bool declared_non_throwing(CXCursor function);
[[nodiscard]] bool ends_the_program(CXCursor function, bool exception_in_type);

// Explicit scalar throws caught by a matching typed handler of this body.
// The operand's evaluation and all rethrows are still scanned independently.
[[nodiscard]] std::vector<CXCursor> caught_scalar_throws(CXCursor function, CXCursor body);
[[nodiscard]] bool caught_throw(CXCursor cursor, const std::vector<CXCursor>& caught);

// Why `body`, the body of the verified function `function` or its whole
// definition, is refused, when the function is declared not to throw and an
// exception may still reach its end: the first `throw`, or call of a function
// neither declared not to throw nor one of `verified`, the declarations marked
// verified, that no `catch (...)` around it catches, outside the unsafe blocks
// and the declarations the projector marked with `prefix`. Whether a verified
// callee's own body shows it not to throw is decided where every body is known
// (`BodyLowering::terminating_sites`).
std::optional<std::string> noexcept_escape(CXCursor function, CXCursor body, const std::string& prefix,
                                           const std::vector<std::size_t>* verified, bool exception_in_type);

// Visits with `visitor` what of `statement`, a `try` statement of `function`
// whose last handler is `catch (...)`, an exception may still leave it by: its
// handlers, and the body of each lambda its block writes, which may run
// elsewhere. False, with nothing visited, for any other statement, and for the
// function-try-block of a constructor or a destructor where a handler throws
// what it caught again ([except.handle], function_try.hpp).
bool scan_caught(CXCursor function, CXCursor statement, CXCursorVisitor visitor, CXClientData data);

// The unsafe blocks `body`, the body of `function`, holds that an exception may
// leave it from: every one but those a `catch (...)` around them catches.
std::vector<CXCursor> uncaught_unsafe_blocks(CXCursor function, CXCursor body, const std::string& prefix);

} // namespace cppl::clangbridge::detail
