#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>

// The function-try-block of a constructor or a destructor (function_try.cpp,
// where its meaning is documented).
namespace cppl::clangbridge::detail {

// The `try` statement that is the whole body of `definition`, a constructor or
// a destructor ([dcl.fct.def.general]). Nothing for any other function: the
// analysis text writes its function-try-block as a body holding that one
// statement, which is what it means there.
std::optional<CXCursor> function_try_block(CXCursor definition);

// Whether `statement` is the function-try-block of `function` and an exception
// one of its handlers catches may still leave the function where that handler
// ends: any of a constructor's, and one of a destructor's that does not end
// with a `return` ([except.handle]).
bool throws_again(CXCursor function, CXCursor statement);

// Why the handlers of `statement`, the function-try-block of a constructor or a
// destructor, are refused: one names a base or a member of the object, which
// was destroyed before it runs. Nothing where none does.
std::optional<std::string> names_destroyed_object(CXCursor statement);

} // namespace cppl::clangbridge::detail
