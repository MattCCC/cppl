#pragma once

#include <clang-c/Index.h>

namespace cppl::clangbridge::detail {

// Whether evaluating `expression` may end without going on to what follows it:
// it throws, or calls a function not shown to return whatever it is handed. Only
// then does what stands after it know more than what stands before it. A
// function is shown to return where its definition, in this unit, holds no loop,
// `throw` or jump and calls only such functions and members of the library that
// read their object and are declared not to throw. Every other one may not
// return, which is never the wrong answer.
[[nodiscard]] bool may_not_return(CXCursor expression);

} // namespace cppl::clangbridge::detail
