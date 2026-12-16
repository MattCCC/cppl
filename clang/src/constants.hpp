#pragma once

#include "cppl/clang/ast.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>

// The constants of static storage a body or a clause reads whose initializer
// computes (constants.cpp).
namespace cppl::clangbridge::detail {

// The value `read` names of `variable`, a `const` variable of static storage
// whose initializer C++ does not check to be a constant expression
// (`initializer_is_checked`), at the type `type` the read has: the expression
// that initializes it, owing at the read what its operations owe, or the reason
// it is not one a read states.
Expr computed_constant(CXCursor read, CXCursor variable, const Type& type, const Signature& signature, unsigned depth);

} // namespace cppl::clangbridge::detail
