#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <string>

// The lowering of an expression of a verified body or a clause into a term
// (SPEC.md 12.8), documented where it is defined.
namespace cppl::clangbridge::detail {

struct CallObject;

Expr build_expression(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth,
                      bool sequenced_call = false, const CallObject* retained = nullptr);

// An integer literal's value, that of a construct libclang exposes no kind of,
// and the reason an expression of no modeled form is refused with, in the words
// of what the author wrote (literals.cpp).
Expr build_integer_literal(CXCursor cursor);
Expr unexposed_value(CXCursor cursor);
std::string unmodeled_expression(CXCursor cursor, CXCursorKind kind);

} // namespace cppl::clangbridge::detail
