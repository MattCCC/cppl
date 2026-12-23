#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>

// `float` and `double` as the bridge reads them (SPEC.md 30), documented in
// floating.cpp.
namespace cppl::clangbridge::detail {

// The expression a floating literal, a floating constant, a floating operation,
// a braced floating value, or a conversion into or out of a floating type
// denotes, or nothing when the cursor is none of them.
std::optional<Expr> floating_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                        unsigned depth);

// Whether `type` is a floating type of any kind, modeled or not.
bool floating_type(CXType type);

// Whether exactly a conversion between `from` and `to` is one this reads: at
// least one of them a modeled floating type, and the other that, a built-in
// integer type or `bool`.
bool floating_pair(const Type& from, const Type& to);

// The conversion of the value `operand` to `to`, one of the two floating, as
// C++ defines it; what it leaves undefined is owed where it is evaluated
// (SPEC.md FLOAT-003).
Expr floating_conversion(Expr operand, const Type& to, CXCursor at);

// The encoding at the modeled floating `type` of the value Clang computes for
// the constant `expression`, a NaN being the canonical one, or why it has none.
// An expression writing a literal its own type does not hold is ill-formed
// ([lex.fcon]), though Clang reads it as an infinity, and has none.
std::expected<std::uint64_t, std::string> floating_constant(CXCursor expression, const Type& type);

// The encoding at `type` of the value Clang evaluates `cursor` to in its type,
// an infinity and a NaN included, or why it has none.
std::expected<std::uint64_t, std::string> evaluated_encoding(CXCursor cursor, const Type& type);

// Whether `expression` is a value nothing of which could be undefined: a
// literal or a constant C++ checks, beneath a written sign, braces, parentheses
// and the conversions Clang put around it. Clang folds arithmetic it can, a
// product that overflows included, so any other is not one this takes the value
// of without the operations it performs being owed.
bool literal_floating_value(CXCursor expression);

} // namespace cppl::clangbridge::detail
