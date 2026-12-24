#pragma once

#include "cppl/clang/ast.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>

// Conversions between modeled types (conversions.cpp, where each is
// documented).
namespace cppl::clangbridge::detail {

bool carries_refinement(const Type& type, unsigned depth = 0);

bool same_modeled_value(const Type& outer, const Type& inner);

bool same_read_type(CXType outer, CXType inner);

std::string implicit_conversion_refusal(CXType outer, CXType inner);

std::optional<std::string> volatile_read_refusal(CXCursor expression);

bool integral(const Type& type);

Expr integral_conversion(Expr operand, Type type, CXCursor at, bool written);

Expr boolean_conversion(Expr operand, Type type, CXCursor at);

bool boolean_pair(const Type& from, const Type& to);

// Whether a value of `type` is one scalar the core states: an integer, an
// enumeration, `bool`, or a `float` or `double` modeled on the target.
bool scalar_type(const Type& type);

// The constant of the scalar `type` that `value` carries: an integer's value, or
// the interchange encoding of a floating one. 0 is what an empty initializer
// gives any of them: zero, `false` and +0 (C++ [dcl.init.list], [dcl.init]).
Expr scalar_constant(const Type& type, std::int64_t value, CXCursor at);

// `value` converted to the scalar `type` as C++ converts the initializer of
// storage of that type, where Clang's tree shows the initializer as written and
// not the conversion: the integral, boolean or floating conversion between the
// two types, owing what each owes. Nothing where no such conversion is modeled.
std::optional<Expr> scalar_conversion(Expr value, const Type& type, CXCursor at);

bool promoted_before_arithmetic(CXType type);

// The type C++ promotes a value of `place`, declared `written`, to before
// arithmetic, where `int` is `int_width` bits wide; nothing where the promoted
// type is not established.
std::optional<Type> promoted_type(const Type& place, CXType written, std::uint16_t int_width);

} // namespace cppl::clangbridge::detail
