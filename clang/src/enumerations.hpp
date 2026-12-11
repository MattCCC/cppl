#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>

// The values of an enumeration and the conversions to and from one (C++
// [dcl.enum], [conv.prom], [expr.static.cast]; SPEC.md ARITH-008, 20.1),
// documented where they are defined.
namespace cppl::clangbridge::detail {

// Whether the underlying type of the enumeration `declaration` declares is
// fixed: always for a scoped one; for an unscoped one, where it is written.
// Empty where this cannot be read from how Clang prints the declaration.
[[nodiscard]] std::optional<bool> fixed_underlying_type(CXCursor declaration);

// The values of an unscoped enumeration without a fixed underlying type: those
// of the narrowest integer type, signed where an enumerator is negative, that
// holds every enumerator ([dcl.enum]/8). `only_zero` where every enumerator is
// 0, or there is none, whose values C++17 gives as 0 alone; the type is then
// the unsigned one of one bit, which holds them and one value more.
struct UnfixedValues {
    std::uint16_t width = 1;
    bool is_signed = false;
    bool only_zero = false;
};

[[nodiscard]] UnfixedValues unfixed_values(CXCursor definition, bool underlying_is_signed);

// An explicit cast to or from an enumeration: an enumeration's value converted
// to an integer type, or an integer converted to an enumeration. Empty where
// the cast is neither.
[[nodiscard]] std::optional<Expr> enumeration_cast(CXCursor cursor, CXCursor operand, const Type& source,
                                                   const Type& destination, const Signature& signature,
                                                   const Locals& locals, unsigned depth);

// The implicit conversion of an unscoped enumeration's value to an integer
// type or to `bool` (C++ [conv.prom], [conv.integral], [conv.bool]). Empty
// where `nested` is no unscoped enumeration.
[[nodiscard]] std::optional<Expr> enumeration_promotion(CXCursor cursor, CXCursor inner, CXType nested,
                                                        const Type& converted, const Signature& signature,
                                                        const Locals& locals, unsigned depth);

} // namespace cppl::clangbridge::detail
