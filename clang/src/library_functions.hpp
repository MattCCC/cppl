#pragma once

#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <array>
#include <clang-c/Index.h>
#include <optional>

// The functions of the standard library a verified body calls through a
// trusted summary of the value they return (SPEC.md STDOBL-043).
namespace cppl::clangbridge::detail {

// `std::clamp(v, lo, hi)` over one integer type `T`, without a comparison:
// the function Clang resolved, recognized by declaration identity in the
// translation unit's namespace `std`, never by a spelling (SPEC.md
// STDMODEL-010).
struct ClampCall {
    std::array<CXCursor, 3> arguments{clang_getNullCursor(), clang_getNullCursor(), clang_getNullCursor()};
    CXType type{CXType_Invalid, {nullptr, nullptr}};
};

std::optional<ClampCall> clamp_call(CXCursor cursor);

// The value of a clamp: a library call whose summary states it, owing
// `!(hi < lo)` where it is evaluated (TRUST.md TCB-LIB-015).
Expr clamp_expression(const ClampCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                      unsigned depth);

} // namespace cppl::clangbridge::detail
