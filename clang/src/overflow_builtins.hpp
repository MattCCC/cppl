#pragma once

#include "cppl/clang/ast.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <string>

// The checked arithmetic builtins, `__builtin_add_overflow`,
// `__builtin_sub_overflow` and `__builtin_mul_overflow` (SPEC.md ARITH-015 to
// ARITH-017, overflow_builtins.cpp).
namespace cppl::clangbridge::detail {

struct OverflowBuiltin {
    std::string name;
    BinaryOp wrapping = BinaryOp::Unsupported;  // what it stores
    BinaryOp overflows = BinaryOp::Unsupported; // what it returns
    CXCursor left = clang_getNullCursor();
    CXCursor right = clang_getNullCursor();
    // The third argument as the call holds it, and the name of the object it
    // takes the address of, when it is `&x` for a name `x`; null otherwise.
    CXCursor address = clang_getNullCursor();
    CXCursor object = clang_getNullCursor();
};

// Nothing for a cursor that is not a call of one of the three builtins.
[[nodiscard]] std::optional<OverflowBuiltin> overflow_builtin(CXCursor cursor);

// Why a call of one is not modeled where it stands, or nothing where it is:
// its operands and the object it writes, by their types and the storage the
// object has, and whether C++ evaluates it wherever the expression is and reads
// its result as a value.
[[nodiscard]] std::optional<std::string> overflow_refusal(const OverflowBuiltin& builtin, bool always_evaluated,
                                                          bool read_as_value);

// The address-of a builtin's third argument is: it designates the object the
// builtin writes, and no pointer outlives the call (SPEC.md ARITH-016).
[[nodiscard]] bool is_overflow_destination(CXCursor address_of, CXCursor parent);

} // namespace cppl::clangbridge::detail
