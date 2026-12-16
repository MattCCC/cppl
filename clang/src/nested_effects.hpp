#pragma once

#include "signature.hpp"
#include "unsafe.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <vector>

// What the walk over a full-expression's side effects asks of one node
// (nested_effects.cpp, effect_calls.cpp, effect_steps.cpp).
namespace cppl::clangbridge::detail {

// The side effect an operator makes of its own: an assignment, a compound
// assignment or a prefix `++`/`--`, which yield the object they wrote, and a
// postfix one, which yields the value it held before (C++ [expr.ass],
// [expr.pre.incr], [expr.post.incr]).
enum class Effect : std::uint8_t { None, Assignment, Update, Postfix };

[[nodiscard]] Effect effect_of(CXCursor cursor);

// The shapes of nodes the walk reads (effect_nodes.cpp): a comma operator; an
// implicit node Clang adds around one operand without changing what is
// evaluated; one node reached by two routes; the value a braced list's element
// gives, `v` of a designated `.m = v`; and storage no view or container can
// share.
[[nodiscard]] bool is_comma(CXCursor cursor);
[[nodiscard]] bool is_wrapper(CXCursor cursor, const std::vector<CXCursor>& children);
[[nodiscard]] bool same_node(CXCursor first, CXCursor second);
[[nodiscard]] CXCursor element_value(CXCursor element);
[[nodiscard]] bool plain_storage(CXType type, unsigned depth = 0);

// A condition `&&` or `||` splits into the routes C++ evaluates its operands
// on, inside parentheses or a `!` (BodyLowering::lower_condition).
[[nodiscard]] bool splits_routes(CXCursor condition);

// What a call of a function of the program writes of the storage it is
// handed: the argument of each parameter that binds it by mutable reference,
// and its object when it is a member function that may write it. `opaque`
// when it may also write storage no argument names: through a pointer or a
// view, or through unsafe code (TRUST.md TCB-UNSAFE-004). A call of the
// standard library is none of these: its effects are its model's.
struct CallWrites {
    std::vector<CXCursor> arguments;
    std::optional<CXCursor> object;
    bool opaque = false;
};

// Nothing for a call that writes none of the storage it is handed.
[[nodiscard]] std::optional<CallWrites> writes_of(CXCursor call, UnsafeEffects* unsafe);

// The braced lists a call of a function of the program passes as arguments
// that copy-list-initialize a parameter of class type taken by value, or the
// temporary a `const` lvalue reference parameter binds (C++ [dcl.init.list],
// [expr.call], [dcl.init.ref]): each argument as the call holds it, with the
// list, or the `T{...}` holding it, the call reads as its value, and whether
// it initializes the parameter itself, which the callee destroys.
struct BracedArgument {
    CXCursor argument = clang_getNullCursor();
    CXCursor list = clang_getNullCursor();
    bool passed = false;
};
[[nodiscard]] std::vector<BracedArgument> braced_arguments(CXCursor call);

} // namespace cppl::clangbridge::detail
