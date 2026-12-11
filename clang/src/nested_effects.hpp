#pragma once

#include "signature.hpp"
#include "unsafe.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <utility>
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
// list, or the `T{...}` holding it, the call reads as its value.
[[nodiscard]] std::vector<std::pair<CXCursor, CXCursor>> braced_arguments(CXCursor call);

} // namespace cppl::clangbridge::detail
