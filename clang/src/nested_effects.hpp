#pragma once

#include "signature.hpp"
#include "statements.hpp"
#include "unsafe.hpp"

#include <clang-c/Index.h>
#include <cstddef>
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
// evaluated, and an operand without such nodes and its parentheses; an
// assignment, which sequences its right operand first; an operand an earlier
// step yields the value of; an integer, `bool` or enumeration type and an
// array type; one node reached by two routes; an operand of a call, an
// argument as the call's argument list gives it; the value a braced list's
// element gives, `v` of a designated `.m = v`; and storage no view or container
// can share.
[[nodiscard]] bool is_comma(CXCursor cursor);
[[nodiscard]] bool is_wrapper(CXCursor cursor, const std::vector<CXCursor>& children);
[[nodiscard]] CXCursor unwrapped(CXCursor cursor);
[[nodiscard]] bool assigns(CXCursor cursor);
[[nodiscard]] bool yields_already(CXCursor cursor);
[[nodiscard]] bool integral(CXType type);
[[nodiscard]] bool is_array(CXType type);
[[nodiscard]] bool same_node(CXCursor first, CXCursor second);
[[nodiscard]] CXCursor evaluated_argument(CXCursor call, CXCursor child);
[[nodiscard]] CXCursor element_value(CXCursor element);
[[nodiscard]] bool plain_storage(CXType type, unsigned depth = 0);

// Whether a node of this kind evaluates each of its operands wherever it is
// evaluated itself.
[[nodiscard]] bool evaluates_operands(CXCursorKind kind);

// A condition `&&` or `||` splits into the routes C++ evaluates its operands
// on, inside parentheses or a `!` (BodyLowering::lower_condition).
[[nodiscard]] bool splits_routes(CXCursor condition);

// The call or the construction `statement` evaluates after every other part of
// it, which its lowering gives a step of its own: the whole of a call statement,
// or of the value that initializes a local, is returned, thrown or assigned.
[[nodiscard]] CXCursor evaluated_last(CXCursor statement, const std::vector<ChosenArm>& chosen);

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

// Whether `call` calls a function of the program that returns an object this
// implementation follows member by member, by value.
[[nodiscard]] bool returns_object(CXCursor call);

// Whether `call` makes an object by a constructor of the program `verified`
// marks, of a class whose destruction runs no destructor of the program's.
[[nodiscard]] bool constructs_verified(CXCursor call, const std::vector<std::size_t>& verified);

} // namespace cppl::clangbridge::detail
