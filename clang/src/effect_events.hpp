#pragma once

#include <clang-c/Index.h>
#include <cstdint>

namespace cppl::clangbridge::detail {

// Side effects inside a full-expression, performed in an order C++ allows before
// the statement that holds them (nested_effects.cpp): a write, a comma's
// operands, an element or an assigned value read before a later effect, a
// braced list a call is passed, a temporary a verified constructor makes, a
// call giving a braced list's member its object, a call computing a subscript's
// index, and a lambda's call.
struct EffectEvent {
    enum class Kind : std::uint8_t {
        Write,
        Discard,
        Value,
        Element,
        Assigned,
        Braced,
        Constructed,
        Member,
        Index,
        Closure,
        Overflow
    };
    Kind kind = Kind::Write;
    CXCursor cursor = clang_getNullCursor();
    // A braced list initializing a parameter taken by value, which the
    // callee destroys (passed_objects.cpp).
    bool passed = false;
};

// Whether `event` makes an object nothing else in the expression names.
[[nodiscard]] bool makes_object(const EffectEvent& event);

} // namespace cppl::clangbridge::detail
