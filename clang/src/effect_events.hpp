#pragma once

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace cppl::clangbridge::detail {

// Side effects inside a full-expression, performed in an order C++ allows before
// the statement that holds them (nested_effects.cpp): a write, a comma's
// operands, an element or an assigned value read before a later effect, a
// braced list a call is passed, a temporary a verified constructor makes, a
// call giving a braced list's member its object, a subscript's index a call
// computes that writes or may not return, and a lambda's call.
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
    // An index no call writes anything to compute. It is a step since its bound
    // is owed before the statement, where what the call establishes would hold
    // for operands C++ may evaluate first.
    bool reads = false;
};

// Whether `event` makes an object nothing else in the expression names, and
// whether it changes nothing else in the expression can read.
[[nodiscard]] bool makes_object(const EffectEvent& event);
[[nodiscard]] bool changes_nothing(const EffectEvent& event);

// An operand C++ may evaluate before a call a step beside it makes, and the
// step it is due before (operand_orders.hpp).
struct EarlyOperand {
    std::size_t step = 0;
    CXCursor operand = clang_getNullCursor();
};

// The side effects inside the full-expression `expression`, in that order, and
// the call or the construction evaluated after all of them, `whole`, where the
// statement that holds it lowers it as a step of its own. `early` is filled in
// where they are lowered.
struct SideEffects {
    std::vector<EffectEvent> events = {};
    CXCursor expression = clang_getNullCursor();
    CXCursor whole = clang_getNullCursor();
    std::vector<EarlyOperand> early = {};
};

} // namespace cppl::clangbridge::detail
