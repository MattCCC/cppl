#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "places.hpp"
#include "signature.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <set>
#include <string>
#include <vector>

// A call of `std::optional`, `std::variant` or `std::expected` in a verified
// body: an observation of the state, a payload owing its state, and a
// construction or write establishing a state (SPEC.md Annex J.3-J.5).
namespace cppl::clangbridge::detail {

// A member function, a constructor, `std::get` or `std::holds_alternative`
// applied to a case-analysis value, decoded from the call Clang resolved.
// Which model it is comes from the canonical type of the value operated on or
// constructed, recognized by declaration identity, never from a spelling.
struct SumCall {
    CXCursor callee = clang_getNullCursor();
    CXCursor object = clang_getNullCursor();            // the value operated on; null for a constructor
    std::vector<CXCursor> arguments;                    // the other arguments, in order
    CXType written{CXType_Invalid, {nullptr, nullptr}}; // the canonical case-analysis type
    Type type;
    std::string name;
    bool constructor = false;
};

std::optional<SumCall> sum_call(CXCursor cursor);

// Whether the call establishes a new state of its object: an assignment,
// `emplace` or `reset`. It is modeled only as a statement of its own.
bool is_sum_write(const SumCall& call);

// A read: the state observed, or a payload, which owes its state.
Expr sum_expression(const SumCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                    unsigned depth);

// The value a construction or a write gives the object: a library call whose
// trusted summary states its state and payload, or the value copied.
Expr sum_value(const SumCall& call, CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth);

// The braced list a construction of a case-analysis value is given for its
// payload, as `T{a, b}` for a `std::optional<T>` of the struct `T`: the list,
// or a null cursor. The list forms its struct where it stands, each member
// bound and owing its refinement as a local's initializer's does
// (`lower_braced`); the construction then holds that struct.
CXCursor braced_payload(const SumCall& call);

// The value the construction `call` makes from `value`, the struct its braced
// payload list `list` formed: the summary establishing that payload.
Expr braced_construction(const SumCall& call, CXCursor list, Expr value, CXCursor cursor);

// Adds to `models` the model of every case-analysis summary, and of every
// `std::clamp` summary, `expr` calls, which a claim resting on the lowered body
// rests on (TRUST.md TCB-LIB-010, TCB-LIB-015).
void note_sum_models(const Expr& expr, std::set<source::RepresentationKind>& models);

} // namespace cppl::clangbridge::detail
