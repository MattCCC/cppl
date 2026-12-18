#include "aggregate_values.hpp"
#include "bit_fields.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "statements.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

// The side effects a full-expression holds, each lowered as a step of its own
// in the order the walk over the expression found C++ evaluates them
// (nested_effects.cpp), before what reads the value each yields.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;

std::optional<Expr> BodyLowering::lower_loop_condition(CXCursor condition, const Continuation& next,
                                                       const Branch& when_true, const Branch& when_false,
                                                       const Locals& locals, unsigned depth) {
    const Decide decide = [&](const Branch& taken, const Branch& untaken) -> std::optional<Expr> {
        const std::optional<std::vector<EffectEvent>> events = condition_effects(condition, locals);
        if (!events) {
            return std::nullopt;
        }
        if (events->empty()) {
            return lower_condition(condition, taken, untaken, locals, depth);
        }
        return lower_effects(*events, 0, locals, depth, [&](const Locals& state) {
            return lower_condition(condition, taken, untaken, state, depth + 1);
        });
    };
    return lower_deciding(condition, next, locals, depth, when_true, when_false, decide);
}

// The effects `events` lists from `index` on, each lowered as its own step in
// the order listed, then `finish`, which reads what each yielded.
std::optional<Expr> BodyLowering::lower_effects(const std::vector<EffectEvent>& events, std::size_t index,
                                                const Locals& locals, unsigned depth, const Branch& finish) {
    if (depth > kMaxExpressionDepth) {
        return reject("an expression with side effects inside it nests deeper than the bridge allows");
    }
    if (index == events.size()) {
        return finish(locals);
    }
    const EffectEvent& event = events[index];
    const auto yielding = [&](const Locals& state, Expr value) -> std::optional<Expr> {
        chosen_arms.push_back(ChosenArm{event.cursor, std::nullopt, std::move(value), true, false});
        std::optional<Expr> rest = lower_effects(events, index + 1, state, depth + 1, finish);
        const bool read = chosen_arms.back().read;
        chosen_arms.pop_back();
        // An element read before a later element's effect must be what the
        // list is built from: rebuilt where the list stands, it would read
        // what that effect wrote.
        if (rest && event.kind == EffectEvent::Kind::Element && !read) {
            return reject("an element of a braced list read before a later element's side effect is not read where "
                          "the list is built, which is not modeled; write the effect as a statement of its own");
        }
        // The value a step yields stands for the node it computed, which the
        // statement must read where that node stands; one it never reads
        // would be computed again where it stands, or not at all.
        if (rest && event.kind == EffectEvent::Kind::Braced && !read) {
            return reject("a braced list passed to a call is not read where the call reads its arguments, which is "
                          "not modeled");
        }
        if (rest && event.kind == EffectEvent::Kind::Index && !read) {
            return reject("the value a call computing a subscript's index returns is not read where the subscript "
                          "selects its element, which is not modeled; write the call as a statement of its own");
        }
        if (rest && event.kind == EffectEvent::Kind::Member && !read) {
            return reject("the object a call returns for a member of a braced list is not read where the list is "
                          "built, which is not modeled; declare it as a local of its own");
        }
        if (rest && event.kind == EffectEvent::Kind::Overflow && !read) {
            return reject("the value a checked arithmetic builtin returns is not read where the builtin stands, which "
                          "is not modeled");
        }
        if (rest && event.kind == EffectEvent::Kind::Assigned && !read) {
            return reject("the value assigned, read before a side effect in the object it is assigned to, is not read "
                          "where the assignment is made, which is not modeled; write the effect as a statement of its "
                          "own");
        }
        return rest;
    };
    // A checked arithmetic builtin writes the object it is handed the address
    // of and yields whether its result overflowed (overflow_builtins.cpp).
    if (event.kind == EffectEvent::Kind::Overflow) {
        return forming(event.cursor, [&] {
            return overflow_then(event.cursor, locals, [&](const Locals& after, Expr overflowed) {
                return yielding(after, std::move(overflowed));
            });
        });
    }
    // A lambda's call yields what its body returns (closure_lowering.cpp).
    if (event.kind == EffectEvent::Kind::Closure) {
        const Resume resume = [&](const Locals& after, Expr value) {
            return yielding(after, std::move(value));
        };
        return forming(event.cursor, [&] { return lower_closure_call(event.cursor, locals, depth, resume); });
    }
    if (event.kind == EffectEvent::Kind::Write) {
        // An assignment, a compound assignment and `++x` yield the object they
        // wrote, read here as the value it now holds; `x++` yields the value
        // the object held before.
        const AfterWrite then = [&](const Locals& after, const Expr& yielded) -> std::optional<Expr> {
            // A bit-field holds it at its width and yields it at its declared type.
            const CXCursor target = strip_parens(children_of(event.cursor).front());
            return yielding(after, widened_bit_field(yielded, target, signature.refinements));
        };
        return forming(event.cursor, [&] {
            return effect_of(event.cursor) == Effect::Assignment ? assign_then(event.cursor, locals, then)
                                                                 : update_then(event.cursor, locals, then);
        });
    }
    // A braced list passed for a parameter it initializes forms the value a
    // local's initializer would, each member bound at its declared type and
    // owing its refinement there (braced_values.cpp, SPEC.md REFINEOBL-002).
    if (event.kind == EffectEvent::Kind::Braced) {
        return forming(event.cursor, [&]() -> std::optional<Expr> {
            return lower_braced(
                aggregates::braced_list(event.cursor), "argument", locals, event.cursor,
                [&](Expr whole, const Locals& state) { return yielding(state, std::move(whole)); },
                event.passed ? DestructorModel::Scoped : DestructorModel::Refused);
        });
    }
    // A temporary a verified constructor makes yields the object's value, its
    // places staying its own (constructed_objects.cpp).
    if (event.kind == EffectEvent::Kind::Constructed) {
        return forming(event.cursor, [&] {
            return lower_temporary(event.cursor, locals, depth,
                                   [&](const Locals& made, Expr value) { return yielding(made, std::move(value)); });
        });
    }
    // A call computing a subscript's index is a step of its own: bound, with
    // the versions it leaves what it wrote, before the subscript reads the
    // element at the value it returned (C++17 [expr.sub]). What it wrote of
    // an object owes the object's refinement before anything reads it. So is a
    // call returning the object a member of a braced list is, which each place
    // inside the member reads (C++ [dcl.init.aggr]).
    if (event.kind == EffectEvent::Kind::Index || event.kind == EffectEvent::Kind::Member) {
        return forming(event.cursor, [&]() -> std::optional<Expr> {
            Locals state = locals;
            std::vector<std::size_t> invalidated;
            std::optional<Expr> value = evaluate(event.cursor, state, invalidated);
            if (!value) {
                return std::nullopt;
            }
            const std::uint32_t version = next_version++;
            const Place place = anonymous_place(event.kind == EffectEvent::Kind::Index ? "the index a call computes"
                                                                                       : "the object a call returns");
            Expr read;
            read.type = value->type;
            read.location = value->location;
            read.node = PlaceRef{version, place};
            std::optional<Expr> rest = owing_objects(
                state, event.cursor, [&](const Locals& owed) -> std::optional<Expr> { return yielding(owed, read); });
            if (!rest) {
                return std::nullopt;
            }
            for (const std::size_t changed : invalidated) {
                *rest = unknown(state, changed, std::move(*rest), event.cursor);
            }
            return bind(version, place, std::move(*value), std::move(*rest), event.cursor);
        });
    }
    return forming(event.cursor, [&]() -> std::optional<Expr> {
        // A comma's left operand is evaluated for its effects and its value
        // discarded; the comma yields its right operand's value, evaluated
        // after the left's effects (C++ [expr.comma]).
        CXCursor evaluated = event.cursor;
        if (event.kind == EffectEvent::Kind::Value) {
            const std::vector<CXCursor> operands = children_of(event.cursor);
            if (operands.size() != 2) {
                return reject("the operands of this comma operator could not be resolved");
            }
            evaluated = operands[1];
        }
        Locals state = locals;
        std::vector<std::size_t> invalidated;
        std::optional<Expr> value = evaluate(evaluated, state, invalidated);
        if (!value) {
            return std::nullopt;
        }
        if (!invalidated.empty()) {
            return reject(event.kind == EffectEvent::Kind::Element
                              ? "an element of this braced list calls a function that writes storage, which is not "
                                "modeled inside an expression; write the call as a statement of its own"
                          : event.kind == EffectEvent::Kind::Assigned
                              ? "the value assigned here calls a function that writes storage, which is not modeled "
                                "inside an expression; write the call as a statement of its own"
                              : "an operand of this comma operator calls a function that writes storage, which is not "
                                "modeled inside an expression; write the call as a statement of its own");
        }
        if (event.kind != EffectEvent::Kind::Discard) {
            return yielding(state, std::move(*value));
        }
        // A call discarded here that wrote an object made an update, owed of
        // what it left before the next operand runs.
        std::optional<Expr> rest = owing_objects(state, event.cursor, [&](const Locals& owed) {
            return lower_effects(events, index + 1, owed, depth + 1, finish);
        });
        if (!rest) {
            return std::nullopt;
        }
        const std::uint32_t version = next_version++;
        return bind(version, anonymous_place("the discarded operand of a comma"), std::move(*value), std::move(*rest),
                    event.cursor);
    });
}

} // namespace cppl::clangbridge::detail
