#include "aggregate_values.hpp"
#include "bit_fields.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "operand_orders.hpp"
#include "places.hpp"
#include "sequence_index.hpp"
#include "statements.hpp"
#include "unsafe.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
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
    const Decide decide = [&](const Branch& taken, const Branch& untaken,
                              const Locals& entered) -> std::optional<Expr> {
        const std::optional<SideEffects> effects = condition_effects(condition, entered);
        if (!effects) {
            return std::nullopt;
        }
        if (effects->events.empty()) {
            return lower_condition(condition, taken, untaken, entered, depth);
        }
        return lower_effects(*effects, entered, depth, [&](const Locals& state) {
            return lower_condition(condition, taken, untaken, state, depth + 1);
        });
    };
    return lower_deciding(condition, next, locals, depth, when_true, when_false, decide);
}

// The effects a full-expression holds, each lowered as its own step in the order
// listed, then `finish`, which reads what each yielded. A call of it that runs
// unsafe code and is no step itself may run between any two of them. An operand
// C++ may evaluate before a step's call owes what it owes there too.
std::optional<Expr> BodyLowering::lower_effects(const SideEffects& effects, const Locals& locals, unsigned depth,
                                                const Branch& finish) {
    return forming(effects.expression, [&]() -> std::optional<Expr> {
        Locals state = locals;
        if (!begin_unordered(effects.expression, effects.whole, state, Parts::Steps)) {
            return std::nullopt;
        }
        SideEffects steps = effects;
        steps.early = early_operands(effects, chosen_arms, signature.cxx17_or_later);
        return beside_early(*this, steps.early, 0, state, depth, lower_effects_from(steps, 0, state, depth, finish));
    });
}

// The steps of `effects` from `index` on.
std::optional<Expr> BodyLowering::lower_effects_from(const SideEffects& effects, std::size_t index,
                                                     const Locals& locals, unsigned depth, const Branch& finish) {
    const std::vector<EffectEvent>& events = effects.events;
    if (depth > kMaxExpressionDepth) {
        return reject("an expression with side effects inside it nests deeper than the bridge allows");
    }
    if (index == events.size()) {
        return finish(locals);
    }
    const EffectEvent& event = events[index];
    const auto next_steps = [&](const Locals& state) {
        return beside_early(*this, effects.early, index + 1, state, depth + 1,
                            lower_effects_from(effects, index + 1, state, depth + 1, finish));
    };
    // What follows the step, which left `left`. A write of an object, and the
    // body of a closure, are ordered as a whole against such calls, so a step
    // that ended the region goes on in it.
    const auto after_step = [&](const Locals& left, const Branch& rest) -> std::optional<Expr> {
        if (!locals.unordered.has_value()) {
            return rest(left);
        }
        Locals state = left;
        state.unordered = locals.unordered;
        return stay_unordered(state) ? rest(state) : std::nullopt;
    };
    const auto yield = [&](const Locals& state, Expr value) -> std::optional<Expr> {
        chosen_arms.push_back(ChosenArm{event.cursor, std::nullopt, std::move(value), true, false});
        std::optional<Expr> rest = next_steps(state);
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
    // Unsafe code of a call that makes an object here may keep its address, and
    // another such call write it before the expression reads it.
    const bool held = locals.unordered.has_value() && locals.unordered->several &&
                      (event.kind == EffectEvent::Kind::Member || event.kind == EffectEvent::Kind::Braced) &&
                      unsafe_effects->holds_made(event.cursor);
    const auto yielding = [&](const Locals& left, Expr value) -> std::optional<Expr> {
        return after_step(left, [&](const Locals& state) -> std::optional<Expr> {
            if (!held) {
                return yield(state, std::move(value));
            }
            Type type = value.type;
            type.refinements.clear();
            const std::string made = "the object a call that runs unsafe code makes in this expression";
            return with_unknown(
                type, made, made, event.cursor, [&](Expr unknown) { return yield(state, std::move(unknown)); },
                change_by(locals.unordered->run, made));
        });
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
    // places staying its own (constructed_objects.cpp). What unsafe code that
    // may run after the construction leaves in them is read there already.
    if (event.kind == EffectEvent::Kind::Constructed) {
        return forming(event.cursor, [&] { return lower_temporary(event.cursor, locals, depth, yield); });
    }
    return forming(event.cursor, [&]() -> std::optional<Expr> {
        // The comma's right operand runs only after the left's effects.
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
        if (event.kind == EffectEvent::Kind::Discard) {
            return sequence_evaluated(event.cursor, std::move(*value),
                                      anonymous_place("the discarded operand of a comma"), state, invalidated,
                                      [&](const Locals& owed, const Expr&) { return after_step(owed, next_steps); });
        }
        // A call computing an index or a braced member is always a step.
        // Other operands that only read storage can yield the read directly.
        const bool index_call = event.kind == EffectEvent::Kind::Index;
        const bool member_call = event.kind == EffectEvent::Kind::Member;
        const auto* call = std::get_if<Call>(&value->node);
        if (index_call && invalidated.empty() && indexed_length(*value))
            return yielding(state, std::move(*value));
        if (!index_call && !member_call && invalidated.empty() && (!call || call->effects.empty())) {
            return yielding(state, std::move(*value));
        }
        Place place = anonymous_place(index_call    ? "the index a call computes"
                                      : member_call ? "the object a call returns"
                                                    : "the value a call returns");
        return sequence_evaluated(event.cursor, std::move(*value), std::move(place), state, invalidated, yielding);
    });
}

// SPEC: VERIFIED-032, VERIFIED-040, REFINE-010, EXPR-020. Bind a
// sequenced operand exactly once. Its effect versions belong to the call
// itself. Every other possibly affected place gets its own fresh binding
// before checking whole-object refinements and continuing the expression.
std::optional<Expr> BodyLowering::sequence_evaluated(CXCursor at, Expr value, Place place, const Locals& state,
                                                     const std::vector<std::size_t>& invalidated,
                                                     const Resume& resume) {
    const std::uint32_t version = next_version++;
    Expr read;
    read.type = value.type;
    read.location = value.location;
    read.node = PlaceRef{version, place};
    // A subscript formed by the continuation can use a version introduced
    // by this call. Its bounds must be bound inside that version's scope.
    auto rest = owing_objects(
        state, at, [&](const Locals& owed) { return forming(at, [&] { return resume(owed, std::move(read)); }); });
    if (!rest) {
        return std::nullopt;
    }
    for (const std::size_t changed : invalidated) {
        *rest = unknown(state, changed, std::move(*rest), at);
    }
    return bind(version, std::move(place), std::move(value), std::move(*rest), at);
}

} // namespace cppl::clangbridge::detail
