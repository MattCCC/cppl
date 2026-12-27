#include "aggregate_values.hpp"
#include "cppl/clang/ast.hpp"
#include "effect_events.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "operand_orders.hpp"
#include "places.hpp"
#include "receiver_steps.hpp"
#include "statements.hpp"
#include "sum_types.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// What a value C++ selects by a condition is lowered to where it stands as a
// whole statement's value (C++ [expr.cond], [expr.log.and], [expr.log.or]): a
// returned `?:`, `&&` or `||` is a return on each route its condition selects,
// and a declaration of one local or an assignment computing one whose arm
// reads through a subscript or a pointer is lowered once on each such route,
// that route's arm evaluated in place of the selection (statements.hpp). So is
// each of the three computing a value of a class (selected_objects.cpp).
namespace cppl::clangbridge::detail {

using bridge::same_modeled_value;
using bridge::strip_parens;
using bridge::take;

// A returned value. `c ? a : b`, `a && b` and `a || b` return what the arm
// their condition selects evaluates to (C++ [expr.cond], [expr.log.and],
// [expr.log.or]), so each arm is a return of its own on the routes that reach
// it, and what an arm reads through a subscript or a pointer is formed, and
// owes its bound or capability, only where it is evaluated.
std::optional<Expr> BodyLowering::lower_returned(CXCursor value, CXCursor statement, const Locals& locals,
                                                 unsigned depth) {
    value = given_object(value, chosen_arms);
    if (const auto chain = receiver_steps(value, *this, true))
        return chain->run(*this, locals,
                          [&](const Locals& after) { return chain->return_field(*this, after, value, statement); });
    if (const auto selected = signature.clause ? std::nullopt : selected_value(value)) {
        if (const ChosenArm* taken = chosen_for(chosen_arms, selected->selection); taken && taken->sequenced) {
            return taken->arm ? lower_returned(*taken->arm, statement, locals, depth + 1)
                              : give_back(taken->constant, locals, statement);
        }
        const auto arm = [&](std::optional<CXCursor> part) -> Branch {
            return [&, part](const Locals& state) -> std::optional<Expr> {
                return part ? lower_returned(*part, statement, state, depth + 1)
                            : give_back(selected->constant, state, statement);
            };
        };
        return lower_condition(selected->condition, arm(selected->when_true), arm(selected->when_false), locals,
                               depth + 1);
    }
    // `return {a, b};` and `return T{a, b};` initialize the returned object
    // from the list, through whatever copy or move C++ defines memberwise.
    if (const CXCursor list = aggregates::braced_list(aggregates::copied_value(value));
        clang_Cursor_isNull(list) == 0 && aggregates::structural(convert_type(clang_getCursorType(list)))) {
        if (!same_modeled_value(result_type, convert_type(clang_getCursorType(list)))) {
            return reject("returning a braced list of '" + take(clang_getTypeSpelling(clang_getCursorType(list))) +
                          "' from a function returning '" + result_type.spelling + "' is not modeled");
        }
        return forming(statement, [&]() -> std::optional<Expr> {
            return lower_braced(list, "return value", locals, statement,
                                [&](Expr whole, const Locals& state) -> std::optional<Expr> {
                                    return give_back(std::move(whole), state, statement);
                                });
        });
    }
    // `return T{a, b};` from a function returning `std::optional<T>` forms the
    // struct from its list as above, and returns the value holding it.
    if (const std::optional<SumCall> made = signature.clause ? std::nullopt : sum_call(strip_parens(value))) {
        if (const CXCursor list = braced_payload(*made); clang_Cursor_isNull(list) == 0) {
            return forming(statement, [&]() -> std::optional<Expr> {
                return lower_braced(list, "return value", locals, statement,
                                    [&](Expr whole, const Locals& state) -> std::optional<Expr> {
                                        Expr held = braced_construction(*made, list, std::move(whole), value);
                                        if (const auto* refused = std::get_if<Unsupported>(&held.node)) {
                                            return reject(refused->reason);
                                        }
                                        return give_back(std::move(held), state, statement);
                                    });
            });
        }
    }
    return forming(statement, [&]() -> std::optional<Expr> {
        Locals state = locals;
        std::vector<std::size_t> invalidated;
        auto returned = evaluate(value, state, invalidated);
        if (!returned)
            return std::nullopt;
        const auto* call = std::get_if<Call>(&returned->node);
        if (call == nullptr || call->effects.empty())
            return give_back(std::move(*returned), state, statement);
        const auto version = next_version++;
        Expr read;
        read.type = returned->type;
        read.location = returned->location;
        read.node = PlaceRef{version, anonymous_place("return value")};
        // A returned call that wrote an object made an update of it, owed of
        // what it left even though the object ends here.
        std::optional<Expr> body = owing_objects(state, statement, [&](const Locals& owed) -> std::optional<Expr> {
            return give_back(std::move(read), owed, statement);
        });
        if (!body)
            return std::nullopt;
        for (auto changed : invalidated)
            *body = unknown(state, changed, std::move(*body), statement);
        return bind(version, anonymous_place("return value"), std::move(*returned), std::move(*body), statement);
    });
}

// The selected value `statement` computes that it is lowered once per route
// for, unless this route already evaluates one of its arms in its place.
std::optional<SelectedValue> BodyLowering::selection_to_split(CXCursor statement) const {
    auto selected = signature.clause ? std::nullopt : selected_reading(statement, chosen_arms);
    if (!selected || chosen_for(chosen_arms, selected->selection) != nullptr) {
        return std::nullopt;
    }
    return selected;
}

// A runtime statement and a proof-only declaration both continue once
// per arm, each with its own bindings and definedness obligations. `within` is
// what holds the selection: C++ does not order a call it makes beside the
// selection against the condition, so where that call runs unsafe code the
// condition and what follows it are read as such an expression is
// (unsafe_calls.cpp), and what stands beside a selection that calls a function
// owes what it owes before the call too (operand_orders.cpp).
std::optional<Expr> BodyLowering::lower_selection(const SelectedValue& selected, CXCursor within, const Branch& replay,
                                                  const Locals& locals, unsigned depth) {
    Locals beside = locals;
    chosen_arms.push_back(ChosenArm{selected.selection, std::nullopt, {}, false, false, false});
    const bool begun = begin_unordered(within, evaluated_last(within, chosen_arms), beside, Parts::Steps);
    chosen_arms.pop_back();
    if (!begun) {
        return std::nullopt;
    }
    const auto route = [&](std::optional<CXCursor> arm) -> Branch {
        return [&, arm](const Locals& decided) -> std::optional<Expr> {
            Locals state = decided;
            if (beside.unordered.has_value()) {
                state.unordered = beside.unordered;
                if (!stay_unordered(state)) {
                    return std::nullopt;
                }
            }
            chosen_arms.push_back(
                ChosenArm{selected.selection, arm, selected.constant, false, false, selected.sequenced});
            std::optional<Expr> lowered = replay(state);
            chosen_arms.pop_back();
            return lowered;
        };
    };
    std::optional<Expr> routes =
        lower_condition(selected.condition, route(selected.when_true), route(selected.when_false), beside, depth + 1,
                        false, selected.sequenced);
    const SideEffects selecting{{EffectEvent{EffectEvent::Kind::Value, selected.selection}}, within};
    return beside_early(*this, early_operands(selecting, chosen_arms, signature.cxx17_or_later), 0, locals, depth,
                        std::move(routes));
}

} // namespace cppl::clangbridge::detail
