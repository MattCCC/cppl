#include "access.hpp"
#include "aggregate_values.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "cppl/source/storage.hpp"
#include "effect_events.hpp"
#include "effect_walk.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "returning_calls.hpp"
#include "sequences.hpp"
#include "statements.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <vector>

namespace cppl::clangbridge::detail::effects {

// The lambda's body runs after its arguments are evaluated and is
// indeterminately sequenced with the rest of the full-expression (C++
// [expr.call], [intro.execution]), so what it names by reference is written
// where the call stands, sequenced after what its arguments read; a lambda
// called where it is written copies what it captures by copy as it is created.
void Walk::lambda_call(const ClosureCall& call, Evaluation evaluation, bool early, unsigned depth) {
    const bool evaluated = evaluation == Evaluation::Always;
    if (!evaluated) {
        refuse("a lambda called in an operand C++ evaluates only on some paths, the right operand of '&&' or '||' or "
               "an arm of '?:', or in one whose evaluation is not modeled, is not modeled; call it in a statement of "
               "its own (SPEC.md EXPR-015, CONSTRUCT-078)");
        return;
    }
    const std::expected<Captures, std::string> captures = captures_of(call.lambda);
    if (!captures) {
        refuse(captures.error());
        return;
    }
    const std::size_t id = effects_++;
    const std::size_t before = events.size();
    here_.effects.push_back(id);
    const bool written_here = clang_Cursor_isNull(call.closure) != 0;
    if (written_here) {
        // A capture initializer reads its operands when the closure is
        // formed. Include those reads in the full-expression's order check.
        for (const CXCursor variable : captures->initialized) {
            visit(clang_Cursor_getVarDeclInitializer(variable), Use::Value, Evaluation::Always, early, depth + 1);
        }
    }
    for (std::size_t index = 0; index < call.arguments.size(); ++index) {
        const CXTypeKind passing =
            clang_getCanonicalType(
                clang_getCursorType(clang_Cursor_getArgument(call.call_operator, static_cast<unsigned>(index))))
                .kind;
        const bool reference = passing == CXType_LValueReference || passing == CXType_RValueReference;
        // A parameter by value is made by a copy, which only reads its operand
        // where C++ defines it memberwise.
        visit(reference ? call.arguments[index] : aggregates::copied_value(call.arguments[index]),
              reference ? Use::Other : Use::Value, Evaluation::Always, early, depth + 1);
    }
    if (written_here && events.size() != before) {
        refuse("an argument of a lambda called where it is written has a side effect, which is not modeled; write "
               "it as a statement of its own (SPEC.md CONSTRUCT-078)");
        return;
    }
    const auto touch = [&](CXCursor variable, std::optional<std::size_t> write) {
        // An immediate reference capture has no local entry yet. Resolve
        // its initializer with the same target walk as a reference argument.
        const bool bound_here =
            written_here && std::ranges::any_of(captures->initialized, [&](CXCursor captured) {
                return clang_equalCursors(clang_getCanonicalCursor(captured), clang_getCanonicalCursor(variable)) != 0;
            });
        const std::optional<Target> storage =
            bound_here ? target_of(clang_Cursor_getVarDeclInitializer(variable), 0) : storage_of(variable);
        if (!storage || !storage->key) {
            unresolved_ = true;
            return;
        }
        touches_.push_back(Touch{*storage->key, here_, call.call, storage->declaration, write, false, early});
    };
    for (const CapturedCopy& captured : written_here ? captures->copied : std::vector<CapturedCopy>{}) {
        touch(captured.name, std::nullopt);
    }
    here_.effects.pop_back();
    // Two calls of the same stateful object must not silently acquire a
    // left-to-right order. Its identity is distinct from each source it copied.
    if (!written_here && captures->may_write_copies(call.call_operator)) {
        touch(call.closure, id);
    }
    const ClosureReach reach = closure_reach(call, *captures);
    for (const CXCursor variable : reach.named) {
        touch(variable, id);
    }
    // What a parameter binds by a reference the body may write through is
    // written where the body runs, as what it names is.
    bool unnamed = reach.unnamed;
    for (std::size_t index = 0; index < call.arguments.size(); ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(call.call_operator, static_cast<unsigned>(index));
        if (!source::may_write(passing_of(clang_getCursorType(parameter))) || binds_temporary(call.arguments[index])) {
            continue;
        }
        const Target bound = target_of(call.arguments[index], 0);
        if (bound.key) {
            touches_.push_back(Touch{*bound.key, here_, call.call, bound.declaration, id, false, early});
        } else if (bound.through_pointer) {
            unnamed = true;
        } else {
            unresolved_ = true;
        }
    }
    if (unnamed) {
        unbounded_.push_back(id);
    }
    events.push_back(EffectEvent{EffectEvent::Kind::Closure, call.call});
}

// A call's arguments are evaluated before it, and what it writes of what it
// is handed is written where it returns, after them: each such place is a
// write at the call, and what its arguments read stands inside it. A braced
// list an argument passes for a parameter it initializes is formed where the
// argument stands, after whatever its elements do.
void Walk::call(CXCursor cursor, const std::vector<CXCursor>& children, Evaluation evaluation, bool early,
                unsigned depth) {
    calls_ = true;
    const std::size_t site = call_sites_.size();
    call_sites_.push_back(CallSite{here_, 0});
    // The statement's own call writes after everything inside it is evaluated,
    // where the statement is lowered; and a call C++ may not evaluate on this
    // path is refused where it is lowered, since only a call standing as a
    // step of its own may write.
    const bool statement_call = clang_equalCursors(cursor, whole) != 0;
    const std::optional<CallWrites> writes =
        statement_call || evaluation != Evaluation::Always ? std::nullopt : writes_of(cursor, unsafe_);
    if (writes) {
        const std::size_t id = effects_++;
        call_sites_[site].effect = id;
        if (writes->opaque && !call_refusal_) {
            call_refusal_ = "a call inside this expression may write, through a pointer, a view or unsafe code, "
                            "storage no argument of it names, while the expression evaluates something else "
                            "unsequenced with that call; write the call as a statement of its own (SPEC.md "
                            "EXPR-002)";
        }
        std::vector<CXCursor> written = writes->arguments;
        if (writes->object) {
            written.push_back(*writes->object);
        }
        for (const CXCursor place : written) {
            const Target target = clang_Cursor_isNull(place) != 0 ? Target{} : target_of(place, 0);
            if (!target.key) {
                if (!call_refusal_) {
                    call_refusal_ = "the storage a call inside this expression writes, through a reference it is "
                                    "handed or as its object, could not be resolved; write the call as a statement "
                                    "of its own";
                }
                continue;
            }
            touches_.push_back(Touch{*target.key, here_, place, target.declaration, id, false, false, site});
        }
        here_.effects.push_back(id);
    }
    const std::vector<BracedArgument> lists =
        evaluation == Evaluation::Always ? braced_arguments(cursor) : std::vector<BracedArgument>{};
    here_.calls.push_back(site);
    for (const CXCursor child : children) {
        visit(evaluated_argument(cursor, child), Use::Other, evaluation, early, depth + 1);
        for (const auto& [argument, list, passed] : lists) {
            if (same_node(child, argument) && chosen_for(chosen_, list) == nullptr) {
                events.push_back(EffectEvent{EffectEvent::Kind::Braced, list, passed});
            }
        }
    }
    here_.calls.pop_back();
    if (writes) {
        here_.effects.pop_back();
    }
    // A constructor writes only the object it makes, which nothing else in the
    // expression names but through the value the step yields.
    if (evaluation == Evaluation::Always && makes_temporary(cursor)) {
        events.push_back(EffectEvent{EffectEvent::Kind::Constructed, cursor});
    }
}

bool Walk::makes_temporary(CXCursor cursor) const {
    return verified != nullptr && constructs_verified(cursor, *verified) &&
           std::ranges::none_of(declared,
                                [&](CXCursor construction) { return clang_equalCursors(construction, cursor) != 0; });
}

bool Walk::made_already(CXCursor element) const {
    const CXCursor value = unwrapped(aggregates::copied_value(element));
    const CXCursor made = provided_construction(value).value_or(value);
    return std::ranges::any_of(events, [&](const EffectEvent& event) {
        return makes_object(event) && clang_equalCursors(event.cursor, made) != 0;
    });
}

namespace {

// What a subscript selects from and at which index: an element of an array, of
// a modeled sequence, or of what a pointer designates, `*(p + i)` being `p[i]`.
struct Subscript {
    CXCursor base = clang_getNullCursor();
    CXCursor index = clang_getNullCursor();
    bool pointed = false;
};

std::optional<Subscript> subscript_of(CXCursor cursor, const std::vector<CXCursor>& children) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_ArraySubscriptExpr && children.size() == 2) {
        return Subscript{children[0], children[1], !is_array(clang_getCursorType(unwrapped(children[0])))};
    }
    if (kind == CXCursor_CallExpr) {
        const std::optional<SequenceCall> subscript = sequence_call(cursor);
        if (subscript && !subscript->constructor && subscript->name == "operator[]" &&
            subscript->arguments.size() == 1 && clang_Cursor_isNull(subscript->object) == 0) {
            return Subscript{subscript->object, subscript->arguments.front(), false};
        }
    }
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Deref &&
        children.size() == 1) {
        const CXCursor sum = unwrapped(children.front());
        const std::vector<CXCursor> operands = bridge::children_of(sum);
        if (clang_getCursorKind(sum) == CXCursor_BinaryOperator && operands.size() == 2 &&
            clang_getCursorBinaryOperatorKind(sum) == CXBinaryOperator_Add) {
            const std::size_t index = integral(clang_getCursorType(operands[0])) ? 0 : 1;
            return Subscript{operands[1 - index], operands[index], true};
        }
    }
    return std::nullopt;
}

} // namespace

// `a[i]` evaluates `a` before `i` (C++17 [expr.sub]), and an operator[]
// written as one its operands in that order ([over.match.oper]). A call
// computing the index that writes what it is handed is lowered as a step of
// its own, after the object, and the subscript reads the element at the value
// it returned. The object is formed where the statement is, after that step,
// so one that names storage the call writes is refused.
//
// An index whose computation may not return is such a step too, though it
// writes nothing: its bound is owed before the statement, and what else the
// expression evaluates may come first (operand_orders.hpp).
bool Walk::indexed(CXCursor cursor, const std::vector<CXCursor>& children, Evaluation evaluation, bool early,
                   unsigned depth) {
    const std::optional<Subscript> subscript =
        evaluation == Evaluation::Always ? subscript_of(cursor, children) : std::nullopt;
    if (!subscript) {
        return false;
    }
    const CXCursor computed = unwrapped(subscript->index);
    // A lambda's call, a write and a comma are steps of their own already.
    if (chosen_for(chosen_, computed) != nullptr || closure_call(computed).has_value() || yields_already(computed)) {
        return false;
    }
    const bool writes = clang_getCursorKind(computed) == CXCursor_CallExpr && writes_of(computed, unsafe_).has_value();
    if (writes ? !ordered_assignment_ || subscript->pointed
               : constant_index_of(subscript->index).has_value() || !may_not_return(computed)) {
        return false;
    }
    if (ordered_assignment_) {
        here_.commas.emplace_back(commas_++, 0);
    }
    const std::size_t first = touches_.size();
    visit(subscript->base, Use::Other, evaluation, early, depth + 1);
    const std::size_t based = touches_.size();
    if (ordered_assignment_) {
        here_.commas.back().second = 1;
    }
    visit(subscript->index, Use::Value, evaluation, early, depth + 1);
    if (ordered_assignment_) {
        here_.commas.pop_back();
    }
    for (std::size_t read = first; read < based; ++read) {
        for (std::size_t written = based; written < touches_.size(); ++written) {
            if (touches_[written].call.has_value() && touches_[written].key == touches_[read].key) {
                refuse("the object a subscript selects from names storage the call computing its index writes; C++ "
                       "evaluates the object first, and this implementation forms it after that call, so it is not "
                       "modeled; write the call as a statement of its own (C++ [expr.sub])");
                return true;
            }
        }
    }
    events.push_back(EffectEvent{EffectEvent::Kind::Index, computed, false, !writes});
    return true;
}

} // namespace cppl::clangbridge::detail::effects
