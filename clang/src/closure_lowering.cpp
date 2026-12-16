#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "default_arguments.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Lambdas in a verified body (SPEC.md EXPR-029, F.13, CONSTRUCT-078). A call of
// a lambda is an ordinary member call whose callee is the lambda's body, which
// carries no contract of its own: so the body is lowered where the call
// stands, as Clang resolved it for that call -- for a generic lambda, the
// specialization the call runs. Each operation it performs owes there what it
// owes anywhere. What the lambda captured by reference is the caller's own
// storage, named by the body as the caller names it, so its writes and the
// aliasing they reach are the caller's. What it captured by copy is a member of
// the closure, holding the value the variable had where the closure was made:
// a place of its own that no write reaches, which the body's names find while
// it runs. `this`, captured, is the caller's implicit object.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

// Lambdas called inside lambdas' bodies nest; a lambda cannot call itself, so
// the nesting is finite, and this bounds it.
constexpr std::size_t kMaxInlinedLambdas = 16;

// A clause and a `pure` function's definition are read as specifications,
// which use a construct only where its formal reading has no effect (SPEC.md
// N.71 COVERAGE-071); a lambda is followed only in a verified body.
constexpr const char* kSpecificationLambda =
    "a lambda's call operator is not modeled in a contract clause or in the definition of a 'pure' function: a "
    "lambda is followed only in a verified body's statements (SPEC.md CONSTRUCT-078)";

bool scalar(const Type& type) {
    return scalar_type(type) && (type.representation.kind == source::RepresentationKind::None ||
                                 type.representation.kind == source::RepresentationKind::ScopedEnum);
}

std::string lambda_at(CXCursor cursor) {
    return "the lambda at line " + std::to_string(presumed_location(clang_getCursorLocation(cursor)).line);
}

std::string unmodeled_copy_message(const std::string& lambda, const std::string& name, const std::string& type) {
    return lambda + " captures '" + name + "' by copy, of type '" + type +
           "'; a copy is modeled for an integer, a floating value, 'bool' or an enumeration only (SPEC.md "
           "CONSTRUCT-078)";
}

std::string unmodeled_parameter_message(const std::string& lambda, const std::string& name, const std::string& type) {
    return lambda + " has parameter '" + name + "' of type '" + type +
           "'; a lambda's parameter is modeled for an integer, a floating value, 'bool' or an enumeration, or a "
           "reference to one, only "
           "(SPEC.md CONSTRUCT-078)";
}

std::string untracked_binding_message(const std::string& lambda, const std::string& name) {
    return lambda + " has reference parameter '" + name +
           "', which must bind a tracked local object; this binding is not modeled";
}

std::string conversion_message(const std::string& from, const std::string& name, const std::string& lambda) {
    return "passing '" + from + "' to parameter '" + name + "' of " + lambda + " is a conversion that is not modeled";
}

// The latest copy the closure `closure` made of `variable` on this path.
std::optional<std::size_t> copy_of(const Locals& locals, CXCursor closure, CXCursor variable) {
    for (std::size_t index = locals.size(); index > 0; --index) {
        const std::optional<Local::Capture>& capture = locals[index - 1].capture;
        if (capture.has_value() && clang_equalCursors(capture->closure, closure) != 0 &&
            clang_equalCursors(capture->name, variable) != 0) {
            return index - 1;
        }
    }
    return std::nullopt;
}

// The local a lambda's body declares whose destructor would run where the body
// ends, if there is one; a lambda written inside the body is its own.
std::optional<CXCursor> destroyed_local(CXCursor cursor, const BodyLowering& lowering, unsigned depth) {
    if (depth > kMaxExpressionDepth || clang_getCursorKind(cursor) == CXCursor_LambdaExpr) {
        return std::nullopt;
    }
    if (clang_getCursorKind(cursor) == CXCursor_VarDecl &&
        lowering.needs_destruction_plan(clang_getCursorType(cursor))) {
        return cursor;
    }
    for (const CXCursor child : children_of(cursor)) {
        if (std::optional<CXCursor> found = destroyed_local(child, lowering, depth + 1)) {
            return found;
        }
    }
    return std::nullopt;
}

} // namespace

CXCursor BodyLowering::returning_from() const {
    return inlines.empty() ? function : inlines.back()->call_operator;
}

const Type& BodyLowering::outcome_type() const {
    return inlines.empty() ? result_type : inlines.front()->caller_type;
}

// The objects a lambda's body declares, its parameters among them, end with the
// call. Each call of the lambda declares objects of its own by the same
// declarations, so an entry of one that ended is storage no name finds: an
// element a later call forms is its own object's, never this one's.
void BodyLowering::end_body_of(const InlineFrame& frame, Locals& after) const {
    for (std::size_t index = frame.locals_outside; index < after.size(); ++index) {
        if (written_inside(after[index].declaration, frame.lambda)) {
            after[index].declaration = clang_getNullCursor();
        }
    }
}

// A return: from the lambda whose body is being lowered where it was called,
// or from the function.
std::optional<Expr> BodyLowering::give_back(Expr value, const Locals& locals, CXCursor at) {
    if (inlines.empty()) {
        return returning(std::move(value), locals, at);
    }
    return leave_closure(std::move(value), locals, at);
}

// A closure local, `auto f = [x, &y](int v) { ... };` (C++
// [expr.prim.lambda]). Creating it copies what it captures by copy, here,
// and evaluates each init-capture's initializer, here; what it captures by
// reference it only names. Every use of it must be a call of it, and no
// unsafe block may name it.
std::optional<Expr> BodyLowering::lower_closure(const std::vector<CXCursor>& declared, std::size_t index,
                                                const Continuation& next, const Locals& locals, unsigned depth) {
    const CXCursor declaration = declared[index];
    const std::optional<CXCursor> lambda = closure_lambda(declaration);
    if (!lambda) {
        return reject("the lambda local '" + take(clang_getCursorSpelling(declaration)) +
                      "' is created from could not be read");
    }
    const CXCursor scope = inlines.empty() ? body_of(function) : body_of(inlines.back()->call_operator);
    if (std::optional<std::string> escape = closure_escape(scope, declaration)) {
        return reject(std::move(*escape));
    }
    for (const CXCursor block : unsafe_blocks_in(scope, invariant_prefix)) {
        if (named_declarations(block).contains(clang_hashCursor(declaration))) {
            return reject("closure '" + take(clang_getCursorSpelling(declaration)) +
                          "' is named inside the unsafe "
                          "block at line " +
                          std::to_string(presumed_location(clang_getCursorLocation(block)).line) +
                          ", which may change what it holds; a closure is followed only where every use of it is a "
                          "call (SPEC.md CONSTRUCT-078, UNSAFE-003)");
        }
    }
    const std::expected<Captures, std::string> captures = captures_of(*lambda);
    if (!captures) {
        return reject(captures.error());
    }
    Locals declaring = locals;
    for (const CXCursor variable : captures->copied) {
        const std::string spelled = take(clang_getCursorSpelling(variable));
        const std::optional<std::size_t> entry = find_local(declaring, variable);
        // A parameter this body never writes holds what it was passed
        // throughout, so the copy holds that, and the body reads it as the
        // parameter it is. One of class type the body writes is tracked member
        // by member, and its members here are not the copy's.
        if (!entry.has_value() && clang_getCursorKind(variable) == CXCursor_ParmDecl &&
            signature.position_of(variable).has_value() && !aggregates::tracked_inside(declaring, variable, {})) {
            continue;
        }
        const auto unmodeled_copy = [&](const std::string& type) {
            return reject(unmodeled_copy_message(lambda_at(*lambda), spelled, type));
        };
        if (!entry.has_value()) {
            const Type type = convert_type(clang_getCursorType(variable), 0, ReferenceModel::Opaque, refinements);
            if (!scalar(type)) {
                return unmodeled_copy(take(clang_getTypeSpelling(clang_getCursorType(variable))));
            }
            return reject(lambda_at(*lambda) + " captures '" + spelled +
                          "' by copy, which this body does not track (SPEC.md CONSTRUCT-078)");
        }
        const Local& stored = declaring[*entry];
        if (!scalar(stored.type) || !stored.path.empty() || stored.is_deref() || stored.sequence.has_value() ||
            stored.binder.has_value()) {
            return unmodeled_copy(stored.type.spelling);
        }
        if (!stored.assigned) {
            return reject(lambda_at(*lambda) + " captures '" + spelled +
                          "' by copy where it may not hold a value yet, which is not modeled (SPEC.md "
                          "DEFINEDBEHAVIOR-010)");
        }
        // The copy is the variable's value here: the version current here,
        // which no later write of the variable replaces.
        Local copy = stored;
        copy.capture = Local::Capture{declaration, variable, false};
        copy.referent = std::nullopt;
        copy.initialization = std::nullopt;
        copy.refinement_owed = copy.version;
        declaring.push_back(std::move(copy));
    }
    struct Initialized {
        std::uint32_t version = 0;
        std::size_t entry = 0;
        Expr value;
        Type type;
    };
    std::vector<Initialized> initialized;
    for (const CXCursor variable : captures->initialized) {
        const std::string spelled = take(clang_getCursorSpelling(variable));
        const Type type = convert_type(clang_getCursorType(variable), 0, ReferenceModel::Opaque, refinements);
        if (!scalar(type)) {
            return reject(lambda_at(*lambda) + " declares init-capture '" + spelled + "' of type '" + type.spelling +
                          "'; an init-capture is modeled for an integer, a floating value, 'bool' or an enumeration "
                          "only (SPEC.md "
                          "CONSTRUCT-078)");
        }
        std::vector<std::size_t> invalidated;
        std::optional<Expr> value = evaluate(clang_Cursor_getVarDeclInitializer(variable), declaring, invalidated);
        if (!value) {
            return std::nullopt;
        }
        if (!invalidated.empty() ||
            (!std::holds_alternative<Unsupported>(value->node) && !same_modeled_value(type, value->type))) {
            return reject(lambda_at(*lambda) + " initializes init-capture '" + spelled +
                          "' in a way that is not modeled (SPEC.md CONSTRUCT-078)");
        }
        Local member{.declaration = variable, .version = next_version++, .type = type, .spelling = spelled};
        member.capture = Local::Capture{declaration, variable, false};
        member.refinement_owed = member.version;
        valid_versions.insert(member.version);
        initialized.push_back(Initialized{member.version, declaring.size(), std::move(*value), type});
        declaring.push_back(std::move(member));
    }
    std::optional<Expr> body = lower_declaration(declared, index + 1, next, declaring, depth);
    for (auto made = initialized.rbegin(); body && made != initialized.rend(); ++made) {
        body = bind(made->version, place_of(declaring, made->entry), std::move(made->value), std::move(*body),
                    declaration, made->type);
    }
    return body;
}

// A call of a lambda, its body lowered where the call stands (SPEC.md
// EXPR-029). Its arguments are evaluated where the caller stands; then its
// parameters are bound, its copies come into view, and its body runs, each
// return resuming the caller with the value it returns.
std::optional<Expr> BodyLowering::lower_closure_call(CXCursor cursor, const Locals& locals, unsigned depth,
                                                     const Resume& resume) {
    if (!executable_state) {
        return reject(kSpecificationLambda);
    }
    const std::optional<ClosureCall> call = closure_call(cursor);
    if (!call) {
        return reject("the lambda this call runs could not be resolved");
    }
    const CXCursor callee = call->call_operator;
    const std::string called = lambda_at(call->lambda);
    if (inlines.size() >= kMaxInlinedLambdas) {
        return reject("calls of lambdas nested more than " + std::to_string(kMaxInlinedLambdas) +
                      " deep are not modeled");
    }
    if (const std::optional<std::string> alive = alive_destroyed(locals)) {
        return reject(called + " is called while local '" + *alive +
                      "', whose destructor this body runs, is alive, which is not modeled (SPEC.md CLASS-005, "
                      "CONSTRUCT-078)");
    }
    if (std::optional<std::string> refused = unmodeled_lambda(callee, invariant_prefix)) {
        return reject(std::move(*refused));
    }
    if (const std::optional<CXCursor> destroyed = destroyed_local(body_of(callee), *this, 0)) {
        return reject(called + " declares local '" + take(clang_getCursorSpelling(*destroyed)) +
                      "', whose destructor would run where its body ends, which is not modeled where a lambda is "
                      "called (SPEC.md CLASS-005, CONSTRUCT-078)");
    }
    const std::expected<Captures, std::string> captures = captures_of(call->lambda);
    if (!captures) {
        return reject(captures.error());
    }
    Type result = convert_type(clang_getCursorResultType(callee), 0, ReferenceModel::Opaque, refinements);
    if (result.kind != TypeKind::Void && !scalar(result)) {
        return reject(called + " returns '" + result.spelling +
                      "'; a lambda is modeled where it returns an integer, 'bool', an enumeration or nothing (SPEC.md "
                      "CONSTRUCT-078)");
    }
    if (refinements != nullptr && result.kind != TypeKind::Void) {
        auto refined = refinements_of(callee, clang_getCursorResultType(callee), *refinements);
        if (!refined) {
            return reject(std::move(refined.error().message));
        }
        result.refinements = std::move(*refined);
    }
    // Each argument is evaluated where the caller stands, before the body
    // runs; a parameter by value is a new object holding it, and one by
    // reference binds the storage it names (C++ [expr.call], SPEC.md 12.9).
    Locals inner = locals;
    struct Bound {
        std::uint32_t version = 0;
        std::size_t entry = 0;
        Expr value;
        Type type;
    };
    std::vector<Bound> bound;
    const int count = clang_Cursor_getNumArguments(callee);
    for (int position = 0; position < count && static_cast<std::size_t>(position) < call->arguments.size();
         ++position) {
        const CXCursor parameter = clang_Cursor_getArgument(callee, static_cast<unsigned>(position));
        const CXCursor argument = call->arguments[static_cast<std::size_t>(position)];
        const std::string spelled = take(clang_getCursorSpelling(parameter));
        const CXType written = clang_getCursorType(parameter);
        const CXTypeKind passing = clang_getCanonicalType(written).kind;
        const bool reference = passing == CXType_LValueReference || passing == CXType_RValueReference;
        const CXType value_type = reference ? reference_value_type(written) : written;
        Type type = convert_type(value_type, 0, ReferenceModel::Opaque, refinements);
        if (!scalar(type)) {
            return reject(unmodeled_parameter_message(called, spelled, take(clang_getTypeSpelling(written))));
        }
        if (refinements != nullptr) {
            auto refined = refinements_of(parameter, value_type, *refinements);
            if (!refined) {
                return reject(std::move(refined.error().message));
            }
            type.refinements = std::move(*refined);
        }
        const bool defaulted = is_default_argument(argument);
        if (reference && defaulted) {
            return reject("the default argument of reference " +
                          default_owner(callee, static_cast<unsigned>(position)) +
                          " binds storage this call does not name, which is not modeled (SPEC.md R.16)");
        }
        if (reference && !is_prvalue(argument)) {
            const std::optional<std::size_t> referent = tracked_place(argument, inner, signature);
            if (!referent) {
                return reject(untracked_binding_message(called, spelled));
            }
            if (!same_modeled_value(type, inner[*referent].type)) {
                return reject("reference binding changes the modeled value type");
            }
            inner.push_back(Local{.declaration = parameter,
                                  .version = next_version++,
                                  .type = type,
                                  .referent = referent,
                                  .spelling = spelled});
            continue;
        }
        // A default argument is evaluated where the call stands, as if the
        // caller had written it, with none of the caller's names in scope
        // (SPEC.md R.16; C++ [dcl.fct.default]).
        std::vector<std::size_t> invalidated;
        std::optional<Expr> value =
            defaulted ? std::optional<Expr>(lower_default_argument(cursor, callee, static_cast<unsigned>(position),
                                                                   argument, signature, depth))
                      : evaluate(argument, inner, invalidated);
        if (!value) {
            return std::nullopt;
        }
        if (!invalidated.empty()) {
            return reject("an argument of the call of " + called +
                          " calls a function that writes storage, which is not modeled inside a lambda's call; call "
                          "it in a statement of its own");
        }
        if (!std::holds_alternative<Unsupported>(value->node) && !same_modeled_value(type, value->type)) {
            return reject(conversion_message(value->type.spelling, spelled, called));
        }
        const std::uint32_t version = next_version++;
        // The parameter holds the argument where its type admits it, which
        // the binding owes (SPEC.md REFINEOBL-002).
        valid_versions.insert(version);
        bound.push_back(Bound{version, inner.size(), std::move(*value), type});
        inner.push_back(Local{.declaration = parameter, .version = version, .type = type, .spelling = spelled});
    }
    if (static_cast<std::size_t>(count) != call->arguments.size()) {
        return reject("the arguments of the call of " + called + " could not be matched to its parameters");
    }
    // The copies come into view where the body runs. A lambda called where it
    // is written is created here, so its copies are the values here.
    InlineFrame frame;
    frame.call = cursor;
    frame.lambda = call->lambda;
    frame.call_operator = callee;
    frame.result = result;
    frame.caller_type = result_type;
    frame.resume = &resume;
    frame.locals_outside = locals.size();
    frame.loops_outside = frames.size();
    frame.switches_outside = switch_frames.size();
    const auto copied = [&](CXCursor variable) -> std::optional<std::size_t> {
        if (clang_Cursor_isNull(call->closure) == 0) {
            return copy_of(inner, call->closure, variable);
        }
        const std::optional<std::size_t> entry = find_local(inner, variable);
        if (!entry.has_value() || !scalar(inner[*entry].type) || !inner[*entry].path.empty() ||
            inner[*entry].is_deref() || !inner[*entry].assigned) {
            return std::nullopt;
        }
        return entry;
    };
    if (clang_Cursor_isNull(call->closure) != 0 && !captures->initialized.empty()) {
        return reject(called + " is called where it is written and declares an init-capture, which is not modeled "
                               "(SPEC.md CONSTRUCT-078)");
    }
    std::vector<CXCursor> copies = captures->copied;
    copies.insert(copies.end(), captures->initialized.begin(), captures->initialized.end());
    for (const CXCursor variable : copies) {
        const std::optional<std::size_t> made = copied(variable);
        if (!made.has_value()) {
            if (clang_getCursorKind(variable) == CXCursor_ParmDecl && signature.position_of(variable).has_value() &&
                !find_local(locals, variable).has_value() && !aggregates::tracked_inside(locals, variable, {})) {
                continue;
            }
            return reject(called + " captures '" + take(clang_getCursorSpelling(variable)) +
                          "' by copy, and its copy is not modeled here (SPEC.md CONSTRUCT-078)");
        }
        Local visible = inner[*made];
        visible.capture = Local::Capture{call->closure, variable, true};
        visible.referent = std::nullopt;
        visible.initialization = std::nullopt;
        frame.copies.push_back(inner.size());
        inner.push_back(std::move(visible));
    }
    // A name in the body means what it meant where the lambda is written: a
    // copy of a lambda around it there, and otherwise the variable itself,
    // never the copy of a lambda this call merely stands in.
    for (const InlineFrame* around : inlines) {
        if (written_inside(call->lambda, around->lambda)) {
            continue;
        }
        for (const std::size_t copy : around->copies) {
            std::optional<Local::Capture>& capture = inner[copy].capture;
            if (capture.has_value() && capture->visible) {
                capture->visible = false;
                frame.hidden.push_back(copy);
            }
        }
    }
    const std::vector<CXCursor> statements = children_of(body_of(callee));
    Continuation end;
    end.inlined = &frame;
    const Continuation start{&end, &statements, 0};
    std::swap(chosen_arms, frame.arms);
    result_type = result;
    inlines.push_back(&frame);
    std::optional<Expr> lowered = lower_statements(start, inner, depth + 1);
    inlines.pop_back();
    result_type = frame.caller_type;
    std::swap(chosen_arms, frame.arms);
    for (auto parameter = bound.rbegin(); lowered && parameter != bound.rend(); ++parameter) {
        lowered = bind(parameter->version, place_of(inner, parameter->entry), std::move(parameter->value),
                       std::move(*lowered), cursor, parameter->type);
    }
    return lowered;
}

// The lambda's body left by a return, or by reaching its end: its copies leave
// view, its parameters and locals end with it, and the caller resumes with the
// value it returned, which the call's result type admits (SPEC.md
// REFINEOBL-002). A return inside a loop or a `switch` of the body leaves it:
// the caller resumes in the loops and the switches the call stands in.
std::optional<Expr> BodyLowering::leave_closure(Expr value, const Locals& locals, CXCursor at) {
    InlineFrame& frame = *inlines.back();
    // What an object of the body was left holding is owed of it before the
    // object ends.
    const auto pending = unowed_objects(locals);
    if (!pending) {
        return reject(pending.error());
    }
    if (std::ranges::any_of(
            *pending, [&](const ObjectLevel& level) { return written_inside(level.declaration, frame.lambda); })) {
        return owing_objects(locals, at,
                             [&](const Locals& settled) { return leave_closure(std::move(value), settled, at); });
    }
    Locals after = locals;
    end_body_of(frame, after);
    const auto show = [&](std::size_t copy, bool visible) {
        if (std::optional<Local::Capture>& capture = after[copy].capture; capture.has_value()) {
            capture->visible = visible;
        }
    };
    for (const std::size_t copy : frame.copies) {
        show(copy, false);
    }
    for (const std::size_t copy : frame.hidden) {
        show(copy, true);
    }
    const bool valued = frame.result.kind != TypeKind::Void;
    const std::uint32_t version = next_version++;
    const std::string spelling = "the value " + lambda_at(frame.call_operator) + " returns";
    Expr returned = value;
    if (valued) {
        // The caller reads the value where it called the lambda.
        returned.type = frame.result;
        returned.location = presumed_location(clang_getCursorLocation(frame.call));
        returned.node = PlaceRef{version, anonymous_place(spelling)};
        valid_versions.insert(version);
    }
    const std::vector<const LoopFrame*> loops = frames;
    const std::vector<const SwitchFrame*> switches = switch_frames;
    frames.resize(std::min(frames.size(), frame.loops_outside));
    switch_frames.resize(std::min(switch_frames.size(), frame.switches_outside));
    inlines.pop_back();
    std::swap(chosen_arms, frame.arms);
    result_type = frame.caller_type;
    std::optional<Expr> rest = (*frame.resume)(after, std::move(returned));
    result_type = frame.result;
    std::swap(chosen_arms, frame.arms);
    inlines.push_back(&frame);
    frames = loops;
    switch_frames = switches;
    if (!rest || !valued) {
        return rest;
    }
    return bind(version, anonymous_place(spelling), std::move(value), std::move(*rest), at, frame.result);
}

} // namespace cppl::clangbridge::detail
