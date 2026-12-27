#include "access.hpp"
#include "aggregate_values.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "effect_events.hpp"
#include "expressions.hpp"
#include "ghost.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "overflow_builtins.hpp"
#include "passed_objects.hpp"
#include "places.hpp"
#include "refused_constructs.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "sum_types.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Statements, conditions and `if` in a verified body (SPEC.md 12.8, 12.7, C++
// [stmt.if]): the rest of a body lowered statement by statement, each statement
// form, and the routes a condition selects between, `&&`, `||` and `!`
// elaborated into the branches C++ gives them.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

// A condition's operators nest, and each `&&`/`||` places its second operand on
// a further route, so elaboration is bounded as expression depth is.
constexpr unsigned kMaxConditionDepth = 64;

// [expr.unary.op], DEFINEDBEHAVIOR-010. Discarding the built-in address
// of a live automatic scalar neither reads its value nor initializes it.
// Do not look through conversions, subscripts, dereferences or calls.
bool discarded_local_address(CXCursor statement, const Locals& locals) {
    const auto kind = clang_getCursorKind(statement);
    if ((kind != CXCursor_CStyleCastExpr && kind != CXCursor_CXXStaticCastExpr) ||
        clang_getCanonicalType(clang_getCursorType(statement)).kind != CXType_Void)
        return false;
    const auto cast = children_of(statement);
    if (cast.size() != 1)
        return false;
    const auto address = cast.front();
    if (clang_getCursorKind(address) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(address) != CXUnaryOperator_AddrOf)
        return false;
    const auto operands = children_of(address);
    if (operands.size() != 1)
        return false;
    const auto name = operands.front();
    if (clang_getCursorKind(name) != CXCursor_DeclRefExpr)
        return false;
    const auto variable = clang_getCursorReferenced(name);
    if (clang_getCursorKind(variable) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(variable) != 0 ||
        !integral(clang_getCursorType(variable)))
        return false;
    const auto index = find_local(locals, variable);
    return index && !locals[*index].referent && !locals[*index].external && !locals[*index].unreadable;
}

// Whether `leaf`, through parentheses and nodes that keep its value, is a
// call of the program's own functions that writes what it is handed through
// its reference parameters or its object, or may write through a pointer or a
// view. A call whose value a conversion changes is not one: the conversion is
// built apart from its operand, which is refused there if it writes. Nor is a
// call whose unsafe code may write what it is handed.
bool writing_call(CXCursor leaf, UnsafeEffects* unsafe) {
    CXCursor cursor = leaf;
    while (const std::optional<CXCursor> inner = bridge::enclosed_operand(cursor)) {
        if (!bridge::same_modeled_value(convert_type(clang_getCursorType(cursor)),
                                        convert_type(clang_getCursorType(*inner)))) {
            return false;
        }
        cursor = *inner;
    }
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr) {
        return false;
    }
    const std::optional<CallWrites> writes = writes_of(cursor, unsafe);
    return writes.has_value() && !(writes->opaque && writes_unsafely(unsafe, clang_getCursorReferenced(cursor)));
}

std::string statement_name(CXCursorKind kind) {
    switch (kind) {
        case CXCursor_SwitchStmt:
            return "a 'switch' statement";
        case CXCursor_GotoStmt:
        case CXCursor_IndirectGotoStmt:
            return "a 'goto' statement";
        case CXCursor_LabelStmt:
            return "a label";
        case CXCursor_CXXThrowExpr:
            return "a 'throw' that is not a statement of its own";
        case CXCursor_NullStmt:
            return "an empty statement";
        case CXCursor_CXXDeleteExpr:
            return "a 'delete', which destroys an object no place of this body holds, through the destructor its "
                   "dynamic type selects where that is virtual (SPEC.md EXPR-027, CLASS-015)";
        default:
            return "'" + take(clang_getCursorKindSpelling(kind)) + "'";
    }
}

// Whether control leaves the function rather than reaching what follows. It
// decides reachability only; what each statement means is decided by the
// lowering below.
bool terminates(CXCursor statement, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    const CXCursorKind kind = clang_getCursorKind(statement);
    if (kind == CXCursor_ReturnStmt || kind == CXCursor_BreakStmt || kind == CXCursor_ContinueStmt ||
        clang_getCursorKind(strip_parens(statement)) == CXCursor_CXXThrowExpr) {
        return true;
    }
    if (kind == CXCursor_CompoundStmt) {
        const std::vector<CXCursor> nested = children_of(statement);
        return std::ranges::any_of(nested, [depth](CXCursor child) { return terminates(child, depth + 1); });
    }
    if (kind == CXCursor_IfStmt) {
        const std::vector<CXCursor> parts = children_of(statement);
        return parts.size() == 3 && terminates(parts[1], depth + 1) && terminates(parts[2], depth + 1);
    }
    return false;
}

} // namespace

std::string unmodeled_statement(const std::string& found) {
    return "only if/else, while and for loops, blocks, local declarations, assignments, and return statements are "
           "modeled; found " +
           found;
}

std::optional<Expr> BodyLowering::lower_statements(const Continuation& from, const Locals& locals, unsigned depth) {
    // Each statement lowers the rest of the body inside itself, so this
    // bounds the statements on one path as well as their nesting.
    if (depth > kMaxExpressionDepth) {
        return reject("more than " + std::to_string(kMaxExpressionDepth) +
                      " nested or consecutive statements on one path are not modeled");
    }
    if (locals.unordered.has_value()) {
        return once_ordered(locals, [&](const Locals& ended) { return lower_statements(from, ended, depth); });
    }
    // A statement being lowered with an exceptional continuation is told what
    // it has written on its way here (unwinding.cpp).
    Paused paused;
    observe(&from, locals, paused);
    // An object whose type refines the whole, which the statement before left
    // at a version its refinement was not owed of -- through a call, an
    // assignment of the whole or an unsafe block -- owes it here, before
    // anything after that statement runs (refined_objects.cpp).
    const auto pending = unowed_objects(locals);
    if (!pending)
        return reject(pending.error());
    if (!pending->empty()) {
        return owing_objects(locals, current_statement,
                             [&](const Locals& settled) { return lower_statements(from, settled, depth); });
    }
    if (from.header != nullptr) {
        // The initializer can have started an object's lifetime since the
        // statement was scanned. Its condition and increment run inside it.
        if (clang_Cursor_isNull(from.header->condition) == 0)
            expose_calls(from.header->condition, from, locals);
        if (from.header->increment)
            expose_calls(*from.header->increment, from, locals);
        return lower_loop(*from.header, locals, depth + 1);
    }
    if (from.iteration != nullptr) {
        return end_iteration(*from.iteration, from.after_increment, locals, depth + 1);
    }
    if (from.dispatch != nullptr) {
        return lower_switch_dispatch(*from.dispatch, locals, depth + 1);
    }
    if (from.left != nullptr) {
        return leave_switch(*from.left, locals, depth + 1);
    }
    if (from.branch != nullptr) {
        expose_calls(from.branch->parts.front(), from, locals);
        return lower_branch(*from.branch, locals, depth + 1);
    }
    if (from.decision != nullptr) {
        return lower_loop_condition(from.decision->condition, from, *from.decision->iterate, *from.decision->leave,
                                    locals, depth + 1);
    }
    // The end of a lambda's body lowered where it was called: a lambda
    // returning nothing returns there (C++ [stmt.return]); flowing off the
    // end of one that returns a value is undefined.
    if (from.inlined != nullptr) {
        const bool returns_nothing = result_type.kind == TypeKind::Void;
        if (returns_nothing) {
            return leave_closure(void_value(from.inlined->call), locals, from.inlined->call);
        }
        return reject(
            "the lambda called at line " +
            std::to_string(presumed_location(clang_getCursorLocation(from.inlined->call)).line) +
            " reaches the end of its body without returning a value, which is undefined behavior (C++ [stmt.return])");
    }
    if (from.index == from.statements->size()) {
        // Where a block ends, the lifetime of each local it declares ends,
        // and the destructor of each that has one runs (SPEC.md CLASS-005).
        if (from.outer == nullptr) {
            if (from.rethrows != nullptr) {
                return end_handler(from, locals, depth);
            }
            if (result_type.kind == TypeKind::Void) {
                const CXCursor at = clang_getNullCursor();
                return returning(void_value(at), locals, at);
            }
            return reject("every path must return a value");
        }
        return leave_scopes(from.outer, locals, clang_getNullCursor(),
                            [&](const Locals& state) { return lower_statements(*from.outer, state, depth + 1); });
    }
    const CXCursor statement = (*from.statements)[from.index];
    if (const std::optional<std::string> marker = contradiction_marker(statement)) {
        return lower_contradiction(*marker, *from.statements, from.index, locals);
    }
    if (const std::optional<std::string> marker = split_marker(*from.statements, from.index)) {
        return lower_split(*marker, from, locals, depth);
    }
    if (ghost_marker_of(statement, invariant_prefix)) {
        return lower_ghost(from, locals, depth);
    }
    Continuation next{from.outer, from.statements, from.index + 1};
    next.labels = from.labels;
    // An unsafe block says for itself why a way out of it is refused. A
    // statement a switch's label leads into is reached by that label, and a
    // labelled statement by a `goto` to it, which lowers it on its own path.
    const bool labelled = (next.labels != nullptr && std::ranges::contains(*next.labels, next.index)) ||
                          (next.index != from.statements->size() &&
                           clang_getCursorKind((*from.statements)[next.index]) == CXCursor_LabelStmt);
    if (next.index != from.statements->size() && !labelled &&
        !unsafe_marker_of(statement, invariant_prefix).has_value() && terminates(statement, 0)) {
        return reject("unreachable trailing statements are not modeled");
    }
    return lower_statement(statement, next, locals, depth);
}

// Lower one statement, then bind every dereference place it formed.
//
// The binding wraps the whole statement's value, so each pointee has an
// entry value before anything reads it. Doing it here rather than in each
// statement form is what keeps a dereference from needing a lowering rule
// of its own (RFC 0014 §17 step 6).
std::optional<Expr> BodyLowering::lower_statement(CXCursor statement, const Continuation& next, const Locals& locals,
                                                  unsigned depth) {
    if (!destructions.empty() || !tries.empty() || unwinds_object()) {
        expose_calls(statement, next, locals);
    }
    std::vector<Local> enclosing;
    enclosing.swap(formed_derefs);
    const std::uint32_t enclosing_floor = std::exchange(formed_floor, next_version);
    const CXCursor outer = current_statement;
    current_statement = statement;
    // A statement that may end by an exception while a local whose
    // destructor this body runs is alive, or inside a `try` block, has a
    // continuation for that exception (unwinding.cpp, handlers.cpp), and so
    // has the condition of an `if`, a loop or a `switch` (`lower_deciding`).
    // Lowered again after its nested effects, a statement is still inside the
    // one it already has.
    std::vector<Function::ExposedCall> sites;
    if (clang_equalCursors(outer, statement) == 0 && excepting(next, locals)) {
        sites = statement_throwing_sites(statement);
    }
    const auto normal = [&]() -> std::optional<Expr> {
        if (!signature.clause) {
            if (const auto value = throwing_value(statement, signature.cxx17_or_later)) {
                return route_throws(*value, next, locals, depth, [&](const Locals& state) {
                    return lower_statement_form(statement, next, state, depth);
                });
            }
        }
        return lower_statement_form(statement, next, locals, depth);
    };
    std::optional<Expr> lowered =
        sites.empty() ? normal() : lower_excepting(statement, next, locals, sites, depth, normal);
    current_statement = outer;
    if (lowered) {
        lowered = bind_formed_derefs(std::move(*lowered), statement);
    }
    formed_derefs = std::move(enclosing);
    formed_floor = enclosing_floor;
    return lowered;
}

std::optional<Expr> BodyLowering::lower_statement_form(CXCursor statement, const Continuation& next,
                                                       const Locals& locals, unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(statement);
    if (const std::optional<CXCursor> marker = unsafe_marker_of(statement, invariant_prefix)) {
        return lower_unsafe(statement, *marker, next, locals, depth);
    }
    if (const std::optional<CXCursor> marked = likelihood_marked(statement)) {
        return lower_statement(*marked, next, locals, depth + 1);
    }
    if (kind == CXCursor_CompoundStmt) {
        const std::vector<CXCursor> nested = children_of(statement);
        return lower_statements(Continuation{&next, &nested, 0}, locals, depth + 1);
    }
    // A `try` statement: its block, then what follows it, and where an
    // exception thrown in the block goes, its handlers (handlers.cpp).
    if (kind == CXCursor_CXXTryStmt) {
        return lower_try(statement, next, locals, depth);
    }
    // A parenthesized expression is the expression it holds (C++
    // [expr.prim.paren]). A comma fold, `((total += values), ...)`, is
    // instantiated as commas between parenthesized operands (SPEC.md G.10).
    if (kind == CXCursor_ParenExpr) {
        const std::vector<CXCursor> inner = children_of(statement);
        if (inner.size() == 1) {
            return lower_statement_form(inner.front(), next, locals, depth + 1);
        }
    }
    // Clang wraps assignment from a temporary in an expression with
    // cleanups. Look for an object selection before lowering either arm.
    if (kind == CXCursor_UnexposedExpr) {
        const CXCursor inner = strip_parens(statement);
        if (clang_getCursorKind(inner) == CXCursor_CallExpr && aggregates::assigns_whole(inner) &&
            temporaries_destroy_silently(statement)) {
            return lower_statement_form(inner, next, locals, depth + 1);
        }
    }
    if (!signature.clause && discarded_local_address(statement, locals))
        return lower_statements(next, locals, depth + 1);
    // EXPR-017. A discarded built-in conditional with two scalar writes
    // has exactly the continuations of an if/else. Lower each write as a
    // statement on its own route, before examining any nested effects.
    if (!signature.clause && kind == CXCursor_ConditionalOperator && integral(clang_getCursorType(statement))) {
        const auto parts = children_of(statement);
        if (parts.size() == 3 && effect_of(parts[1]) != Effect::None && effect_of(parts[2]) != Effect::None &&
            temporaries_destroy_silently(statement))
            return lower_branch(statement, parts, next, locals, depth);
    }
    if (const auto selected = selection_to_split(statement)) {
        const auto replay = [&](const Locals& state) {
            return forming(statement, [&] { return lower_statement_form(statement, next, state, depth + 1); });
        };
        return lower_selection(*selected, statement, replay, locals, depth);
    }
    // Side effects inside the statement's expressions are lowered first, each
    // as a write of its own (nested_effects.cpp). A comma that is the whole
    // statement is two statements, below.
    if (kind != CXCursor_BinaryOperator || clang_getCursorBinaryOperatorKind(statement) != CXBinaryOperator_Comma) {
        const std::optional<SideEffects> effects = nested_effects(statement, locals);
        if (!effects) {
            return std::nullopt;
        }
        if (!effects->events.empty()) {
            return lower_effects(*effects, locals, depth, [&](const Locals& state) {
                return lower_statement(statement, next, state, depth + 1);
            });
        }
    }
    // `throw e;` ends the path (SPEC.md 33), running the destructor of each
    // local alive as the exception leaves its scope (Annex K.2), into a
    // handler that catches it (K.3).
    if (clang_getCursorKind(strip_parens(statement)) == CXCursor_CXXThrowExpr) {
        Paused paused;
        observe(nullptr, locals, paused);
        return lower_throw(strip_parens(statement), next, locals, depth);
    }
    // A checked arithmetic builtin whose result is discarded is the write it
    // makes, lowered above as the statement's side effect.
    if (const ChosenArm* written = overflow_builtin(statement) ? chosen_for(chosen_arms, statement) : nullptr) {
        written->read = true;
        return lower_statements(next, locals, depth + 1);
    }
    if (kind == CXCursor_CallExpr)
        return lower_call(statement, next, locals, depth);
    // A container mutator whose argument is a temporary stands inside the
    // node Clang adds to destroy that temporary at the statement's end.
    if (kind == CXCursor_UnexposedExpr) {
        const CXCursor inner = strip_parens(statement);
        if (clang_getCursorKind(inner) == CXCursor_CallExpr && sequence_call(inner).has_value()) {
            return lower_call(inner, next, locals, depth);
        }
        // So does a write of a std::optional, std::variant or std::expected
        // from a temporary such as a `std::unexpected`: each operand it
        // models is a scalar, a struct of them or a value of its own type
        // with such payloads, whose destruction runs no code of the program's.
        if (const std::optional<SumCall> call = sum_call(inner); call && is_sum_write(*call)) {
            return lower_call(inner, next, locals, depth);
        }
        // A call whose temporaries are destroyed without running any code
        // of the program's is the call it holds: the cleanup has no effect.
        if (clang_getCursorKind(inner) == CXCursor_CallExpr && temporaries_destroy_silently(statement)) {
            return lower_call(inner, next, locals, depth);
        }
        // So is an assignment or an update whose operands create such a
        // temporary, as a braced list a `const` reference parameter binds.
        if (effect_of(inner) != Effect::None && temporaries_destroy_silently(statement)) {
            return lower_statement_form(inner, next, locals, depth + 1);
        }
        if (clang_getCursorKind(inner) == CXCursor_CallExpr) {
            return reject("a call statement creates a temporary whose destruction at the statement's end runs a "
                          "user-provided destructor, which is not modeled (SPEC.md STDMODEL-023)");
        }
    }
    if (scalar_lifetimes && (kind == CXCursor_CXXNewExpr || kind == CXCursor_CXXDeleteExpr))
        return lifetime_statement(statement, next, locals, depth);
    if (const auto input = empty_assembly_input(statement)) {
        // The register value is discarded, but computing it owes every
        // ordinary defined-behavior obligation on this path.
        Locals state = locals;
        if (!begin_unordered(*input, clang_getNullCursor(), state))
            return std::nullopt;
        Expr value = build_expression(*input, signature, state, 0);
        const auto version = next_version++;
        auto body = lower_statements(next, state, depth + 1);
        if (!body)
            return std::nullopt;
        return bind(version, anonymous_place("assembly input"), std::move(value), std::move(*body), statement);
    }
    if (kind == CXCursor_NullStmt || is_fallthrough(statement) || is_empty_comma_fold(statement))
        return lower_statements(next, locals, depth + 1);
    // `a, b;` as a statement, and as a `for` increment, runs `a` and then
    // `b`, each as a statement of its own (C++ [expr.comma]); `a, b, c` is
    // `(a, b), c`. A comma inside another expression is not this.
    if (kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Comma) {
        const std::vector<CXCursor> operands = children_of(statement);
        if (operands.size() != 2) {
            return reject("the operands of this comma operator could not be resolved");
        }
        const std::vector<CXCursor> right{operands[1]};
        const Continuation then{&next, &right, 0};
        return lower_statement(operands[0], then, locals, depth + 1);
    }
    if (kind == CXCursor_SwitchStmt) {
        return lower_switch(statement, next, locals, depth);
    }
    if (kind == CXCursor_ReturnStmt) {
        const std::vector<CXCursor> returned = children_of(statement);
        if (returned.empty() && result_type.kind == TypeKind::Void)
            return give_back(void_value(statement), locals, statement);
        if (returned.size() != 1)
            return reject("a return requires one value");
        return lower_returned(returned.front(), statement, locals, depth);
    }
    if (kind == CXCursor_DeclStmt) {
        // The projector puts one declaration in a templated body to make
        // C++ instantiate that specialization's contract probes with it.
        // It names a probe and computes nothing, so it is not a statement
        // of the program being verified and is stepped over rather than
        // modeled (SPEC.md TEMPLATE-001).
        if (is_instantiation_marker(statement)) {
            return lower_statements(next, locals, depth + 1);
        }
        return lower_declaration(children_of(statement), 0, next, locals, depth);
    }
    if (kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Assign) {
        return lower_assignment(statement, next, locals, depth);
    }
    if (kind == CXCursor_CompoundAssignOperator || kind == CXCursor_UnaryOperator) {
        return lower_update(statement, next, locals, depth);
    }
    const std::vector<CXCursor> parts = children_of(statement);
    if (kind == CXCursor_IfStmt) {
        return lower_if(statement, next, locals, depth);
    }
    // The condition variable of an `if` or a `switch`, which no other
    // statement list holds.
    if (kind == CXCursor_VarDecl) {
        return lower_declaration(std::vector<CXCursor>{statement}, 0, next, locals, depth);
    }
    if (kind == CXCursor_WhileStmt) {
        // A condition variable is declared at each iteration's head, and the
        // condition then tests it (C++ [stmt.while]).
        const bool declares = parts.size() == 3 && clang_getCursorKind(parts[0]) == CXCursor_VarDecl;
        const std::size_t condition = declares ? 1 : 0;
        if (parts.size() != condition + 2 || clang_isExpression(clang_getCursorKind(parts[condition])) == 0) {
            return reject("the parts of this while loop could not be resolved");
        }
        LoopHeader header{statement, parts[condition], parts[condition + 1], std::nullopt, &next};
        if (declares) {
            header.variable = parts[0];
        }
        return lower_loop(header, locals, depth);
    }
    if (kind == CXCursor_ForStmt) {
        return lower_for(statement, next, locals, depth);
    }
    if (kind == CXCursor_BreakStmt) {
        return lower_break(statement, locals, depth);
    }
    if (kind == CXCursor_ContinueStmt) {
        if (frames.empty()) {
            return reject("'continue' outside a modeled loop");
        }
        // A `continue` leaves the iteration's blocks, and the lifetime of
        // each local they declare ends there (SPEC.md CLASS-005).
        const LoopFrame& frame = *frames.back();
        return leave_scopes(frame.exit, locals, statement,
                            [&](const Locals& state) { return end_iteration(frame, false, state, depth); });
    }
    if (kind == CXCursor_DoStmt) {
        if (parts.size() != 2 || clang_isExpression(clang_getCursorKind(parts[1])) == 0) {
            return reject("the parts of this do loop could not be resolved");
        }
        const LoopHeader header{statement, parts[1], parts[0], std::nullopt, &next, true};
        return lower_loop(header, locals, depth);
    }
    if (kind == CXCursor_GotoStmt) {
        return lower_goto(statement, next, locals, depth);
    }
    // A label names the statement it labels, an expression statement
    // included, and does nothing itself; a `goto` to it continues from here.
    if (kind == CXCursor_LabelStmt) {
        if (parts.size() != 1 || (clang_isStatement(clang_getCursorKind(parts[0])) == 0 &&
                                  clang_isExpression(clang_getCursorKind(parts[0])) == 0)) {
            return reject("the statement this label names could not be resolved");
        }
        return lower_statement(parts[0], next, locals, depth);
    }
    if (kind == CXCursor_CXXForRangeStmt) {
        return lower_range_for(statement, next, locals, depth);
    }
    // A statement attribute other than a likelihood is named as written: one,
    // such as `[[assume(e)]]`, may give the statement a meaning no part of this
    // body models (C++ [dcl.attr.grammar]).
    if (const std::optional<std::string> attributes = statement_attributes(statement)) {
        return reject(unmodeled_statement("a statement with the attribute '" + *attributes +
                                          "'; of statement attributes only '[[likely]]', '[[unlikely]]' and "
                                          "'[[fallthrough]]' are modeled"));
    }
    // A delete keeps the name `statement_name` gives it, which says more of it.
    const std::optional<std::string> construct =
        kind == CXCursor_CXXDeleteExpr ? std::nullopt : refused_construct(strip_parens(statement));
    return reject(unmodeled_statement(construct ? *construct : statement_name(kind)));
}

std::optional<Expr> BodyLowering::lower_for(CXCursor statement, const Continuation& next, const Locals& locals,
                                            unsigned depth) {
    const std::optional<ForParts> parts = for_parts(statement);
    if (!parts) {
        return reject("the parts of this for loop could not be resolved");
    }
    if ((parts->condition && clang_isExpression(clang_getCursorKind(*parts->condition)) == 0) ||
        (parts->variable && !parts->condition)) {
        return reject("the condition of this for loop could not be resolved");
    }
    // A `for` without a condition runs until a `break` or a `return` leaves
    // it (SPEC.md LOOP-001); one whose condition declares a variable declares
    // it at each iteration's head, as a `while` does (C++ [stmt.for]).
    LoopHeader header{statement, parts->condition.value_or(clang_getNullCursor()), parts->body, parts->increment,
                      &next};
    header.variable = parts->variable.value_or(clang_getNullCursor());
    if (!parts->initialization) {
        return lower_loop(header, locals, depth);
    }
    // The initialization runs once, before the loop, with the loop as what
    // follows it.
    Continuation entered;
    entered.header = &header;
    if (clang_getCursorKind(*parts->initialization) != CXCursor_DeclStmt)
        return lower_statement(*parts->initialization, entered, locals, depth);
    // Keep the declaration list in the continuation chain through the
    // loop, including the increment on a continue. Reaching its end after
    // the loop uses the same leave_scopes transition as a compound statement.
    const std::vector<CXCursor> prefix{*parts->initialization};
    const Continuation end{&next, &prefix, prefix.size()};
    header.exit = &end;
    return lower_statements(Continuation{&entered, &prefix, 0}, locals, depth);
}

// Elaborate an `if` condition into the routes it selects between.
//
// `&&` and `||` state a proposition, and a proposition is not a value: the
// core computes no Boolean from one (SPEC.md 12.7). They are not lowered as
// values here either. They are elaborated into the branch structure C++
// already gives them, which is what makes short-circuit evaluation exact
// rather than approximated:
//
//     if (A && B) T else F   ==>   if (A) { if (B) T else F } else F
//     if (A || B) T else F   ==>   if (A) T else { if (B) T else F }
//     if (!A)     T else F   ==>   if (A) F else T
//
// `B` appears only under the route on which C++ evaluates it, so no route
// can state a fact about an operand that did not execute on it. The false
// route of `A && B` is the union of `!A` and `A && !B`; it is represented as
// those two routes, never as a single route supposing both operands false.
// Nesting recurses, so each operand is itself elaborated the same way.
std::optional<std::pair<std::uint32_t, bool>> BodyLowering::null_test(CXCursor condition) const {
    condition = strip_parens(condition);
    const std::vector<CXCursor> operands = children_of(condition);
    if (clang_getCursorKind(condition) != CXCursor_BinaryOperator || operands.size() != 2) {
        return std::nullopt;
    }
    const enum CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(condition);
    if (op != CXBinaryOperator_EQ && op != CXBinaryOperator_NE) {
        return std::nullopt;
    }
    for (std::size_t side = 0; side < 2; ++side) {
        const CXCursor pointer = strip_parens(operands[side]);
        if (clang_getCursorKind(strip_parens(operands[1 - side])) != CXCursor_CXXNullPtrLiteralExpr ||
            clang_getCursorKind(pointer) != CXCursor_DeclRefExpr) {
            continue;
        }
        const CXCursor declaration = clang_getCursorReferenced(pointer);
        const auto at = std::ranges::find_if(
            parameters, [&](CXCursor candidate) { return clang_equalCursors(candidate, declaration) != 0; });
        if (at == parameters.end() || clang_getCanonicalType(clang_getCursorType(declaration)).kind != CXType_Pointer) {
            return std::nullopt;
        }
        return std::pair{signature.position(static_cast<std::size_t>(at - parameters.begin())),
                         op == CXBinaryOperator_NE};
    }
    return std::nullopt;
}

std::optional<Expr> BodyLowering::lower_condition(CXCursor condition, const Branch& when_true, const Branch& when_false,
                                                  const Locals& locals, unsigned depth, bool if_condition,
                                                  bool route_effects) {
    if (depth > kMaxConditionDepth) {
        return reject("this condition nests more deeply than " + std::to_string(kMaxConditionDepth) + " operators");
    }
    const enum CXCursorKind kind = clang_getCursorKind(condition);
    if (const ChosenArm* chosen = chosen_for(chosen_arms, condition); chosen && chosen->sequenced) {
        chosen->read = true;
        if (chosen->arm) {
            const CXCursor value = *chosen->arm;
            return lower_condition(value, when_true, when_false, locals, depth + 1, if_condition, route_effects);
        }
        // The only implicit arms are the short-circuit results.
        return once_ordered(locals, clang_getCursorBinaryOperatorKind(condition) == CXBinaryOperator_LOr ? when_true
                                                                                                         : when_false);
    }
    if (kind == CXCursor_ParenExpr) {
        const auto inner = children_of(condition);
        if (inner.size() == 1)
            return lower_condition(inner[0], when_true, when_false, locals, depth + 1, if_condition, route_effects);
    }
    if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(condition) == CXUnaryOperator_LNot) {
        const auto operands = children_of(condition);
        if (operands.size() == 1)
            return lower_condition(operands[0], when_false, when_true, locals, depth + 1, if_condition, route_effects);
    }
    if (kind == CXCursor_BinaryOperator) {
        const enum CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(condition);
        const auto operands = children_of(condition);
        if ((op == CXBinaryOperator_LAnd || op == CXBinaryOperator_LOr) && operands.size() == 2) {
            const bool conjunction = op == CXBinaryOperator_LAnd;
            // The second operand is evaluated only on the route the first
            // operand's outcome leads to, which is where it is placed. A
            // call that writes is a step of its own only as the whole
            // condition: as an operand here, what the other operand reads
            // would depend on which runs first, and it stays refused.
            const Branch rest = [&](const Locals& state) -> std::optional<Expr> {
                return lower_condition(operands[1], when_true, when_false, state, depth + 1, false, route_effects);
            };
            return lower_condition(operands[0], conjunction ? rest : when_true, conjunction ? when_false : rest, locals,
                                   depth + 1, false, route_effects);
        }
    }
    // EXPR-015, EXPR-029. A Boolean conditional used as a test can
    // invoke closures in either arm. Decide the selector once and pass
    // the resulting state to the selected test, including inside &&/||.
    if (route_effects && kind == CXCursor_ConditionalOperator && splits_routes(condition)) {
        const auto parts = children_of(condition);
        const auto arm = [&](CXCursor test) -> Branch {
            return [&, test](const Locals& state) {
                return lower_condition(test, when_true, when_false, state, depth + 1, false, true);
            };
        };
        return lower_condition(parts[0], arm(parts[1]), arm(parts[2]), locals, depth + 1, false, true);
    }
    // A leaf's own side effects, where the condition is split into routes,
    // are lowered on the route that evaluates it, in the order C++ evaluates
    // them, before it (SPEC.md EXPR-015, ARITH-017).
    if (route_effects) {
        const std::optional<SideEffects> effects = condition_effects(condition, locals);
        if (!effects) {
            return std::nullopt;
        }
        if (!effects->events.empty()) {
            return lower_effects(*effects, locals, depth, [&](const Locals& state) {
                return lower_condition(condition, when_true, when_false, state, depth + 1);
            });
        }
    }
    if (if_condition && !signature.clause && writing_call(condition, unsafe_effects)) {
        return lower_writing_leaf(condition, when_true, when_false, locals);
    }
    // What the leaf reads through a subscript or a pointer is formed where the
    // leaf is evaluated, and owes its bound or capability on the routes that
    // reach it and nowhere else.
    return forming(condition, [&]() -> std::optional<Expr> {
        Locals state = locals;
        if (!begin_unordered(condition, clang_getNullCursor(), state) ||
            (!signature.clause && !form_places(condition, state)))
            return std::nullopt;
        Expr value = runtime_value(build_expression(condition, signature, state, 0), signature.clause);
        keep_handed(condition, state);
        // The branch, or the other operand of `&&` or `||`, runs after it.
        if (!end_unordered(state))
            return std::nullopt;
        // The route a test of a pointer parameter against `nullptr` leads to
        // where it is not null holds what the contract states of it there
        // (SPEC.md VERIFIED-046).
        const std::optional<std::pair<std::uint32_t, bool>> tested = null_test(condition);
        const auto route = [&](const Branch& branch, bool holds) -> std::optional<Expr> {
            if (!tested || tested->second != holds) {
                return branch(state);
            }
            tested_not_null.push_back(tested->first);
            std::optional<Expr> lowered = branch(state);
            tested_not_null.pop_back();
            return lowered;
        };
        std::optional<Expr> taken = route(when_true, true);
        std::optional<Expr> untaken = taken ? route(when_false, false) : std::nullopt;
        if (!taken || !untaken)
            return std::nullopt;
        if (return_paths(*taken) + return_paths(*untaken) > kMaxReturnPaths)
            return reject("more than " + std::to_string(kMaxReturnPaths) + " return paths are not modeled");
        Expr result;
        result.type = taken->type;
        result.location = value.location;
        result.node = Conditional{{std::move(value), std::move(*taken), std::move(*untaken)}};
        return result;
    });
}

// An `if` condition that is, whole, a call of the program's own functions
// writing what it is handed, such as `if (!fill(out))`. C++ sequences the
// call, its arguments and its writes before either branch (C++ [stmt.if],
// [intro.execution]), so it is evaluated as a call statement is: once, as a
// step of its own, and both branches continue from the versions it leaves
// (SPEC.md EXPR-002, VERIFIED-019). A call that writes inside a larger
// condition, `fill(a) == fill(b)`, `fill(out) + 1 > 0` or an operand of `&&`
// or `||`, is still refused where the condition is built.
std::optional<Expr> BodyLowering::lower_writing_leaf(CXCursor leaf, const Branch& when_true, const Branch& when_false,
                                                     const Locals& locals) {
    return forming(leaf, [&]() -> std::optional<Expr> {
        Locals state = locals;
        std::vector<std::size_t> invalidated;
        std::optional<Expr> value = evaluate(leaf, state, invalidated);
        if (!value || !end_unordered(state))
            return std::nullopt;
        std::optional<Expr> taken = when_true(state);
        std::optional<Expr> untaken = taken ? when_false(state) : std::nullopt;
        if (!taken || !untaken)
            return std::nullopt;
        if (return_paths(*taken) + return_paths(*untaken) > kMaxReturnPaths)
            return reject("more than " + std::to_string(kMaxReturnPaths) + " return paths are not modeled");
        const std::uint32_t version = next_version++;
        Expr read;
        read.type = value->type;
        read.location = value->location;
        read.node = PlaceRef{version, anonymous_place("if condition")};
        Expr body;
        body.type = taken->type;
        body.location = value->location;
        body.node = Conditional{{std::move(read), std::move(*taken), std::move(*untaken)}};
        for (const std::size_t changed : invalidated) {
            body = unknown(state, changed, std::move(body), leaf);
        }
        return bind(version, anonymous_place("if condition"), std::move(*value), std::move(body), leaf);
    });
}

// An `if` statement (C++ [stmt.if]). An init-statement runs first, in a
// scope enclosing the whole statement, so what it declares is visible in
// the condition and in both branches and ends after them; a condition
// variable is a local its initializer initializes, and the condition reads
// it. Which child is which is decided by where each stands against the
// head's parentheses: the parts written in them come first, and what
// follows them is the branches.
std::optional<Expr> BodyLowering::lower_if(CXCursor statement, const Continuation& next, const Locals& locals,
                                           unsigned depth) {
    const std::optional<SelectionHead> head = selection_head(statement);
    if (!head.has_value()) {
        return reject("the head of this 'if' statement could not be read");
    }
    if (head->immediate) {
        return reject("an 'if consteval' statement is not modeled: which branch runs depends on whether the "
                      "evaluation is a constant one, and a contract describes the function as it runs");
    }
    const std::vector<CXCursor> parts = children_of(statement);
    std::size_t inside = 0;
    while (inside < parts.size() && before(start_of(parts[inside]), head->file, head->close)) {
        ++inside;
    }
    const std::size_t branches = parts.size() - inside;
    // A fold that is the whole condition is instantiated without its own
    // parentheses, so the condition, its only part, starts inside them.
    const bool opens = stands_at(start_of(parts[0]), head->file, head->first) ||
                       (inside == 1 && within_fold(start_of(parts[0]), *head));
    if (inside == 0 || (branches != 1 && branches != 2) || !opens) {
        return reject("the parts of this 'if' statement could not be resolved");
    }
    // The parts in the parentheses: the init-statement, which ends before
    // the head's `;`, then a condition variable, then the condition.
    std::vector<CXCursor> prefix;
    std::size_t condition = 0;
    if (head->separator.has_value() && before(start_of(parts[0]), head->file, *head->separator)) {
        prefix.push_back(parts[0]);
        condition = 1;
    }
    if (condition < inside && clang_getCursorKind(parts[condition]) == CXCursor_VarDecl) {
        prefix.push_back(parts[condition]);
        ++condition;
    }
    // An init-statement no `;` in the head shows, written through a macro,
    // is not read as the condition.
    if (condition + 1 != inside || clang_isExpression(clang_getCursorKind(parts[condition])) == 0) {
        return reject("the parts of this 'if' statement could not be resolved");
    }
    // Both branches, and the false edge when there is no else, resume
    // just inside the scope of the initializer. Returning or jumping out
    // of the statement instead crosses that scope in the ordinary way.
    const Continuation end{&next, &prefix, prefix.size()};
    const IfHeader header{statement,
                          std::vector<CXCursor>(parts.begin() + static_cast<std::ptrdiff_t>(condition), parts.end()),
                          prefix.empty() ? &next : &end, head->constant};
    if (prefix.empty()) {
        return lower_branch(header, locals, depth);
    }
    Continuation decided;
    decided.branch = &header;
    return lower_statements(Continuation{&decided, &prefix, 0}, locals, depth + 1);
}

// The branches of an `if`. Those of `if constexpr` are selected by a
// constant condition Clang evaluates, and only the selected one runs: in a
// template the other is not even instantiated.
std::optional<Expr> BodyLowering::lower_branch(const IfHeader& header, const Locals& locals, unsigned depth) {
    if (!header.constant) {
        return lower_branch(header.statement, header.parts, *header.exit, locals, depth);
    }
    CXEvalResult evaluated = clang_Cursor_Evaluate(header.parts[0]);
    const bool known = evaluated != nullptr && clang_EvalResult_getKind(evaluated) == CXEval_Int;
    const bool holds = known && clang_EvalResult_getAsLongLong(evaluated) != 0;
    if (evaluated != nullptr) {
        clang_EvalResult_dispose(evaluated);
    }
    if (!known) {
        return reject("the condition of this 'if constexpr' is not a constant Clang evaluates");
    }
    if (holds) {
        return lower_statement(header.parts[1], *header.exit, locals, depth + 1);
    }
    if (header.parts.size() == 3) {
        return lower_statement(header.parts[2], *header.exit, locals, depth + 1);
    }
    return lower_statements(*header.exit, locals, depth + 1);
}

std::optional<Expr> BodyLowering::lower_branch(CXCursor statement, const std::vector<CXCursor>& parts,
                                               const Continuation& next, const Locals& locals, unsigned depth) {
    const Branch when_true = [&](const Locals& state) -> std::optional<Expr> {
        return lower_statement(parts[1], next, state, depth + 1);
    };
    const Branch when_false = [&](const Locals& state) -> std::optional<Expr> {
        return parts.size() == 3 ? lower_statement(parts[2], next, state, depth + 1)
                                 : lower_statements(next, state, depth + 1);
    };
    // A condition `&&` or `||` splits lowers each operand's effects on its
    // route; any other's are lowered before it.
    const Decide decide = [&](const Branch& taken, const Branch& untaken,
                              const Locals& entered) -> std::optional<Expr> {
        const bool routes = splits_routes(parts[0]);
        const std::optional<SideEffects> effects = routes ? SideEffects{} : condition_effects(parts[0], entered);
        if (!effects) {
            return std::nullopt;
        }
        if (effects->events.empty()) {
            return lower_condition(parts[0], taken, untaken, entered, depth, true, routes);
        }
        return lower_effects(*effects, entered, depth, [&](const Locals& state) {
            return lower_condition(parts[0], taken, untaken, state, depth + 1, true);
        });
    };
    std::optional<Expr> result = lower_deciding(parts[0], next, locals, depth, when_true, when_false, decide);
    if (!result)
        return std::nullopt;
    result->location = presumed_location(clang_getCursorLocation(statement));
    return result;
}

} // namespace cppl::clangbridge::detail
