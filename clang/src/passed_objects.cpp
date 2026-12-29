#include "passed_objects.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "bound_members.hpp"
#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/representation.hpp"
#include "default_arguments.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "thrown_objects.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <iterator>
#include <optional>
#include <ranges>
#include <span>
#include <string>
#include <utility>
#include <vector>

// A parameter passed by value whose destruction runs a destructor the program
// provides (SPEC.md CLASS-020). C++ leaves it to the implementation whether
// the parameter is destroyed where the function returns or where the
// full-expression calling it ends ([expr.call]). Only the function can write
// the parameter, and its body is the last code that does, so what its members
// hold where the function ends is what the destructor is handed at either
// point. A verified destructor writes nothing but its own object, so nothing
// that runs between the two can tell them apart either. The function
// therefore owes the destructor's precondition where it returns, and where an
// exception leaves it, as it does for a local its outermost block declares:
// the parameter is scheduled as one, alive from entry (destructions.cpp).
//
// The caller initializes the parameter and destroys nothing. One thing is
// left to it: an argument evaluated after that initialization that ends by an
// exception would destroy the parameter before the function ever ran, where
// nothing shows what the destructor is handed, and C++ leaves the order of
// the initializations open. Every other argument of such a call must
// therefore be shown not to end by an exception.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

namespace {

// VERIFIED-037. Carry a version of the live object alongside the
// pointer's nullness projection. Only a built-in address of a complete
// immutable automatic integer can supply this read through a call.
std::optional<Expr> local_address_argument(CXCursor argument, CXType parameter, CXCursor callee,
                                           const Signature& signature, const Locals& locals) {
    const auto address = strip_parens(argument);
    if (clang_getCursorKind(address) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(address) != CXUnaryOperator_AddrOf)
        return std::nullopt;
    const auto parts = children_of(address);
    if (parts.size() != 1 || clang_getCursorKind(strip_parens(parts.front())) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const auto declaration = clang_getCursorReferenced(strip_parens(parts.front()));
    const auto type = clang_getCanonicalType(clang_getCursorType(declaration));
    const auto pointer = clang_getCanonicalType(parameter);
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(declaration) ||
        clang_Cursor_hasAttrs(declaration) || !clang_isConstQualifiedType(type) ||
        clang_isVolatileQualifiedType(type) || type.kind < CXType_Char_U || type.kind > CXType_LongLong ||
        !clang_equalTypes(type, clang_getPointeeType(pointer)) ||
        !clang_equalTypes(clang_getCanonicalType(clang_getCursorType(address)), pointer) || !signature.verified ||
        writes_unsafely(signature.unsafe_effects, callee))
        return std::nullopt;
    const auto binding = find_binding(locals, declaration);
    if (!binding)
        return std::nullopt;
    const auto& local = locals[*binding];
    if (!local.assigned || local.destroyed || local.referent || local.external || local.captured || local.pointer ||
        !local.path.empty() || !clang_equalCursors(local.declaration, declaration))
        return std::nullopt;
    Expr value;
    value.type = convert_type(parameter);
    value.location = bridge::presumed_location(clang_getCursorLocation(argument));
    value.node = Aggregate{{boolean_literal(false, argument), read_place(locals, *binding, argument)}};
    return value;
}

// Whether `definition` names its parameter `at`.
bool names_parameter(CXCursor definition, std::size_t at) {
    const std::vector<CXCursor> parameters = parameters_of(definition);
    if (at >= parameters.size()) {
        return true;
    }
    struct Search {
        CXCursor parameter = clang_getNullCursor();
        bool found = false;
    };
    Search search{parameters[at]};
    clang_visitChildren(
        definition,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& state = *static_cast<Search*>(data);
            state.found = clang_equalCursors(cursor, state.parameter) == 0 &&
                          clang_equalCursors(clang_getCursorReferenced(cursor), state.parameter) != 0;
            return state.found ? CXChildVisit_Break : CXChildVisit_Recurse;
        },
        &search);
    return search.found;
}

} // namespace

std::optional<Type> array_parameter(CXCursor function, CXCursor parameter, std::size_t offset,
                                    const Selection& selection, std::span<const CXCursor> selected) {
    const CXType canonical = clang_getCanonicalType(clang_getCursorType(parameter));
    if (clang_getArrayElementType(canonical).kind == CXType_Invalid) {
        return std::nullopt;
    }
    // The binder of a Law or a proof stands for a value, an array's too.
    const bool projected = !selection.specification_prefix.empty() &&
                           take(clang_getCursorSpelling(function)).starts_with(selection.specification_prefix);
    if (projected || std::ranges::contains(selection.law_offsets, offset)) {
        return std::nullopt;
    }
    const std::vector<CXCursor> parameters = parameters_of(function);
    const auto found =
        std::ranges::find_if(parameters, [&](CXCursor other) { return clang_equalCursors(other, parameter) != 0; });
    const auto at = static_cast<std::size_t>(std::distance(parameters.begin(), found));
    // Code this unit does not define is checked where it is defined.
    const CXCursor code = clang_getCursorDefinition(function);
    const bool in_code = clang_Cursor_isNull(code) == 0 && names_parameter(code, at);
    const auto stated_of_it = [&](CXCursor probe) {
        return std::ranges::contains(selection.contract_probes,
                                     Selection::ClauseOwner{take(clang_getCursorSpelling(probe)), offset});
    };
    const auto names_it = [&](CXCursor probe) {
        const CXCursor stating = clang_getCursorDefinition(probe);
        return clang_Cursor_isNull(stating) != 0 || names_parameter(stating, at);
    };
    if (!in_code &&
        std::ranges::none_of(selected, [&](CXCursor probe) { return stated_of_it(probe) && names_it(probe); })) {
        return std::nullopt;
    }
    Type refused;
    refused.spelling = take(clang_getTypeSpelling(canonical));
    refused.representation.rejection =
        "a parameter written as an array is a pointer to storage of the caller's, which other names may designate "
        "(C++ [dcl.fct]); write the pointer, and state the capability to reach what it designates in an 'expects' "
        "clause (SPEC.md VERIFIED-036, VERIFIED-038)";
    return refused;
}

bool destroyed_as_passed(CXCursor parameter) {
    const CXType written = clang_getCursorType(parameter);
    // One written as an array is a pointer ([dcl.fct]).
    return clang_getCanonicalType(written).kind == CXType_Record && destroys_program_object(written);
}

std::optional<Expr> passed_object(CXCursor callee, unsigned index, CXCursor argument, const Signature& signature,
                                  const Locals& locals) {
    const std::vector<CXCursor> parameters = parameters_of(callee);
    if (signature.clause || index >= parameters.size()) {
        return std::nullopt;
    }
    // SPEC: VERIFIED-046. Only the literal reaching a by-value pointer
    // parameter through Clang's null pointer conversion has this value.
    // Bind the existing pointer observation (is_null) under a fresh value
    // exactly as for any other value assembled from projections.
    const CXType parameter = clang_getCursorType(parameters[index]);
    if (clang_getCanonicalType(parameter).kind == CXType_Pointer &&
        clang_getCursorKind(strip_parens(argument)) == CXCursor_CXXNullPtrLiteralExpr) {
        Expr value;
        value.type = convert_type(parameter);
        value.location = bridge::presumed_location(clang_getCursorLocation(argument));
        value.node = Aggregate{{boolean_literal(true, argument)}};
        return value;
    }
    if (clang_getCanonicalType(parameter).kind == CXType_Pointer)
        return local_address_argument(argument, parameter, callee, signature, locals);
    if (!destroyed_as_passed(parameters[index])) {
        return std::nullopt;
    }
    // Only a verified function's body shows what the destructor is handed.
    if (signature.verified == nullptr ||
        !std::ranges::contains(*signature.verified, physical_offset(clang_getCanonicalCursor(callee)))) {
        return unsupported_expression(
            argument, default_owner(callee, index) + " is passed by value, and destroying its type '" +
                          take(clang_getTypeSpelling(clang_getCursorType(parameters[index]))) +
                          "' runs a destructor the program provides, which only a verified function shows what it is "
                          "handed (SPEC.md CLASS-020)");
    }
    const CXCursor written = strip_parens(argument);
    if (clang_getCursorKind(written) != CXCursor_CallExpr ||
        clang_getCursorKind(clang_getCursorReferenced(written)) != CXCursor_Constructor) {
        return std::nullopt;
    }
    const std::expected<CXCursor, std::string> operand = aggregates::copied_operand(written, DestructorModel::Scoped);
    if (!operand) {
        return unsupported_expression(argument, operand.error());
    }
    if (bridge::handed_upcast(*operand).has_value()) {
        return unsupported_expression(
            argument,
            "copying '" + take(clang_getTypeSpelling(clang_getCanonicalType(clang_getCursorType(written)))) +
                "' from an object of a class deriving from it is not modeled where the copy's destruction runs "
                "a destructor the program provides (SPEC.md CLASS-020)");
    }
    const CXCursor object = strip_parens(referenced_object(*operand));
    std::optional<Expr> value;
    if (clang_getCursorKind(object) == CXCursor_DeclRefExpr &&
        !bound_object(clang_getCursorReferenced(object)).has_value()) {
        value = aggregates::object_value(object, clang_getCursorReferenced(object), locals, frame_of(signature),
                                         DestructorModel::Scoped);
    } else {
        value = aggregates::member_value(object, locals, frame_of(signature), DestructorModel::Scoped);
    }
    if (!value) {
        return unsupported_expression(
            argument, "copying '" + take(clang_getTypeSpelling(clang_getCanonicalType(clang_getCursorType(written)))) +
                          "' is not modeled from an object this body does not track member by member");
    }
    return value;
}

namespace {

// Whether evaluating `cursor` creates a temporary of a class whose destruction
// runs a destructor the program provides. `passed` where its value initializes
// a parameter, or a part of one, rather than a temporary ([dcl.init.ref],
// [class.temporary]).
bool creates_destroyed_temporary(CXCursor cursor, bool passed, unsigned depth, const Signature* routing) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const CXType type = clang_getCanonicalType(clang_getCursorType(cursor));
    const std::vector<CXCursor> children = children_of(cursor);
    // The exception object outlives this full-expression. Its construction
    // (including allocation failure) is checked on the actual throw route.
    // Exclude only the same proven forms that lower_throw handles there.
    if (routing && kind == CXCursor_CXXThrowExpr && children.size() == 1 &&
        unstated_object(children.front(), &routing->refinements).has_value()) {
        return false;
    }
    const bool destroyed =
        clang_isExpression(kind) != 0 && type.kind == CXType_Record && requires_program_destruction(type);
    const std::optional<CXCursor> inner = bridge::enclosed_operand(cursor);
    const bool wraps =
        inner.has_value() &&
        clang_equalTypes(clang_getUnqualifiedType(type),
                         clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(*inner)))) != 0;
    if (destroyed && !wraps) {
        // An expression that names an existing object creates none.
        const bool names = kind == CXCursor_DeclRefExpr || kind == CXCursor_MemberRefExpr ||
                           kind == CXCursor_CXXThisExpr || kind == CXCursor_ArraySubscriptExpr ||
                           clang_equalCursors(bridge::designated_object(cursor), cursor) == 0;
        if (!names && !passed) {
            return true;
        }
    }
    const CXCursor callee = kind == CXCursor_CallExpr ? clang_getCursorReferenced(cursor) : clang_getNullCursor();
    std::vector<CXCursor> initializing;
    if (clang_Cursor_isNull(callee) == 0) {
        const std::vector<CXCursor> parameters = parameters_of(callee);
        for (unsigned index = 0; index < parameters.size(); ++index) {
            if (clang_getCanonicalType(clang_getCursorType(parameters[index])).kind == CXType_Record) {
                initializing.push_back(call_argument(cursor, callee, index));
            }
        }
    }
    const bool parts = passed && (wraps || kind == CXCursor_InitListExpr || kind == CXCursor_CXXFunctionalCastExpr);
    return std::ranges::any_of(children, [&](CXCursor child) {
        const bool initializes = parts || std::ranges::any_of(initializing, [&](CXCursor argument) {
                                     return clang_equalCursors(argument, child) != 0;
                                 });
        return creates_destroyed_temporary(child, initializes, depth + 1, routing);
    });
}

} // namespace

bool temporaries_destroy_silently(CXCursor statement, const Signature* routing) {
    return !creates_destroyed_temporary(statement, false, 0, routing);
}

bool BodyLowering::scheduled(CXCursor declaration) const {
    return std::ranges::any_of(destructions, [&](const Destruction& known) {
        return clang_equalCursors(known.declaration, declaration) != 0;
    });
}

// Why an object of type `written`, tracked as the value `type` states, is not
// one the destructors `steps` runs can be handed, where it is not: each reads
// its object's members from the places the object is tracked as.
std::optional<std::string> BodyLowering::untracked_receiver(CXType written, const Type& type,
                                                            const std::vector<DestructionStep>& steps) const {
    const CXType canonical = clang_getCanonicalType(written);
    std::vector<std::vector<PlaceStep>> paths;
    const bool empty_record =
        type.kind == TypeKind::Value && type.representation.kind == source::RepresentationKind::Record &&
        type.representation.rejection.empty() && type.representation.components.empty() && type.projections.empty() &&
        bridge::record_fields(canonical).empty() && !bridge::record_has_base(canonical);
    // A class holding reference members only has no place of its own either
    // (bound_members.hpp, SPEC.md CLASS-044).
    const bool binds_only = !bound_members(canonical, refinements).empty();
    if (!empty_record && !binds_only && (!aggregates::structural(type) || !aggregates::leaf_paths(type, {}, paths))) {
        return "has destruction but no tracked receiver representation";
    }
    for (const DestructionStep& step : steps) {
        for (const ReceiverLeaf& leaf : step.embedded) {
            if (!std::ranges::contains(paths, leaf.path)) {
                return "does not contain a destructor's receiver leaf";
            }
        }
    }
    return std::nullopt;
}

// Schedules `parameter` for destruction where the statements of `body`, the
// function's outermost block, are left for good: a parameter outlives every
// local of that block ([basic.scope.param], [stmt.jump]).
std::optional<std::string> BodyLowering::schedule_parameter(CXCursor parameter, const Type& type,
                                                            const std::string& name,
                                                            const std::vector<CXCursor>& body) {
    const CXType written = clang_getCursorType(parameter);
    std::expected<std::vector<DestructionStep>, std::string> steps = destruction_plan(written);
    if (!steps) {
        return std::move(steps.error());
    }
    if (steps->empty()) {
        return "its class is the standard library's, and what its destructor runs of the program's has no summary";
    }
    if (std::optional<std::string> untracked = untracked_receiver(written, type, *steps)) {
        return "it " + *untracked;
    }
    destructions.push_back(Destruction{parameter, std::move(*steps), &body, name});
    return std::nullopt;
}

namespace {

// Whether `list`, an initializer of an array or a class, may already have
// initialized a part whose destruction runs a destructor of the program's when
// it evaluates its element at `index`: C++ initializes the parts in turn and
// destroys those initialized where a later one ends by an exception
// ([dcl.init.list], [except.ctor]). With elided braces an element stands for a
// part no later than its own position, and a part it belongs to is among the
// earlier ones; a designator may name any part.
bool follows_destroyed_part(CXCursor list, const std::vector<CXCursor>& elements, std::size_t index) {
    const CXType type = clang_getCanonicalType(clang_getCursorType(list));
    if (type.kind == CXType_ConstantArray) {
        return index != 0 && destroys_program_object(clang_getArrayElementType(type));
    }
    if (type.kind != CXType_Record) {
        return false;
    }
    std::vector<CXType> parts;
    clang_visitCXXBaseClasses(
        type,
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXType>*>(data)->push_back(clang_getCursorType(base));
            return CXVisit_Continue;
        },
        &parts);
    std::ranges::transform(bridge::record_fields(type), std::back_inserter(parts), clang_getCursorType);
    const bool designated = std::ranges::any_of(elements, [](CXCursor element) {
        const std::vector<CXCursor> children = children_of(element);
        return !children.empty() && clang_getCursorKind(children.front()) == CXCursor_MemberRef;
    });
    const std::size_t earlier = designated ? parts.size() : std::min(index, parts.size());
    return std::ranges::any_of(parts | std::views::take(earlier),
                               [](CXType part) { return destroys_program_object(part); });
}

// The calls of a definition that initialize an object they pass by value, the
// initializers that build one part after another, and what else of each may
// end by an exception.
struct PassingScan {
    const BodyLowering* lowering;
    std::vector<Function::ExposedCall> sites;
};

// The sites of `call` that may end by an exception while the parameter at
// `index` already holds its argument: every other argument's. Those of its own
// argument are the parts of a list it is built from.
void collect_passing(const BodyLowering& lowering, CXCursor call, CXCursor callee, unsigned index,
                     std::vector<Function::ExposedCall>& sites) {
    const std::vector<CXCursor> parameters = parameters_of(callee);
    std::vector<Function::ExposedCall> found;
    for (unsigned other = 0; other < parameters.size(); ++other) {
        const CXCursor evaluated = call_argument(call, callee, other);
        if (other == index || clang_Cursor_isNull(evaluated) != 0) {
            continue;
        }
        if (is_default_argument(evaluated)) {
            if (const auto initializer = default_argument_of(callee, other)) {
                lowering.throwing_sites(*initializer, false, false, found, 0);
            }
            continue;
        }
        lowering.throwing_sites(evaluated, false, false, found, 0);
    }
    for (Function::ExposedCall& site : found) {
        site.initialized = default_owner(callee, index);
        sites.push_back(std::move(site));
    }
}

// The sites of `list` that may end by an exception while a part of the object
// it initializes already stands (SPEC.md CLASS-005).
void collect_building(const BodyLowering& lowering, CXCursor list, std::vector<Function::ExposedCall>& sites) {
    const std::vector<CXCursor> elements = children_of(list);
    std::vector<Function::ExposedCall> found;
    for (std::size_t index = 0; index < elements.size(); ++index) {
        if (follows_destroyed_part(list, elements, index)) {
            lowering.throwing_sites(elements[index], false, false, found, 0);
        }
    }
    for (Function::ExposedCall& site : found) {
        site.initialized = "a part of the '" + take(clang_getTypeSpelling(clang_getCursorType(list))) +
                           "' initialized at " + describe_location(list);
        sites.push_back(std::move(site));
    }
}

} // namespace

// Every site `definition` evaluates that may end by an exception while an
// object whose destruction runs a destructor of the program's has been
// initialized and no lifetime this body models holds it yet: one it passes by
// value to a function that has not begun, or a part of an aggregate still
// being built. Elaboration refuses each one not shown not to throw. No
// exceptional continuation models it, so none is taken back (`uncovered`).
std::vector<Function::ExposedCall> BodyLowering::argument_sites(CXCursor definition) const {
    PassingScan scan{this, {}};
    clang_visitChildren(
        definition,
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& found = *static_cast<PassingScan*>(data);
            const CXCursorKind kind = clang_getCursorKind(cursor);
            if (unsafe_marker_of(cursor, found.lowering->invariant_prefix).has_value() || kind == CXCursor_UnaryExpr ||
                kind == CXCursor_ParmDecl) {
                return CXChildVisit_Continue;
            }
            if (kind == CXCursor_InitListExpr) {
                collect_building(*found.lowering, cursor, found.sites);
                return CXChildVisit_Recurse;
            }
            const CXCursor callee =
                kind == CXCursor_CallExpr ? clang_getCursorReferenced(cursor) : clang_getNullCursor();
            if (clang_Cursor_isNull(callee) != 0) {
                return CXChildVisit_Recurse;
            }
            const std::vector<CXCursor> passed = parameters_of(callee);
            for (unsigned index = 0; index < passed.size(); ++index) {
                if (destroyed_as_passed(passed[index])) {
                    collect_passing(*found.lowering, cursor, callee, index, found.sites);
                }
            }
            return CXChildVisit_Recurse;
        },
        &scan);
    return std::move(scan.sites);
}

} // namespace cppl::clangbridge::detail
