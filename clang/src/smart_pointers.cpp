#include "smart_pointers.hpp"

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "default_arguments.hpp"
#include "implementation_entities.hpp"
#include "library_functions.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "refused_casts.hpp"
#include "sequences.hpp"
#include "types.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

// SPEC: STDOBL-024, STDOBL-025, STDOBL-026. A closed group of local handles
// owns scalar objects. An allocation is identified by its factory, independent
// of the handles that currently refer to it. Only a strong handle keeps it
// alive. No address or implementation detail of a control block is exposed.
namespace cppl::clangbridge::detail {
namespace {

using K = source::RepresentationKind;
using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

CXType element_type(CXType owner) {
    return clang_getCanonicalType(clang_Type_getTemplateArgumentAsType(clang_getCanonicalType(owner), 0));
}

bool null_pointer(CXCursor argument) {
    return clang_getCursorKind(strip_parens(argument)) == CXCursor_CXXNullPtrLiteralExpr;
}

std::optional<CXCursor> handle(CXCursor object, bool allow_parameter = false) {
    object = strip_parens(object);
    if (clang_getCursorKind(object) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const CXCursor declaration = clang_getCursorReferenced(object);
    if (allow_parameter && clang_getCursorKind(declaration) == CXCursor_ParmDecl &&
        smart_pointer_kind(clang_getCursorType(declaration)) == K::UniquePtr)
        return declaration;
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl ||
        smart_pointer_kind(clang_getCursorType(declaration)) == K::None)
        return std::nullopt;
    return declaration;
}

struct Member {
    CXCursor receiver;
    CXCursor method;
    std::string name;
    std::vector<CXCursor> arguments;
};

std::optional<Member> member(CXCursor cursor) {
    cursor = strip_parens(cursor);
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr)
        return std::nullopt;
    const auto method = clang_getCursorReferenced(cursor);
    const auto kind = clang_getCursorKind(method);
    if ((kind != CXCursor_CXXMethod && kind != CXCursor_ConversionFunction) || !library_entity(method))
        return std::nullopt;
    const auto children = children_of(cursor);
    const int arity = clang_Cursor_getNumArguments(cursor);
    if (children.empty() || arity < 0)
        return std::nullopt;
    unsigned first = 0;
    std::optional<CXCursor> receiver;
    if (clang_getCursorKind(children.front()) == CXCursor_MemberRefExpr &&
        clang_equalCursors(clang_getCursorReferenced(children.front()), method) != 0) {
        const auto parts = children_of(children.front());
        if (parts.size() == 1)
            receiver = handle(parts.front(), true);
    } else if (arity > 0) {
        receiver = handle(clang_Cursor_getArgument(cursor, 0), true);
        first = 1;
    }
    if (!receiver)
        return std::nullopt;
    Member call{*receiver, method, take(clang_getCursorSpelling(method)), {}};
    for (unsigned index = first; index < static_cast<unsigned>(arity); ++index)
        call.arguments.push_back(clang_Cursor_getArgument(cursor, index));
    return call;
}

bool observes(const Member& call) {
    return call.arguments.empty() && (call.name == "operator bool" || call.name == "operator*" ||
                                      call.name == "use_count" || call.name == "unique" || call.name == "expired");
}

struct NullTest {
    CXCursor declaration;
    bool equality;
};

// Only a comparison to nullptr observes get(). No pointer value, borrow,
// control block identity or permission to dereference it leaves the call.
std::optional<NullTest> null_test(CXCursor cursor) {
    std::array operands{clang_getNullCursor(), clang_getNullCursor()};
    bool equality = false;
    const bool raw = clang_getCursorKind(cursor) == CXCursor_BinaryOperator;
    if (raw) {
        const auto operation = clang_getCursorBinaryOperatorKind(cursor);
        if (operation != CXBinaryOperator_EQ && operation != CXBinaryOperator_NE)
            return std::nullopt;
        const auto parts = children_of(cursor);
        if (parts.size() != 2)
            return std::nullopt;
        operands[0] = parts.front();
        operands[1] = parts.back();
        equality = operation == CXBinaryOperator_EQ;
    } else {
        if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 2)
            return std::nullopt;
        const auto callee = clang_getCursorReferenced(cursor);
        const auto name = take(clang_getCursorSpelling(callee));
        if ((name != "operator==" && name != "operator!=") || clang_getCursorKind(callee) != CXCursor_FunctionDecl ||
            !library_entity(callee) || !in_std(clang_getCanonicalCursor(callee)))
            return std::nullopt;
        operands[0] = clang_Cursor_getArgument(cursor, 0);
        operands[1] = clang_Cursor_getArgument(cursor, 1);
        equality = name == "operator==";
    }
    if (!null_pointer(operands[0]) && !null_pointer(operands[1]))
        return std::nullopt;
    const auto object = operands[null_pointer(operands[0]) ? 1 : 0];
    if (raw) {
        const auto get = member(object);
        if (get && get->name == "get" && get->arguments.empty())
            return NullTest{get->receiver, equality};
    } else if (const auto owner = handle(object)) {
        return NullTest{*owner, equality};
    }
    return std::nullopt;
}

bool factory(CXCursor call, K kind) {
    const auto function = clang_getCursorReferenced(call);
    if (clang_getCursorKind(call) != CXCursor_CallExpr || clang_getCursorKind(function) != CXCursor_FunctionDecl ||
        !library_entity(function))
        return false;
    const auto primary = clang_getSpecializedCursorTemplate(function);
    if (clang_getCursorKind(primary) != CXCursor_FunctionTemplate || !in_std(clang_getCanonicalCursor(primary)))
        return false;
    const auto name = take(clang_getCursorSpelling(primary));
    return (kind == K::UniquePtr && name == "make_unique") || (kind == K::SharedPtr && name == "make_shared");
}

// No callbacks, escaping borrows, handlers, loops, nested handle lifetimes or
// joins of two different owner sets. Scalar expressions still undergo normal
// lowering, including all arithmetic and definedness obligations.
bool scalar_tree(CXCursor cursor, unsigned depth, bool observing = false) {
    if (depth > kMaxExpressionDepth)
        return false;
    if (observing) {
        // Keep the entry payload stable through the last observation.
        // A write might reach it even through another expression.
        const auto kind = clang_getCursorKind(cursor);
        if (kind == CXCursor_CompoundAssignOperator)
            return false;
        if (kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign)
            return false;
        if (kind == CXCursor_UnaryOperator) {
            const auto operation = clang_getCursorUnaryOperatorKind(cursor);
            if (operation == CXUnaryOperator_PostInc || operation == CXUnaryOperator_PostDec ||
                operation == CXUnaryOperator_PreInc || operation == CXUnaryOperator_PreDec)
                return false;
        }
    } else if (null_test(cursor))
        return true;
    if (clang_getCursorKind(cursor) == CXCursor_UnaryOperator &&
        clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_AddrOf)
        return false;
    switch (clang_getCursorKind(cursor)) {
        case CXCursor_CallExpr: {
            const auto operation = member(cursor);
            return operation && observes(*operation);
        }
        case CXCursor_DeclRefExpr:
            return !handle(cursor, observing).has_value();
        case CXCursor_IntegerLiteral:
        case CXCursor_FloatingLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
            return true;
        case CXCursor_ParenExpr:
        case CXCursor_UnexposedExpr:
        case CXCursor_UnaryOperator:
        case CXCursor_BinaryOperator:
        case CXCursor_CompoundAssignOperator:
        case CXCursor_ConditionalOperator:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_InitListExpr:
        case CXCursor_ReturnStmt:
        case CXCursor_IfStmt:
        case CXCursor_CompoundStmt:
        case CXCursor_NullStmt:
            return std::ranges::all_of(children_of(cursor), [depth, observing](CXCursor child) {
                return scalar_tree(child, depth + 1, observing);
            });
        default:
            return false;
    }
}

// SPEC: MEM-004, MEM-005. A cast can designate the source handle.
// Only the selected overload below determines whether it is consumed.
std::optional<CXCursor> owner_operand(CXCursor argument) {
    if (const auto cast = named_reference_source(strip_parens(argument)))
        return cast;
    return moved_operand_of(argument);
}

bool source_handle(CXCursor argument) {
    return handle(owner_operand(argument).value_or(argument)).has_value();
}

bool owner_initializer(CXCursor written, K kind) {
    const CXCursor init = strip_parens(written);
    if (clang_getCursorKind(init) != CXCursor_CallExpr)
        return false;
    const int count = clang_Cursor_getNumArguments(init);
    if (count < 0 || count > 1)
        return false;
    if (factory(init, kind))
        return count == 0 || scalar_tree(clang_Cursor_getArgument(init, 0), 0);
    if (const auto call = member(init))
        return kind == K::SharedPtr && call->name == "lock" && call->arguments.empty();
    const auto constructor = clang_getCursorReferenced(init);
    if (clang_getCursorKind(constructor) != CXCursor_Constructor || !library_entity(constructor))
        return false;
    if (count == 0)
        return true;
    const auto argument = clang_Cursor_getArgument(init, 0);
    return null_pointer(argument) || source_handle(argument);
}

bool changes_owner(const Member& call) {
    if (call.name == "release")
        return call.arguments.empty();
    if (call.name == "reset")
        return call.arguments.empty() || (call.arguments.size() == 1 && (is_default_argument(call.arguments.front()) ||
                                                                         null_pointer(call.arguments.front())));
    if (call.arguments.size() != 1)
        return false;
    const CXCursor argument = call.arguments.front();
    return (call.name == "swap" && handle(argument).has_value()) ||
           (call.name == "operator=" && (null_pointer(argument) || source_handle(argument)));
}

template <class State>
std::conditional_t<std::is_const_v<State>, const Local::Owner*, Local::Owner*> find_owner(State& locals,
                                                                                          CXCursor declaration) {
    for (auto& local : locals) {
        auto& owner = local.owner;
        if (owner && clang_equalCursors(owner->handle, declaration) != 0)
            return &*owner;
    }
    return nullptr;
}

std::int64_t strong_count(const Locals& locals, const Local::Owner& owner) {
    if (!owner.allocation)
        return 0;
    return std::ranges::count_if(locals, [&](const Local& other) {
        return other.owner && other.owner->family == K::SharedPtr && other.owner->allocation == owner.allocation;
    });
}

// A move is determined by the selected overload. In particular construction
// of a weak_ptr from std::move(shared) can bind a const shared_ptr&.
bool transfer(Local::Owner& target, CXCursor method, CXCursor argument, Locals& locals) {
    const auto moved = owner_operand(argument);
    const auto declaration = handle(moved.value_or(argument));
    auto* source_owner = declaration ? find_owner(locals, *declaration) : nullptr;
    if (!source_owner || clang_Cursor_getNumArguments(method) != 1)
        return false;
    auto& from = *source_owner;
    if (clang_equalTypes(element_type(clang_getCursorType(from.handle)),
                         element_type(clang_getCursorType(target.handle))) == 0)
        return false;
    const auto parameter = clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(method, 0)));
    const bool consumes = parameter.kind == CXType_RValueReference;
    const bool observes_shared = target.family == K::WeakPtr && from.family == K::SharedPtr && !consumes;
    const bool takes_unique = target.family == K::SharedPtr && from.family == K::UniquePtr && consumes;
    const bool acquires_shared =
        target.family == K::SharedPtr && from.family == K::WeakPtr && !consumes && strong_count(locals, from) > 0;
    if ((!consumes && parameter.kind != CXType_LValueReference) || (consumes && !moved) ||
        (target.family != from.family && !observes_shared && !takes_unique && !acquires_shared) ||
        (target.family == K::UniquePtr && !consumes) || (&target == &from && consumes))
        return false;
    target.allocation = from.allocation;
    if (consumes)
        from.allocation.reset();
    return true;
}

} // namespace

source::RepresentationKind smart_pointer_kind(CXType type) {
    const auto object = clang_getCanonicalType(type);
    if (object.kind != CXType_Record || clang_isVolatileQualifiedType(object) != 0)
        return K::None;
    if (!is_standard_template(object, "unique_ptr") && !is_standard_template(object, "shared_ptr") &&
        !is_standard_template(object, "weak_ptr"))
        return K::None;
    const auto element = element_type(object);
    if (element.kind == CXType_Invalid || clang_isVolatileQualifiedType(element) != 0 ||
        clang_isConstQualifiedType(element) != 0 || element.kind == CXType_Enum || !scalar_type(convert_type(element)))
        return K::None;
    if (is_standard_template(object, "unique_ptr") && clang_Type_getNumTemplateArguments(object) == 2) {
        const auto deleter = clang_getCanonicalType(clang_Type_getTemplateArgumentAsType(object, 1));
        if (is_standard_template(deleter, "default_delete") && clang_equalTypes(element, element_type(deleter)) != 0)
            return K::UniquePtr;
    }
    if (is_standard_template(object, "shared_ptr"))
        return K::SharedPtr;
    return is_standard_template(object, "weak_ptr") ? K::WeakPtr : K::None;
}

// STDOBL-024. A scalar owner contributes a presence flag and a payload
// whose value is observable only on the inhabited path. The identity
// includes the standard specialization selected by Clang.
std::optional<Type> owner_parameter(CXType written) {
    if (smart_pointer_kind(written) != K::UniquePtr)
        return std::nullopt;
    const auto type = clang_getCanonicalType(written);
    const auto usr = take(clang_getCursorUSR(clang_getTypeDeclaration(type)));
    if (usr.empty())
        return std::nullopt;
    Type result;
    result.kind = TypeKind::Value;
    result.spelling = take(clang_getTypeSpelling(type));
    result.representation.kind = K::UniquePtr;
    result.representation.name = result.spelling;
    result.representation.identity = "owner:" + usr;
    Type present;
    present.kind = TypeKind::Bool;
    present.spelling = "bool";
    result.projections = {std::move(present), convert_type(element_type(type))};
    return result;
}

bool owner_observations_only(CXCursor body) {
    return clang_getCursorKind(body) == CXCursor_CompoundStmt && scalar_tree(body, 0, true);
}

bool closed_owner_body(CXCursor body) {
    if (clang_getCursorKind(body) != CXCursor_CompoundStmt)
        return false;
    bool found = false;
    for (const CXCursor statement : children_of(body)) {
        if (clang_getCursorKind(statement) == CXCursor_DeclStmt) {
            for (const auto declaration : children_of(statement)) {
                if (clang_getCursorKind(declaration) != CXCursor_VarDecl ||
                    clang_getCursorTLSKind(declaration) != CXTLS_None)
                    return false;
                const auto storage = clang_Cursor_getStorageClass(declaration);
                if (storage != CX_SC_None && storage != CX_SC_Auto)
                    return false;
                const auto type = clang_getCursorType(declaration);
                const auto init = clang_Cursor_getVarDeclInitializer(declaration);
                const K kind = smart_pointer_kind(type);
                if (kind != K::None) {
                    if (!owner_initializer(init, kind))
                        return false;
                    found = true;
                } else if (clang_getCanonicalType(type).kind == CXType_LValueReference ||
                           clang_getCanonicalType(type).kind == CXType_RValueReference ||
                           !scalar_type(convert_type(type)) || !scalar_tree(init, 0)) {
                    return false;
                }
            }
        } else if (const auto call = member(statement); call && changes_owner(*call)) {
            continue;
        } else if (!scalar_tree(statement, 0)) {
            return false;
        }
    }
    return found;
}

std::optional<Expr> BodyLowering::lower_owner(CXCursor declaration, const Locals& locals, const Branch& rest) {
    const auto written = clang_getCursorType(declaration);
    const auto family = smart_pointer_kind(written);
    const auto init = strip_parens(clang_Cursor_getVarDeclInitializer(declaration));
    const auto name = take(clang_getCursorSpelling(declaration));
    if (!closed_owners)
        return reject("ownership of '" + name + "' is not confined to the verified body");
    const auto element = sequence_element(
        declaration, written.kind == CXType_Auto ? clang_getCanonicalType(written) : written, refinements);
    if (!element || !element->refinements.empty() || !owner_initializer(init, family) ||
        clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(written)),
                         clang_getUnqualifiedType(clang_getCanonicalType(clang_getCursorType(init)))) == 0)
        return reject("the initial ownership or scalar element type of '" + name + "' is not modeled");

    Locals state = locals;
    Local::Owner owner{declaration, family, std::nullopt};
    const int count = clang_Cursor_getNumArguments(init);
    // A non-allocating handle has no path to this private placeholder.
    // Dereferencing any handle always follows its allocation index.
    Expr value = scalar_constant(*element, 0, init);
    if (factory(init, family)) {
        owner.allocation = state.size();
        if (count == 1) {
            const auto argument = clang_Cursor_getArgument(init, 0);
            std::vector<std::size_t> invalidated;
            auto given = evaluate(argument, state, invalidated);
            if (!given)
                return std::nullopt;
            if (!invalidated.empty() || !bridge::same_modeled_value(*element, given->type))
                return reject("the argument allocating '" + name + "' must supply its scalar type without effects");
            value = std::move(*given);
            owner.allocation = state.size();
        }
    } else if (const auto call = member(init)) {
        const auto* weak = find_owner(state, call->receiver);
        if (!weak || weak->family != K::WeakPtr)
            return reject("lock() requires a tracked weak observer");
        if (strong_count(state, *weak) > 0)
            owner.allocation = weak->allocation;
    } else if (count == 1) {
        const auto argument = clang_Cursor_getArgument(init, 0);
        if (!null_pointer(argument) && !transfer(owner, clang_getCursorReferenced(init), argument, state))
            return reject("the ownership transfer initializing '" + name + "' is not modeled");
    }

    library_models.insert(family);
    const auto version = next_version++;
    state.push_back(Local{.declaration = init,
                          .version = version,
                          .type = *element,
                          .owner = owner,
                          .spelling = "allocation of " + name});
    auto body = rest(state);
    if (!body)
        return std::nullopt;
    return bind(version, bridge::place_of(state, state.size() - 1), std::move(value), std::move(*body), declaration,
                *element);
}

std::optional<std::expected<std::size_t, std::string>> owner_place(CXCursor cursor, const Locals& locals) {
    const auto call = member(cursor);
    if (!call || call->name != "operator*" || !call->arguments.empty())
        return std::nullopt;
    if (const auto* owner = find_owner(locals, call->receiver)) {
        if (owner->allocation && *owner->allocation < locals.size() &&
            (owner->family == K::UniquePtr || (owner->family == K::SharedPtr && strong_count(locals, *owner) > 0)))
            return *owner->allocation;
    }
    return std::unexpected("dereferencing '" + take(clang_getCursorSpelling(call->receiver)) +
                           "' requires a live owned object (SPEC.md STDOBL-024, STDOBL-025)");
}

std::optional<Expr> owner_null_test(CXCursor cursor, const Locals& locals) {
    if (locals.empty() ||
        (clang_getCursorKind(cursor) != CXCursor_BinaryOperator && clang_getCursorKind(cursor) != CXCursor_CallExpr))
        return std::nullopt;
    if (std::ranges::none_of(locals, [](const Local& local) { return local.owner.has_value(); }))
        return std::nullopt;
    const auto test = null_test(cursor);
    if (!test)
        return std::nullopt;
    const auto* owner = find_owner(locals, test->declaration);
    if (!owner || owner->family == K::WeakPtr)
        return unsupported_expression(cursor, "the smart pointer has no tracked nullness");
    const bool empty = !owner->allocation;
    return scalar_constant(convert_type(clang_getCursorType(cursor)), empty == test->equality ? 1 : 0, cursor);
}

std::optional<Expr> owner_observation(CXCursor cursor, const Locals& locals) {
    if (locals.empty() && locals.readable_owners.empty())
        return std::nullopt;
    const auto call = member(cursor);
    if (!call || !observes(*call))
        return std::nullopt;
    if (clang_getCursorKind(call->receiver) == CXCursor_ParmDecl) {
        const auto slot = std::ranges::find_if(
            locals.readable_owners, [&](const auto& bound) { return clang_equalCursors(call->receiver, bound.first); });
        auto type = owner_parameter(clang_getCursorType(call->receiver));
        if (slot == locals.readable_owners.end() || locals.revoked || !type)
            return unsupported_expression(cursor, "the owner has no live readable grant (STDOBL-024)");
        Expr parameter;
        parameter.location = bridge::presumed_location(clang_getCursorLocation(cursor));
        parameter.type = std::move(*type);
        parameter.node = ParameterRef{slot->second, take(clang_getCursorSpelling(call->receiver))};
        Expr present;
        present.location = parameter.location;
        present.type = parameter.type.projections.front();
        present.node = Projection{0, {parameter}};
        if (call->name == "operator bool" && clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_Bool)
            return present;
        if (call->name != "operator*" ||
            !bridge::same_modeled_value(convert_type(clang_getCursorType(cursor)), parameter.type.projections.back()))
            return unsupported_expression(cursor, "the selected operation is not a scalar owner read (STDOBL-024)");
        Expr payload;
        payload.location = parameter.location;
        payload.type = parameter.type.projections.back();
        payload.node = Projection{1, {std::move(parameter)}};
        Expr checked;
        checked.location = payload.location;
        checked.type = payload.type;
        checked.node = InitializedRead{{std::move(present), std::move(payload)}};
        return checked;
    }
    const auto* found = find_owner(locals, call->receiver);
    if (!found)
        return unsupported_expression(cursor, "the smart pointer does not belong to a closed local group");
    const auto& owner = *found;
    const Type result = convert_type(clang_getCursorType(cursor));
    if (call->name == "use_count" && result.kind == TypeKind::Int)
        return scalar_constant(result, strong_count(locals, owner), cursor);
    if (call->name == "unique" && result.kind == TypeKind::Bool && owner.family == K::SharedPtr)
        return scalar_constant(result, strong_count(locals, owner) == 1 ? 1 : 0, cursor);
    if (call->name == "expired" && result.kind == TypeKind::Bool && owner.family == K::WeakPtr)
        return scalar_constant(result, strong_count(locals, owner) == 0 ? 1 : 0, cursor);
    if (call->name == "operator bool" && result.kind == TypeKind::Bool && owner.family != K::WeakPtr)
        return scalar_constant(result, owner.allocation ? 1 : 0, cursor);
    if (const auto place = owner_place(cursor, locals)) {
        if (!*place)
            return unsupported_expression(cursor, place->error());
        return bridge::read_place(locals, **place, cursor);
    }
    return unsupported_expression(cursor, "unmodeled smart pointer observation");
}

bool owner_statement(CXCursor cursor, Locals& locals, std::string& refusal) {
    const auto call = member(cursor);
    if (!call || !changes_owner(*call))
        return false;
    auto* found = find_owner(locals, call->receiver);
    if (!found) {
        refusal = "the smart pointer being changed is not a tracked local";
        return true;
    }
    auto& owner = *found;
    if (call->name == "reset" || call->name == "release" || null_pointer(call->arguments.front())) {
        // A discarded release relinquishes all modeled access. It does not
        // assert deallocation or establish a capability on a raw pointer.
        owner.allocation.reset();
    } else if (call->name == "swap") {
        const auto declaration = handle(call->arguments.front());
        auto* other = declaration ? find_owner(locals, *declaration) : nullptr;
        if (!other || other->family != owner.family)
            refusal = "swap requires two tracked handles of the same kind";
        else
            std::swap(owner.allocation, other->allocation);
    } else if (!transfer(owner, call->method, call->arguments.front(), locals)) {
        refusal = "the selected assignment does not establish a modeled ownership transfer";
    }
    return true;
}

} // namespace cppl::clangbridge::detail
