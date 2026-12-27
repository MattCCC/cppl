#include "aggregate_values.hpp"

#include "access.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "signature.hpp"
#include "sum_types.hpp"
#include "types.hpp"
#include "union_members.hpp"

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

// Reading a struct value whole, and deciding which copies of one are the value
// they copy (TRUST.md TCB-AGGREGATE-001, TCB-AGGREGATE-002).
namespace cppl::clangbridge::detail::aggregates {

using bridge::children_of;
using bridge::decomposed_bases;
using bridge::designated_object;
using bridge::passing_of;
using bridge::presumed_location;
using bridge::record_fields;
using bridge::record_has_base;
using bridge::record_methods;
using bridge::resolve_access;
using bridge::same_modeled_value;
using bridge::same_term;
using bridge::strip_parens;
using bridge::take;
using bridge::unsupported_expression;

bool tracked_inside(const Locals& locals, CXCursor declaration, const std::vector<PlaceStep>& prefix) {
    return std::ranges::any_of(locals, [&](const Local& entry) {
        return !entry.is_deref() && !entry.binder.has_value() &&
               clang_equalCursors(entry.declaration, declaration) != 0 && entry.path.size() > prefix.size() &&
               std::equal(prefix.begin(), prefix.end(), entry.path.begin());
    });
}

PlaceStep component_step(const Type& type, std::size_t member) {
    return PlaceStep{source::has_fields(type.representation.kind) ? PlaceStep::Kind::Field : PlaceStep::Kind::Element,
                     static_cast<std::uint32_t>(member)};
}

std::optional<BoundStorage> bound_storage(const Locals& locals, CXCursor declaration,
                                          const std::vector<PlaceStep>& path) {
    const auto entry = std::ranges::find_if(locals, [&](const Local& candidate) {
        return candidate.referent.has_value() && !candidate.path.empty() &&
               clang_equalCursors(candidate.declaration, declaration) != 0;
    });
    if (entry == locals.end()) {
        return std::nullopt;
    }
    const auto referent = entry->referent.value_or(locals.size());
    if (referent >= locals.size()) {
        return std::nullopt;
    }
    // The leaf it names stands as deep inside the object as the entry's path
    // says, so what stands before that is where the object lies.
    const Local& leaf = locals[referent];
    if (leaf.path.size() < entry->path.size()) {
        return std::nullopt;
    }
    BoundStorage storage{leaf.declaration,
                         {leaf.path.begin(), leaf.path.end() - static_cast<std::ptrdiff_t>(entry->path.size())}};
    storage.path.insert(storage.path.end(), path.begin(), path.end());
    return storage;
}

std::string component_spelling(const std::string& whole, const Type& type, std::size_t member) {
    const std::string& name = type.representation.components[member].name;
    if (type.representation.kind == source::RepresentationKind::Tuple) {
        return "std::get<" + name + ">(" + whole + ")";
    }
    return source::has_fields(type.representation.kind) ? whole + "." + name : whole + "[" + name + "]";
}

namespace {

// Why a value of `whole` cannot be assembled where its member `member` is not
// one of the places this body tracks.
std::string untracked_member(const std::string& member, const std::string& whole) {
    return "'" + member + "' is not tracked where '" + whole + "' is read, so '" + whole +
           "' is not one value this body can state";
}

// The value the object `declaration` designates at `path` holds where `at`
// stands, assembled from the places this body tracks it as: one operand per
// component, in component order, each a leaf's current version or, for a member
// that is itself a record or an array, its own assembly (TRUST.md
// TCB-AGGREGATE-001). A leaf of a by-value parameter this body does not track is
// one it never writes, so it holds the parameter's member as passed. Any other
// leaf must be tracked here, and one that is not is named rather than left out:
// a member left out would be one nothing states while the value still claims to
// be the object's.
//
// The steps of `path` that select at a term select at `terms`, and the leaves
// are the places formed there.
Expr assemble_object(const Locals& locals, const Frame& frame, CXCursor declaration, const std::vector<PlaceStep>& path,
                     const std::vector<Expr>& terms, const Type& type, const std::string& spelling, CXCursor at,
                     unsigned depth = 0) {
    if (const std::optional<BoundStorage> storage = bound_storage(locals, declaration, path); storage && depth == 0) {
        return assemble_object(locals, frame, storage->declaration, storage->path, terms, type, spelling, at, 1);
    }
    if (!structural(type) || path.size() >= kMaxPlaceDepth || depth > kMaxPlaceDepth) {
        return unsupported_expression(at, "'" + spelling + "' has type '" + type.spelling +
                                              "', which this body does not track member by member");
    }
    const std::optional<std::uint32_t> parameter =
        passing_of(clang_getCursorType(declaration)) == source::ParameterPassing::Value ? frame.position_of(declaration)
                                                                                        : std::nullopt;
    Aggregate assembled;
    for (std::size_t member = 0; member < type.representation.components.size(); ++member) {
        std::vector<PlaceStep> reached = path;
        reached.push_back(component_step(type, member));
        const std::string written = component_spelling(spelling, type, member);
        const Type& member_type = type.projections[member];
        if (nests(member_type)) {
            Expr nested =
                assemble_object(locals, frame, declaration, reached, terms, member_type, written, at, depth + 1);
            if (std::holds_alternative<Unsupported>(nested.node)) {
                return nested;
            }
            assembled.operands.push_back(std::move(nested));
            continue;
        }
        const std::optional<std::size_t> binding = find_binding(locals, declaration, reached, &terms);
        if (!binding.has_value() && parameter.has_value()) {
            Expr passed;
            passed.type = convert_type(clang_getCursorType(declaration));
            passed.location = presumed_location(clang_getCursorLocation(at));
            passed.node = ParameterRef{*parameter, bridge::parameter_spelling(declaration)};
            std::optional<Expr> projected = member_at(std::move(passed), reached);
            if (!projected.has_value() || !same_modeled_value(member_type, projected->type)) {
                return unsupported_expression(at, "'" + written + "' is not a member of parameter '" +
                                                      take(clang_getCursorSpelling(declaration)) +
                                                      "' this implementation can state");
            }
            assembled.operands.push_back(std::move(*projected));
            continue;
        }
        if (!binding.has_value() || locals[*binding].referent.has_value() || locals[*binding].binder.has_value() ||
            !same_modeled_value(member_type, locals[*binding].type)) {
            return unsupported_expression(at, untracked_member(written, spelling));
        }
        if (std::optional<std::string> stale = stale_borrow(locals, *binding)) {
            return unsupported_expression(at, std::move(*stale));
        }
        assembled.operands.push_back(read_place(locals, *binding, at));
    }
    Expr expr;
    expr.type = type;
    expr.location = presumed_location(clang_getCursorLocation(at));
    expr.node = std::move(assembled);
    return expr;
}

// Whether `cursor` constructs an object by calling one of its class's
// constructors: a copy, a move, a temporary formed with parentheses, a
// conversion. Clang reports every such construction as a call of the
// constructor.
bool constructs(CXCursor cursor) {
    return clang_getCursorKind(cursor) == CXCursor_CallExpr &&
           clang_getCursorKind(clang_getCursorReferenced(cursor)) == CXCursor_Constructor;
}

} // namespace

std::optional<std::uint32_t> Frame::position_of(CXCursor declaration) const {
    if (parameters == nullptr) {
        return std::nullopt;
    }
    for (std::size_t index = 0; index < parameters->size(); ++index) {
        if (clang_equalCursors((*parameters)[index], declaration) != 0) {
            return leaves + static_cast<std::uint32_t>(index);
        }
    }
    return std::nullopt;
}

std::vector<Expr> Frame::terms_of(const ResolvedAccess& access, const Locals& locals) const {
    return signature == nullptr ? std::vector<Expr>{} : bridge::index_terms(access, *signature, locals);
}

std::string braced_value_refusal(const Type& type) {
    const std::string list = "a braced list of '" + type.spelling + "' ";
    if (!type.representation.rejection.empty()) {
        return list + "forms an object of a type not modeled here: " + type.representation.rejection;
    }
    if (!structural(type)) {
        return list + "forms an object of a type that is not modeled";
    }
    return list +
           "is a value only where it initializes a local, is returned, is assigned, or is passed for a parameter "
           "taken by value or by const reference of a call evaluated wherever its statement is";
}

// Only such a value is assembled from its members, and only such a value's copy
// is read as the value it copies (TRUST.md TCB-AGGREGATE-001).
bool structural(const Type& type) {
    using K = source::RepresentationKind;
    return type.kind == TypeKind::Value &&
           (source::has_fields(type.representation.kind) || type.representation.kind == K::Array ||
            type.representation.kind == K::StdArray) &&
           type.representation.rejection.empty() &&
           (!type.representation.components.empty() || type.representation.kind == K::StdArray) &&
           type.projections.size() == type.representation.components.size();
}

bool held_whole(const Type& type) {
    return type.kind == TypeKind::Value && source::is_sum(type.representation.kind) && modeled_payload(type);
}

bool nests(const Type& type) {
    return type.kind == TypeKind::Value && !held_whole(type);
}

// These are the places a body tracks such an object as (SPEC.md 12.10).
bool leaf_paths(const Type& type, const std::vector<PlaceStep>& prefix, std::vector<std::vector<PlaceStep>>& paths) {
    if (!structural(type) || prefix.size() >= kMaxPlaceDepth) {
        return false;
    }
    for (std::size_t member = 0; member < type.projections.size(); ++member) {
        if (paths.size() >= kMaxTrackedLeaves) {
            return false;
        }
        std::vector<PlaceStep> reached = prefix;
        reached.push_back(component_step(type, member));
        const Type& member_type = type.projections[member];
        if (nests(member_type)) {
            if (!leaf_paths(member_type, reached, paths)) {
                return false;
            }
            continue;
        }
        if (member_type.kind == TypeKind::Unsupported) {
            return false;
        }
        paths.push_back(std::move(reached));
    }
    return true;
}

bool repeatable(const Expr& value) {
    if (const auto* choice = std::get_if<Conditional>(&value.node)) {
        return choice->operands.size() == 3 && same_term(choice->operands[0], choice->operands[0]) &&
               repeatable(choice->operands[1]) && repeatable(choice->operands[2]);
    }
    if (const auto* assembled = std::get_if<Aggregate>(&value.node)) {
        return std::ranges::all_of(assembled->operands, repeatable);
    }
    // Two calls spelled alike are two evaluations, so no call is one term with
    // itself.
    return same_term(value, value);
}

std::optional<Expr> member_at(Expr whole, const std::vector<PlaceStep>& path) {
    if (!path.empty() && std::holds_alternative<Conditional>(whole.node) && repeatable(whole)) {
        auto& choice = std::get<Conditional>(whole.node);
        std::optional<Expr> chosen = member_at(std::move(choice.operands[1]), path);
        std::optional<Expr> other = member_at(std::move(choice.operands[2]), path);
        if (!chosen || !other || !same_modeled_value(chosen->type, other->type)) {
            return std::nullopt;
        }
        Expr member;
        member.type = chosen->type;
        member.location = whole.location;
        Conditional members;
        members.operands.push_back(std::move(choice.operands[0]));
        members.operands.push_back(std::move(*chosen));
        members.operands.push_back(std::move(*other));
        member.node = std::move(members);
        return member;
    }
    for (const PlaceStep& step : path) {
        if (step.kind == PlaceStep::Kind::SymbolicElement) {
            return std::nullopt;
        }
        if (auto* assembled = std::get_if<Aggregate>(&whole.node)) {
            if (step.index >= assembled->operands.size()) {
                return std::nullopt;
            }
            Expr operand = std::move(assembled->operands[step.index]);
            whole = std::move(operand);
            continue;
        }
        if (step.index >= whole.type.projections.size() || !whole.type.representation.rejection.empty()) {
            return std::nullopt;
        }
        Expr component;
        component.type = whole.type.projections[step.index];
        component.location = whole.location;
        component.node = Projection{step.index, {std::move(whole)}};
        whole = std::move(component);
    }
    return whole;
}

Expr object_at(const Locals& locals, const Frame& frame, CXCursor declaration, const std::vector<PlaceStep>& path,
               const Type& type, CXCursor at, const std::vector<Expr>& terms) {
    return assemble_object(locals, frame, declaration, path, terms, type, spelled_access(declaration, path), at);
}

// Its name, then each member or element the path selects, `[?]` for one selected
// at a term; storage rooted in the implicit object is spelled through `this`.
std::string spelled_access(CXCursor declaration, const std::vector<PlaceStep>& path) {
    const CXCursorKind kind = clang_getCursorKind(declaration);
    const bool receiver = kind == CXCursor_StructDecl || kind == CXCursor_ClassDecl;
    std::string text = receiver ? (path.empty() ? "*this" : "this") : take(clang_getCursorSpelling(declaration));
    Type current = convert_type(clang_getCursorType(declaration), 0, ReferenceModel::Referent);
    for (const PlaceStep& step : path) {
        const bool at_term = step.kind == PlaceStep::Kind::SymbolicElement;
        const std::size_t component = at_term ? 0 : step.index;
        const auto& components = current.representation.components;
        if (component >= components.size() || component >= current.projections.size()) {
            return at_term ? text + "[?]" : text;
        }
        const bool through_this = receiver && text == "this";
        if (at_term) {
            text += "[?]";
        } else if (through_this && source::has_fields(current.representation.kind)) {
            text += "->" + components[component].name;
        } else {
            text = component_spelling(text, current, component);
        }
        Type next = current.projections[component];
        current = std::move(next);
    }
    return text;
}

// An aggregate local, or a by-value aggregate parameter the body writes, is read
// as the value its leaves hold here, not as the one it was declared or passed
// with.
std::optional<Expr> object_value(CXCursor cursor, CXCursor declaration, const Locals& locals, const Frame& frame,
                                 DestructorModel destructors) {
    const Type whole = convert_type(clang_getCursorType(cursor), 0, ReferenceModel::Opaque, nullptr, destructors);
    if (!structural(whole) || !tracked_inside(locals, declaration, {})) {
        return std::nullopt;
    }
    return assemble_object(locals, frame, declaration, {}, {}, whole, take(clang_getCursorSpelling(declaration)),
                           cursor);
}

// A body follows the object a reference parameter designates member by member
// where every member is modeled, so the value a normal return hands back is the
// one its leaves hold there (TRUST.md TCB-AGGREGATE-003).
std::optional<Expr> designated_value(CXCursor parameter, const Locals& locals, const Frame& frame, CXCursor at) {
    const Type whole = convert_type(clang_getCursorType(parameter), 0, ReferenceModel::Referent);
    if (!structural(whole) || !tracked_inside(locals, parameter, {})) {
        return std::nullopt;
    }
    return assemble_object(locals, frame, parameter, {}, {}, whole, take(clang_getCursorSpelling(parameter)), at);
}

std::optional<Expr> member_value(CXCursor cursor, const Locals& locals, const Frame& frame,
                                 DestructorModel destructors) {
    const Type type = convert_type(clang_getCursorType(cursor), 0, ReferenceModel::Opaque, nullptr, destructors);
    if (!structural(type)) {
        return std::nullopt;
    }
    const std::optional<ResolvedAccess> access = resolve_access(cursor);
    if (!access || access->dereferenced || access->receiver ||
        !tracked_inside(locals, access->declaration, access->path)) {
        return std::nullopt;
    }
    return assemble_object(locals, frame, access->declaration, access->path, frame.terms_of(*access, locals), type,
                           spelled_access(access->declaration, access->path), cursor);
}

// A body tracks every leaf of its implicit object, so `*this`, and a member of
// it that is itself a record or an array, is read whole as its leaves assemble
// it. A clause reads each leaf as the parameter it is, and is not asked.
std::optional<Expr> receiver_value(CXCursor cursor, const ResolvedAccess& access, const Locals& locals,
                                   const Frame& frame) {
    const Type whole = convert_type(clang_getCursorType(cursor));
    if (!structural(whole) || clang_Cursor_isNull(frame.receiver) != 0 ||
        clang_equalCursors(access.declaration, frame.receiver) == 0 ||
        !tracked_inside(locals, access.declaration, access.path)) {
        return std::nullopt;
    }
    return assemble_object(locals, frame, access.declaration, access.path, frame.terms_of(access, locals), whole,
                           spelled_access(access.declaration, access.path), cursor);
}

// A copy that runs only what C++ defines copies each member as it is (C++
// [class.copy.ctor], [class.copy.assign]), which is the value copied; one that
// runs anything else does whatever that code does. A constructor or assignment
// template a copy could select instead is a member template the proof-only text
// instantiates, which refuses the unit before any body is lowered (SPEC.md
// ERASE-019, TRUST.md TCB-AGGREGATE-002).
std::optional<std::string> user_provided_copy(CXType type, Copying copying, unsigned depth) {
    const CXType canonical = clang_getCanonicalType(type);
    if (depth > kMaxPlaceDepth) {
        return "'" + take(clang_getTypeSpelling(canonical)) + "' nests deeper than this implementation follows";
    }
    if (canonical.kind == CXType_ConstantArray) {
        return user_provided_copy(clang_getArrayElementType(canonical), copying, depth + 1);
    }
    if (canonical.kind != CXType_Record) {
        return std::nullopt;
    }
    // A copy of a pair or a tuple copies each component as it is copied itself
    // (C++ [pairs.pair], [tuple.cnstr], [tuple.assign]).
    if (is_product_type(canonical)) {
        for (const CXType component : component_types(canonical)) {
            if (std::optional<std::string> inner = user_provided_copy(component, copying, depth + 1)) {
                return inner;
            }
        }
        return std::nullopt;
    }
    // What a case-analysis value of the library runs is its payloads' copies
    // (TRUST.md TCB-LIB-014): assigning one constructs or assigns a payload.
    if (source::is_sum(library_kind(clang_getTypeDeclaration(canonical)))) {
        const int payloads = clang_Type_getNumTemplateArguments(canonical);
        for (int position = 0; position < payloads; ++position) {
            const CXType payload = clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(position));
            if (std::optional<std::string> inner = user_provided_copy(payload, Copying::Construction, depth + 1)) {
                return inner;
            }
            if (std::optional<std::string> inner = user_provided_copy(payload, copying, depth + 1)) {
                return inner;
            }
        }
        return std::nullopt;
    }
    const std::string name = take(clang_getTypeSpelling(canonical));
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(canonical));
    if (clang_Cursor_isNull(definition) != 0) {
        return "'" + name + "' is incomplete";
    }
    // A copy of a base's members is the base's own copy, which runs no code of
    // the program's only where the base's does not.
    if (const std::vector<CXType> bases = decomposed_bases(canonical); !bases.empty()) {
        for (const CXType base : bases) {
            if (std::optional<std::string> inner = user_provided_copy(base, copying, depth + 1)) {
                return inner;
            }
        }
    } else if (record_has_base(canonical)) {
        return "'" + name + "' has a base class, whose copy is not modeled";
    }
    const bool assigning = copying == Copying::Assignment;
    const CXCursorKind special = assigning ? CXCursor_CXXMethod : CXCursor_Constructor;
    for (const CXCursor member : record_methods(canonical)) {
        if (clang_getCursorKind(member) != special || clang_CXXMethod_isDeleted(member) != 0) {
            continue;
        }
        const bool copy = assigning ? clang_CXXMethod_isCopyAssignmentOperator(member) != 0
                                    : clang_CXXConstructor_isCopyConstructor(member) != 0;
        const bool move = assigning ? clang_CXXMethod_isMoveAssignmentOperator(member) != 0
                                    : clang_CXXConstructor_isMoveConstructor(member) != 0;
        if ((copy || move) && clang_CXXMethod_isDefaulted(member) == 0) {
            return "the " + std::string(copy ? "copy" : "move") +
                   (assigning ? " assignment operator" : " constructor") + " of '" + name + "' is user-provided, so " +
                   (copy ? "a copy" : "a move") +
                   " of it runs code of the program whose effect on the value is not modeled";
        }
    }
    for (const CXCursor field : record_fields(canonical)) {
        if (std::optional<std::string> inner = user_provided_copy(clang_getCursorType(field), copying, depth + 1)) {
            return inner;
        }
    }
    return std::nullopt;
}

// `T{a, b}` initializes a `T` exactly as `{a, b}` does. Clang marks the
// temporary a class with a nontrivial destructor would need beneath the cast
// even where the list initializes an object directly, as it does from C++17
// ([class.temporary]); a class whose own destructor would run is refused at its
// type everywhere but a scoped local, which such a list initializes directly
// (types.cpp, DestructorModel::Scoped).
CXCursor braced_list(CXCursor initializer) {
    if (clang_Cursor_isNull(initializer) != 0 || bridge::handed_upcast(initializer).has_value()) {
        return clang_getNullCursor();
    }
    const CXCursor stripped = strip_parens(initializer);
    if (clang_getCursorKind(stripped) == CXCursor_InitListExpr) {
        return stripped;
    }
    if (clang_getCursorKind(stripped) == CXCursor_CXXFunctionalCastExpr) {
        for (const CXCursor child : children_of(stripped)) {
            const CXCursor list = strip_parens(child);
            if (clang_getCursorKind(list) == CXCursor_InitListExpr &&
                same_modeled_value(convert_type(clang_getCursorType(stripped)),
                                   convert_type(clang_getCursorType(list)))) {
                return list;
            }
        }
    }
    const std::optional<ProductConstruction> made = product_construction(stripped);
    return made.has_value() ? made->formed : clang_getNullCursor();
}

namespace {

// No control-flow join, escaping reference, call or second writer may
// carry an earlier lifetime across an activation. Only direct scalar
// expressions over this object and value parameters can occur between assignments.
bool union_value(CXCursor expression, CXCursor object, unsigned depth) {
    if (depth > 32)
        return false;
    const auto value = strip_parens(expression);
    const auto kind = clang_getCursorKind(value);
    if (kind == CXCursor_IntegerLiteral || kind == CXCursor_CXXBoolLiteralExpr)
        return true;
    if (kind == CXCursor_DeclRefExpr) {
        const auto parameter = clang_getCursorReferenced(value);
        return clang_getCursorKind(parameter) == CXCursor_ParmDecl && !clang_equalCursors(parameter, object);
    }
    const auto parts = children_of(value);
    if (kind == CXCursor_MemberRefExpr && parts.size() == 1) {
        const auto root = strip_parens(parts.front());
        return clang_getCursorKind(root) == CXCursor_DeclRefExpr &&
               clang_equalCursors(clang_getCursorReferenced(root), object);
    }
    if (kind == CXCursor_UnaryOperator && parts.size() == 1) {
        const auto op = clang_getCursorUnaryOperatorKind(value);
        return (op == CXUnaryOperator_Minus || op == CXUnaryOperator_Plus || op == CXUnaryOperator_LNot ||
                op == CXUnaryOperator_Not) &&
               union_value(parts.front(), object, depth + 1);
    }
    return kind == CXCursor_BinaryOperator && parts.size() == 2 &&
           clang_getCursorBinaryOperatorKind(value) != CXBinaryOperator_Assign &&
           union_value(parts.front(), object, depth + 1) && union_value(parts.back(), object, depth + 1);
}

bool straight_union_body(CXCursor function, CXCursor object) {
    if (clang_getCursorKind(function) != CXCursor_FunctionDecl ||
        !clang_equalCursors(clang_getCursorSemanticParent(object), function))
        return false;
    for (const auto parameter : parameters_of(function)) {
        if (clang_equalCursors(parameter, object))
            continue;
        const auto type = clang_getCanonicalType(clang_getCursorType(parameter));
        if (type.kind < CXType_Bool || type.kind > CXType_Int128 || clang_isVolatileQualifiedType(type))
            return false;
    }
    const auto parts = children_of(function);
    if (parts.empty() || clang_getCursorKind(parts.back()) != CXCursor_CompoundStmt)
        return false;
    const auto statements = children_of(parts.back());
    if (statements.empty() || statements.size() > 256)
        return false;
    for (const auto statement : statements) {
        const auto args = children_of(statement);
        if (clang_getCursorKind(statement) == CXCursor_ReturnStmt)
            return clang_equalCursors(statement, statements.back()) && args.size() == 1 &&
                   union_value(args.front(), object, 0);
        if (clang_getCursorKind(statement) != CXCursor_BinaryOperator ||
            clang_getCursorBinaryOperatorKind(statement) != CXBinaryOperator_Assign || args.size() != 2 ||
            clang_getCursorKind(strip_parens(args.front())) != CXCursor_MemberRefExpr ||
            !union_value(args.front(), object, 0) || !union_value(args.back(), object, 0))
            return false;
    }
    return true;
}

// The field index is a storage path only. No value projection or
// product decomposition is introduced for a union.
struct UnionField {
    std::size_t root;
    std::uint32_t index;
};

std::optional<UnionField> union_field(CXCursor base, CXCursor field, const Locals& state) {
    const auto record = clang_getCursorSemanticParent(field);
    if (clang_getCursorKind(record) != CXCursor_UnionDecl)
        return std::nullopt;
    const auto root = strip_parens(base);
    if (clang_getCursorKind(root) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const auto declaration = clang_getCursorReferenced(root);
    const auto slot = find_local(state, declaration);
    if (!slot || clang_getCursorKind(declaration) != CXCursor_ParmDecl)
        return std::nullopt;
    const auto& object = state[*slot];
    if (!object.external || !object.read_only || object.destroyed || !object.type.refinements.empty())
        return std::nullopt;
    const auto ref = clang_getCanonicalType(clang_getCursorType(object.declaration));
    const auto type = clang_getCanonicalType(clang_getPointeeType(ref));
    if (ref.kind != CXType_LValueReference || clang_isConstQualifiedType(type) || clang_isVolatileQualifiedType(type) ||
        !clang_isPODType(type) || clang_Cursor_hasAttrs(record) ||
        !clang_equalCursors(clang_getCursorDefinition(clang_getTypeDeclaration(type)), record))
        return std::nullopt;
    const auto fields = children_of(record);
    std::optional<UnionField> selected;
    for (std::size_t i = 0; i < fields.size(); ++i) {
        const auto member = fields[i];
        const auto scalar = clang_getCursorType(member);
        if (clang_getCursorKind(member) != CXCursor_FieldDecl || clang_Cursor_isBitField(member) ||
            clang_Cursor_hasAttrs(member) || scalar.kind < CXType_Bool || scalar.kind > CXType_Int128 ||
            clang_isConstQualifiedType(scalar) || clang_isVolatileQualifiedType(scalar) ||
            clang_Type_getAlignOf(scalar) <= 0 || clang_Type_getAlignOf(type) < clang_Type_getAlignOf(scalar))
            return std::nullopt;
        if (clang_equalCursors(member, field))
            selected = UnionField{*slot, static_cast<std::uint32_t>(i)};
    }
    return selected;
}

} // namespace

std::optional<std::size_t> active_member(CXCursor object, CXCursor field, const Locals& state) {
    const auto selected = union_field(object, field, state);
    if (!selected)
        return std::nullopt;
    return find_local(state, state[selected->root].declaration, {PlaceStep{PlaceStep::Kind::Field, selected->index}});
}

std::optional<std::size_t> activate_member(CXCursor function, CXCursor target, Locals& state) {
    const auto member = strip_parens(target);
    if (clang_getCursorKind(member) != CXCursor_MemberRefExpr)
        return std::nullopt;
    const auto field = clang_getCursorReferenced(member);
    const auto parts = children_of(member);
    if (parts.size() != 1 || clang_getCursorKind(field) != CXCursor_FieldDecl)
        return std::nullopt;
    const auto selected = union_field(parts.front(), field, state);
    if (!selected)
        return std::nullopt;
    // The right operand has already been evaluated. The built-in
    // assignment now begins the selected lifetime ([class.union]).
    const auto& root = state[selected->root];
    Local leaf{.declaration = root.declaration,
               .type = convert_type(clang_getCursorType(field)),
               .external = true,
               .path = {PlaceStep{PlaceStep::Kind::Field, selected->index}},
               .spelling = root.spelling + "." + take(clang_getCursorSpelling(field)),
               .assigned = false};
    for (std::size_t i = 0; i < state.size(); ++i) {
        if (state[i].path.empty() || !clang_equalCursors(state[i].declaration, root.declaration))
            continue;
        if (state[i].path.size() != 1 || state[i].path.front().kind != PlaceStep::Kind::Field || !state[i].external ||
            !state[i].assigned || state[i].referent || state[i].tracks_initialization)
            return std::nullopt;
        state[i] = std::move(leaf);
        return i;
    }
    // Admission on the first write covers the complete body. No other
    // lowering constructs a field path for a union.
    if (!straight_union_body(function, root.declaration))
        return std::nullopt;
    state.push_back(std::move(leaf));
    return state.size() - 1;
}

// SPEC: CONSTRUCT-121, MEM-007, REFINE-033. In U{x}.first the member
// initialized by the positional list is alive until the full expression ends.
// No other member has a value. Never give the union a product representation.
std::optional<CXCursor> active_union_initializer(CXCursor object, CXCursor field) {
    const CXCursor record = clang_getCursorSemanticParent(field);
    if (clang_getCursorKind(record) != CXCursor_UnionDecl || clang_Cursor_isBitField(field))
        return std::nullopt;
    const CXType type = clang_getCanonicalType(clang_getCursorType(object));
    if (!clang_isPODType(type) || !clang_equalCursors(clang_getTypeDeclaration(type), record))
        return std::nullopt;
    const auto members = children_of(record);
    if (members.empty() || !clang_equalCursors(members.front(), field))
        return std::nullopt;
    for (const auto member : members) {
        if (clang_getCursorKind(member) != CXCursor_FieldDecl || clang_Cursor_hasAttrs(member))
            return std::nullopt;
    }
    const CXType scalar = clang_getCursorType(field);
    if (scalar.kind < CXType_Bool || scalar.kind > CXType_Int128 || clang_isVolatileQualifiedType(scalar))
        return std::nullopt;
    const CXCursor list = braced_list(object);
    if (clang_getCursorKind(list) != CXCursor_InitListExpr ||
        !clang_equalTypes(type, clang_getCanonicalType(clang_getCursorType(list))))
        return std::nullopt;
    const auto elements = children_of(list);
    if (elements.size() != 1)
        return std::nullopt;
    const auto value = strip_parens(elements.front());
    const auto kind = clang_getCursorKind(value);
    if ((kind != CXCursor_DeclRefExpr && kind != CXCursor_IntegerLiteral) ||
        !clang_equalTypes(scalar, clang_getCanonicalType(clang_getCursorType(value))))
        return std::nullopt;
    return elements.front();
}

// The constructor is a copy or move constructor C++ defines, of a type tracked
// member by member whose members' are all defined by C++ as well. Such a copy
// is the value it copies, member for member, so it is read as that value (C++
// [class.copy.ctor], TRUST.md TCB-AGGREGATE-001).
std::expected<CXCursor, std::string> copied_operand(CXCursor construction, DestructorModel destructors) {
    const CXCursor constructor = clang_getCursorReferenced(construction);
    const CXType constructed = clang_getCursorType(construction);
    const std::string name = take(clang_getTypeSpelling(clang_getCanonicalType(constructed)));
    const bool copy = clang_CXXConstructor_isCopyConstructor(constructor) != 0;
    const bool move = clang_CXXConstructor_isMoveConstructor(constructor) != 0;
    if ((!copy && !move) || clang_Cursor_getNumArguments(construction) != 1) {
        return std::unexpected("constructing '" + name +
                               "' runs a constructor that is not modeled: a value of a class is formed in a verified "
                               "body only by an aggregate initializer, a copy or a move (SPEC.md CLASS-015)");
    }
    const std::string what = copy ? "copying" : "moving";
    const Type type = convert_type(constructed, 0, ReferenceModel::Opaque, nullptr, destructors);
    if (!structural(type)) {
        return std::unexpected(what + " '" + name +
                               "' is not modeled: only a record or an array whose members are all modeled is copied "
                               "or moved in a verified body");
    }
    // The constructor selected is one of the class's own copy or move
    // constructors, which this checks with every member's.
    if (std::optional<std::string> user = user_provided_copy(constructed)) {
        return std::unexpected(*user);
    }
    // A copy of an object of a class deriving from this one copies its base
    // subobject, which is the value the conversion to the base has.
    const CXCursor argument = clang_Cursor_getArgument(construction, 0);
    if (bridge::handed_upcast(argument).has_value()) {
        return argument;
    }
    const CXCursor operand = designated_object(argument);
    const Type copied = convert_type(clang_getCursorType(operand), 0, ReferenceModel::Opaque, nullptr, destructors);
    if (!same_modeled_value(type, copied)) {
        return std::unexpected(what + " '" + name + "' from a value of type '" + copied.spelling + "' is not modeled");
    }
    return operand;
}

// Nothing but a constructor call is ever stepped through, so a conversion Clang
// recorded is never discarded here.
CXCursor copied_value(CXCursor cursor) {
    CXCursor current = cursor;
    for (unsigned depth = 0; depth < kMaxExpressionDepth && !bridge::handed_upcast(current).has_value(); ++depth) {
        const CXCursor stripped = strip_parens(current);
        if (!constructs(stripped)) {
            return current;
        }
        const std::expected<CXCursor, std::string> operand = copied_operand(stripped);
        if (!operand) {
            return current;
        }
        current = *operand;
    }
    return current;
}

// A copy or move constructor the program provides is refused where such a value
// is lowered, by name; any other constructor leaves the members holding what
// that code made them hold, and is no whole value.
bool initializes_whole(CXCursor initializer) {
    if (clang_Cursor_isNull(initializer) != 0 || clang_Cursor_isNull(braced_list(initializer)) == 0) {
        return false;
    }
    const CXCursor stripped = strip_parens(initializer);
    const CXCursor constructor = clang_getCursorReferenced(stripped);
    return !constructs(stripped) || clang_CXXConstructor_isCopyConstructor(constructor) != 0 ||
           clang_CXXConstructor_isMoveConstructor(constructor) != 0;
}

// One C++ defines memberwise is lowered as each member's write; one the program
// provides is refused where the statement is lowered.
bool assigns_whole(CXCursor statement) {
    const CXCursor method = clang_getCursorReferenced(statement);
    return clang_getCursorKind(method) == CXCursor_CXXMethod && clang_Cursor_getNumArguments(statement) == 2 &&
           (clang_CXXMethod_isCopyAssignmentOperator(method) != 0 ||
            clang_CXXMethod_isMoveAssignmentOperator(method) != 0);
}

} // namespace cppl::clangbridge::detail::aggregates
