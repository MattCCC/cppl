#include "constructors.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <vector>

// A verified constructor is checked against its contract, member
// initialization first in the order C++ runs it (SPEC.md CONTRACT-011,
// CLASS-004). What is refused here is construction whose semantics the receiver
// model does not follow: a base or delegating initializer, a member whose class
// runs a constructor of its own, a member the object's places do not cover, a
// virtual call while the object's dynamic type is still the class's own, and an
// exception escaping the construction (SPEC.md CLASS-015).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::record_fields;
using bridge::record_has_base;
using bridge::take;

namespace {

// The bases `record` names directly.
std::vector<CXCursor> bases_of(CXType record) {
    std::vector<CXCursor> bases;
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(base);
            return CXVisit_Continue;
        },
        &bases);
    return bases;
}

// Whether class type `record` declares a constructor the program provides,
// which C++ runs where an object of it is constructed: one neither defaulted nor
// deleted, or a constructor template.
bool provides_constructor(CXType record) {
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(clang_getCanonicalType(record)));
    for (const CXCursor member : children_of(definition)) {
        const CXCursorKind kind = clang_getCursorKind(member);
        if (kind == CXCursor_Constructor && clang_CXXMethod_isDefaulted(member) == 0 &&
            clang_CXXMethod_isDeleted(member) == 0) {
            return true;
        }
        if (kind == CXCursor_FunctionTemplate && clang_getTemplateCursorKind(member) == CXCursor_Constructor) {
            return true;
        }
    }
    return false;
}

// Whether class type `record` is polymorphic: it or a base declares a virtual
// function, so its dynamic type changes as each constructor in its hierarchy
// runs. Past the depth bases are followed to, the answer is yes.
bool polymorphic(CXType record, unsigned depth = 0) {
    if (depth > kMaxPlaceDepth) {
        return true;
    }
    const CXType canonical = clang_getCanonicalType(record);
    for (const CXCursor member : children_of(clang_getCursorDefinition(clang_getTypeDeclaration(canonical)))) {
        const CXCursorKind kind = clang_getCursorKind(member);
        if ((kind == CXCursor_CXXMethod || kind == CXCursor_Destructor) && clang_CXXMethod_isVirtual(member) != 0) {
            return true;
        }
    }
    for (const CXCursor base : bases_of(canonical)) {
        if (polymorphic(clang_getCursorType(base), depth + 1)) {
            return true;
        }
    }
    return false;
}

std::optional<std::string> untracked_members(CXType record, const std::string& owner, unsigned depth);

// Why a member of type `written`, spelled `name`, is not storage a constructor
// initializes as this implementation tracks it, or nothing when it is: an
// integer or a boolean, or an array or a class of such members whose class
// runs no constructor of its own.
std::optional<std::string> untracked_type(CXType written, const std::string& name, unsigned depth) {
    if (depth > kMaxPlaceDepth) {
        return "member '" + name + "' nests deeper than this implementation tracks";
    }
    const CXType canonical = clang_getCanonicalType(written);
    if (canonical.kind == CXType_ConstantArray) {
        return untracked_type(clang_getArrayElementType(canonical), name + "[]", depth + 1);
    }
    const std::string spelled = take(clang_getTypeSpelling(canonical));
    if (canonical.kind == CXType_Record) {
        const CXCursor declaration = clang_getTypeDeclaration(canonical);
        if (clang_Cursor_isNull(clang_getCursorDefinition(declaration)) != 0 ||
            clang_getCursorKind(declaration) == CXCursor_UnionDecl ||
            library_kind(declaration) != source::RepresentationKind::Record || record_has_base(canonical)) {
            return "member '" + name + "' has type '" + spelled +
                   "', whose storage this implementation does not track as places of the object";
        }
        if (provides_constructor(canonical)) {
            return "member '" + name + "' has class type '" + spelled +
                   "', which declares a constructor that constructing it runs, and which is not modeled";
        }
        return untracked_members(canonical, name + ".", depth + 1);
    }
    const Type converted = convert_type(written);
    if (converted.kind == TypeKind::Int || converted.kind == TypeKind::Bool) {
        return std::nullopt;
    }
    return "member '" + name + "' has type '" + spelled +
           "', which a verified constructor does not initialize: only integer and boolean members, and arrays and "
           "classes of them, are tracked as storage of its object";
}

// Why a data member of class type `record`, spelled after `owner`, is not one
// a constructor's initialization is followed for, or nothing when none is.
std::optional<std::string> untracked_members(CXType record, const std::string& owner, unsigned depth) {
    for (const CXCursor field : record_fields(record)) {
        const std::string name = owner + take(clang_getCursorSpelling(field));
        if (std::optional<std::string> unmodeled = unmodeled_member(field)) {
            return "member " + *unmodeled;
        }
        const CXType written = clang_getCursorType(field);
        if (std::optional<std::string> untracked = untracked_type(written, name, depth)) {
            return untracked;
        }
        if (has_default_member_initializer(field) &&
            !constant_member_initializer(field, convert_type(written)).has_value()) {
            return "member '" + name +
                   "' has a default member initializer that is not a constant of its scalar type, which is not "
                   "modeled";
        }
    }
    return std::nullopt;
}

// The offset in its file at which `location` stands.
unsigned offset_of(CXSourceLocation location) {
    unsigned offset = 0;
    clang_getFileLocation(location, nullptr, nullptr, nullptr, &offset);
    return offset;
}

// What a constructor's definition runs that this implementation refuses,
// wherever it stands in the definition.
struct Refused {
    bool polymorphic = false;
    std::optional<std::string> reason;
};

CXChildVisitResult refuse_inside(CXCursor cursor, CXCursor, CXClientData data) {
    auto& refused = *static_cast<Refused*>(data);
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_CXXThrowExpr || kind == CXCursor_CXXTryStmt) {
        refused.reason = "it may throw: an exception escaping a constructor ends construction before the object's "
                         "lifetime begins, which is not modeled (SPEC.md CLASS-004, EXCEPT-001)";
        return CXChildVisit_Break;
    }
    // A member call on the object under construction runs while its dynamic
    // type is the constructor's own class: a virtual call there runs that
    // class's override, not the one a call through the object's eventual type
    // would, and in a polymorphic class any member function may make one.
    const CXCursor callee = clang_getCursorReferenced(cursor);
    if (kind == CXCursor_CallExpr && clang_getCursorKind(callee) == CXCursor_CXXMethod &&
        clang_CXXMethod_isStatic(callee) == 0) {
        const std::expected<CallObject, std::string> object = call_object(cursor, callee);
        const bool on_object = !object.has_value() || object->receiver;
        if (on_object && clang_CXXMethod_isVirtual(callee) != 0) {
            refused.reason = "it calls virtual function '" + qualified_name_of(callee) +
                             "' on the object it constructs, whose dynamic type during construction is the "
                             "constructor's own class, and that is not modeled (SPEC.md CLASS-015)";
            return CXChildVisit_Break;
        }
        if (on_object && refused.polymorphic) {
            refused.reason = "it calls member function '" + qualified_name_of(callee) +
                             "' on the object it constructs, of a polymorphic class whose dynamic type during "
                             "construction is not modeled (SPEC.md CLASS-015)";
            return CXChildVisit_Break;
        }
    }
    return CXChildVisit_Recurse;
}

} // namespace

std::expected<ConstructorParts, std::string> constructor_parts(CXCursor definition) {
    ConstructorParts parts;
    const CXCursor record = enclosing_record(definition);
    const unsigned name = offset_of(clang_getCursorLocation(definition));
    const std::vector<CXCursor> children = children_of(definition);
    for (std::size_t index = 0; index < children.size(); ++index) {
        const CXCursor child = children[index];
        const CXCursorKind kind = clang_getCursorKind(child);
        // A definition outside its class names the class before its own name.
        if (kind == CXCursor_ParmDecl || clang_isAttribute(kind) != 0 ||
            offset_of(clang_getRangeStart(clang_getCursorExtent(child))) < name) {
            continue;
        }
        if (kind == CXCursor_MemberRef) {
            if (index + 1 >= children.size() || clang_isExpression(clang_getCursorKind(children[index + 1])) == 0) {
                return std::unexpected("a mem-initializer of its definition could not be resolved");
            }
            parts.members.push_back(MemberInitializer{clang_getCursorReferenced(child), children[index + 1]});
            ++index;
            continue;
        }
        if (kind == CXCursor_NamespaceRef) {
            continue;
        }
        if (kind == CXCursor_TypeRef || kind == CXCursor_TemplateRef) {
            const CXCursor named = clang_getCursorReferenced(child);
            if (kind == CXCursor_TypeRef && clang_equalCursors(clang_getCanonicalCursor(named), record) != 0) {
                return std::unexpected("it delegates to another constructor of its class, and delegating "
                                       "construction is not modeled (SPEC.md CONTRACT-011, CLASS-015)");
            }
            return std::unexpected("it initializes base '" + take(clang_getCursorSpelling(named)) +
                                   "' in its mem-initializers, and base construction is not modeled (SPEC.md "
                                   "CONTRACT-011, CLASS-015)");
        }
        if (kind == CXCursor_CompoundStmt) {
            parts.body = child;
            continue;
        }
        if (kind == CXCursor_CXXTryStmt) {
            return std::unexpected("its body is a function-try-block, whose handlers are not modeled (SPEC.md "
                                   "EXCEPT-001, CLASS-015)");
        }
        return std::unexpected("its definition holds '" + take(clang_getCursorKindSpelling(kind)) +
                               "', which is not modeled");
    }
    if (clang_Cursor_isNull(parts.body) != 0) {
        return std::unexpected("its definition has no body this implementation reads");
    }
    return parts;
}

std::optional<std::string> constructor_refusal(CXCursor constructor, const Receiver& receiver,
                                               const std::vector<Selection::Refinement>& known) {
    if (clang_CXXConstructor_isCopyConstructor(constructor) != 0 ||
        clang_CXXConstructor_isMoveConstructor(constructor) != 0) {
        return std::string("it is a copy or move constructor, which C++ also runs wherever an object of its class "
                           "is copied or moved, and a copy is modeled only as the value it copies (SPEC.md "
                           "CLASS-015, TRUST.md TCB-AGGREGATE-002)");
    }
    for (const CXCursor parameter : parameters_of(constructor)) {
        const CXType written = clang_getCursorType(parameter);
        const Type type = convert_type(written, 0, ReferenceModel::Opaque, &known);
        if (passing_of(written) != source::ParameterPassing::Value ||
            (type.kind != TypeKind::Int && type.kind != TypeKind::Bool)) {
            return "its parameter '" + take(clang_getCursorSpelling(parameter)) + "' has type '" +
                   take(clang_getTypeSpelling(written)) +
                   "', and a verified constructor takes integer and boolean parameters by value only";
        }
    }
    const CXType record = clang_getCanonicalType(clang_getCursorType(receiver.record));
    for (const CXCursor base : bases_of(record)) {
        if (provides_constructor(clang_getCursorType(base))) {
            return "its class's base '" + take(clang_getTypeSpelling(clang_getCursorType(base))) +
                   "' declares a constructor, which runs before this one and is not modeled (SPEC.md CONTRACT-011, "
                   "CLASS-015)";
        }
    }
    if (std::optional<std::string> untracked = untracked_members(record, "", 0)) {
        return "its class's " + *untracked;
    }
    // The object's places are exactly the leaves a local of its class has, so
    // a caller tracks the object it constructs as the constructor did.
    // A class whose destructor is user code is modeled where a local of it
    // is destroyed (destructions.cpp); its places are its members here.
    const Type model = convert_type(record, 0, ReferenceModel::Opaque, &known, DestructorModel::Scoped);
    std::vector<std::vector<PlaceStep>> paths;
    bool agrees = (receiver.leaves.empty() && record_fields(record).empty()) ||
                  (aggregates::structural(model) && aggregates::leaf_paths(model, {}, paths) &&
                   paths.size() == receiver.leaves.size());
    for (std::size_t leaf = 0; agrees && leaf < paths.size(); ++leaf) {
        agrees = paths[leaf] == receiver.leaves[leaf].path;
    }
    if (!agrees) {
        return std::string("its class has members this implementation does not track as places of the object");
    }
    const CXCursor definition = clang_getCursorDefinition(constructor);
    if (clang_Cursor_isNull(definition) != 0) {
        return std::nullopt;
    }
    const std::expected<ConstructorParts, std::string> parts = constructor_parts(definition);
    if (!parts) {
        return parts.error();
    }
    // A member of class or array type is initialized by a braced list of its
    // members, leaf by leaf as a local of its type is (`plan_construction`);
    // any other mem-initializer of it, a copy or a constructor's call, is not
    // modeled.
    for (const MemberInitializer& member : parts->members) {
        const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(member.field)).kind;
        if ((kind == CXType_Record || kind == CXType_ConstantArray) &&
            clang_Cursor_isNull(aggregates::braced_list(member.value)) != 0) {
            return "its mem-initializer of member '" + take(clang_getCursorSpelling(member.field)) +
                   "', of class or array type, initializes it other than by a braced list of its members, which is "
                   "not modeled";
        }
    }
    Refused refused{polymorphic(record), std::nullopt};
    clang_visitChildren(definition, refuse_inside, &refused);
    return refused.reason;
}

std::optional<CXCursor> provided_construction(CXCursor initializer) {
    if (clang_Cursor_isNull(initializer) != 0) {
        return std::nullopt;
    }
    CXCursor construction = bridge::strip_parens(initializer);
    // `T(a)` names the object `T t = T(a)` initializes: C++17 elides the copy
    // (C++ [dcl.init]), so the constructor runs on `t` itself.
    if (clang_getCursorKind(construction) == CXCursor_CXXFunctionalCastExpr) {
        std::optional<CXCursor> inner;
        for (const CXCursor child : children_of(construction)) {
            if (clang_isExpression(clang_getCursorKind(child)) != 0) {
                inner = inner.has_value() ? clang_getNullCursor() : child;
            }
        }
        if (!inner.has_value() || clang_Cursor_isNull(*inner) != 0) {
            return std::nullopt;
        }
        construction = bridge::strip_parens(*inner);
    }
    const CXCursor constructor = clang_getCursorReferenced(construction);
    if (clang_getCursorKind(construction) != CXCursor_CallExpr ||
        clang_getCursorKind(constructor) != CXCursor_Constructor ||
        clang_CXXConstructor_isCopyConstructor(constructor) != 0 ||
        clang_CXXConstructor_isMoveConstructor(constructor) != 0 || clang_CXXMethod_isDefaulted(constructor) != 0) {
        return std::nullopt;
    }
    return construction;
}

} // namespace cppl::clangbridge::detail
