#include "constructors.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "bound_members.hpp"
#include "call_objects.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "defaulted_members.hpp"
#include "dispatch.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "refinement_scope.hpp"
#include "signature.hpp"
#include "types.hpp"
#include "unconstructed_members.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// A verified constructor is checked against its contract, member
// initialization first in the order C++ runs it (SPEC.md CONTRACT-011,
// CLASS-004). What is refused here is construction whose semantics the receiver
// model does not follow: a base or delegating initializer it does not resolve, a
// member whose class runs a constructor it does not resolve, a member the
// object's places do not cover, and a call that may reach a pure virtual function
// of the class (SPEC.md CLASS-015). An exception leaving the construction destroys what it constructed
// (construction_unwinding.cpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::class_members;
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

// Whether an object of type `outer` is one of class `record` or holds one as a
// base, a member or an element, at any depth.
bool holds_object_of(CXType outer, CXType record, unsigned depth) {
    const CXType type = clang_getUnqualifiedType(clang_getCanonicalType(outer));
    if (depth > kMaxPlaceDepth ||
        clang_equalTypes(type, clang_getUnqualifiedType(clang_getCanonicalType(record))) != 0) {
        return true;
    }
    if (type.kind == CXType_ConstantArray) {
        return holds_object_of(clang_getArrayElementType(type), record, depth + 1);
    }
    if (type.kind != CXType_Record) {
        return false;
    }
    const auto holds = [&](CXCursor part) {
        return holds_object_of(clang_getCursorType(part), record, depth + 1);
    };
    return std::ranges::any_of(bases_of(type), holds) || std::ranges::any_of(record_fields(type), holds);
}

// Whether class type `record` declares a constructor the program provides,
// which C++ runs where an object of it is constructed: one neither defaulted nor
// deleted, or a constructor template.
bool provides_constructor(CXType record) {
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(clang_getCanonicalType(record)));
    for (const CXCursor member : class_members(definition)) {
        const CXCursorKind kind = clang_getCursorKind(member);
        if (kind == CXCursor_Constructor && !first_defaulted(member) && clang_CXXMethod_isDeleted(member) == 0) {
            return true;
        }
        if (kind == CXCursor_FunctionTemplate && clang_getTemplateCursorKind(member) == CXCursor_Constructor) {
            return true;
        }
    }
    return false;
}

std::optional<std::string> untracked_members(CXType record, const std::string& owner, unsigned depth,
                                             const ConstructorParts* parts = nullptr,
                                             const std::vector<BoundMember>* bound = nullptr);

// The type of the objects an object of `type` consists of, beneath any array.
CXType element_class(CXType type) {
    CXType element = clang_getCanonicalType(type);
    for (unsigned depth = 0; element.kind == CXType_ConstantArray && depth < kMaxPlaceDepth; ++depth) {
        element = clang_getCanonicalType(clang_getArrayElementType(element));
    }
    return element;
}

// Which of the `count` members of `record` belong to a base `parts` constructs
// by a constructor call: that constructor initializes each of them.
std::vector<bool> called_base_fields(CXType record, const ConstructorParts& parts, std::size_t count) {
    std::vector<bool> called(count, false);
    for (const BaseInitializer& base : parts.bases) {
        const auto positions = base.call.has_value() ? bridge::base_positions(base.type, record)
                                                     : std::optional<std::vector<std::size_t>>{};
        for (const std::size_t position : positions.value_or(std::vector<std::size_t>{})) {
            if (position < count) {
                called[position] = true;
            }
        }
    }
    return called;
}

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
    // A pair or a tuple constructs each component from the value it is given.
    if (is_product_type(canonical)) {
        for (const CXType component : component_types(canonical)) {
            if (std::optional<std::string> untracked = untracked_type(component, name + "<>", depth + 1)) {
                return untracked;
            }
        }
        return std::nullopt;
    }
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
    if (scalar_type(converted)) {
        return std::nullopt;
    }
    return "member '" + name + "' has type '" + spelled +
           "', which a verified constructor does not initialize: only integer, boolean and floating members, and "
           "arrays and classes of them, are tracked as storage of its object";
}

// Why a data member of class type `record`, spelled after `owner`, is not one
// a constructor's initialization is followed for, or nothing when none is.
std::optional<std::string> untracked_members(CXType record, const std::string& owner, unsigned depth,
                                             const ConstructorParts* parts, const std::vector<BoundMember>* bound) {
    const std::vector<CXCursor> fields = record_fields(record);
    const std::vector<bool> based =
        parts != nullptr ? called_base_fields(record, *parts, fields.size()) : std::vector<bool>(fields.size(), false);
    for (std::size_t index = 0; index < fields.size(); ++index) {
        const CXCursor field = fields[index];
        const std::string name = owner + take(clang_getCursorSpelling(field));
        // A reference member the constructor binds is no storage of the object.
        if (bound != nullptr && std::ranges::contains(*bound, index, &BoundMember::ordinal)) {
            continue;
        }
        if (std::optional<std::string> unmodeled = unmodeled_member(field)) {
            return "member " + *unmodeled;
        }
        // A selected constructor is itself checked on the complete subobject,
        // a base's on every member the base declares or inherits. Aggregate
        // copies are left to the ordinary refusal.
        if (based[index]) {
            continue;
        }
        const CXType written = clang_getCursorType(field);
        const CXType element = element_class(written);
        if (parts && element.kind == CXType_Record && provides_constructor(element) &&
            (parts->delegation || std::ranges::any_of(parts->members, [&](const MemberInitializer& init) {
                 return clang_equalCursors(init.field, field) && init.call.has_value();
             })))
            continue;
        if (std::optional<std::string> untracked = untracked_type(written, name, depth)) {
            return untracked;
        }
        if (has_default_member_initializer(field) &&
            !constant_member_initializer(field, convert_type(written)).has_value()) {
            // Only a direct scalar field of the active constructor's class
            // can use the expression path. A nested or inherited initializer
            // would need its own implicit object and construction phase.
            const auto declaring = clang_getCanonicalCursor(clang_getCursorSemanticParent(field));
            const auto constructing = clang_getCanonicalCursor(clang_getTypeDeclaration(record));
            if (depth != 0 || !clang_equalCursors(declaring, constructing) || !default_member_expression(field)) {
                return "member '" + name + "' has an initializer outside the modeled construction phase";
            }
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

// Whether a verified constructor takes a parameter written `written`: a value,
// a scalar, a record or an array followed member by member or a library sum
// followed whole, or a reference to one it only reads. A construction states no
// value for storage of the caller's the constructor may write or reach through a
// pointer or a view.
bool takes_parameter(CXType written, const RefinementScope& known) {
    const source::ParameterPassing passing = passing_of(written);
    const bool reference = source::aliases_storage(passing);
    if (source::may_write(passing)) {
        return false;
    }
    const Type type =
        convert_type(reference ? reference_value_type(written) : written, 0, ReferenceModel::Opaque, &known);
    return scalar_type(type) || aggregates::structural(type) ||
           (source::is_sum(type.representation.kind) && type.representation.rejection.empty());
}

// What the definition of a constructor or a destructor runs that this
// implementation refuses, wherever it stands in the definition. The object's
// dynamic type is the definition's own class while it runs, so a virtual call
// reaches that class's overrides (`dispatch_of`), and one reaching a pure
// virtual function of the class is undefined ([class.abstract]). In an abstract
// class any member call on the object, and any function handed it, may make one.
struct Refused {
    bool abstract = false;
    bool constructs = true;
    std::optional<std::string> reason;
};

CXChildVisitResult refuse_inside(CXCursor cursor, CXCursor, CXClientData data) {
    auto& refused = *static_cast<Refused*>(data);
    if (!refused.abstract) {
        return CXChildVisit_Break;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    const CXCursor callee = clang_getCursorReferenced(cursor);
    const std::string object_of = std::string("the object it ") + (refused.constructs ? "constructs" : "destroys");
    const std::string undefined = std::string(", whose class is abstract: a virtual call that reaches a pure virtual "
                                              "function while the object is ") +
                                  (refused.constructs ? "constructed" : "destroyed") +
                                  " is undefined behavior (C++ [class.abstract], SPEC.md CLASS-015)";
    if (kind == CXCursor_CallExpr && clang_getCursorKind(callee) == CXCursor_CXXMethod &&
        clang_CXXMethod_isStatic(callee) == 0) {
        const std::expected<CallObject, std::string> object = call_object(cursor, callee);
        if (!object.has_value() || (object->receiver && object->path.empty())) {
            refused.reason = std::string("it calls ") +
                             (clang_CXXMethod_isVirtual(callee) != 0 ? "virtual" : "member") + " function '" +
                             qualified_name_of(callee) + "' on " + object_of + undefined;
            return CXChildVisit_Break;
        }
    }
    if (kind == CXCursor_CXXThisExpr) {
        refused.reason = "it uses 'this' other than to name a member of " + object_of + undefined;
        return CXChildVisit_Break;
    }
    if (kind == CXCursor_MemberRefExpr) {
        const std::vector<CXCursor> children = children_of(cursor);
        if (!children.empty() && original_this_record(children.front()).has_value()) {
            return CXChildVisit_Continue;
        }
    }
    return CXChildVisit_Recurse;
}

// The one expression the default member initializer of `field`, of class type,
// is written as.
std::optional<CXCursor> class_initializer(CXCursor field) {
    std::optional<CXCursor> written;
    for (const CXCursor child : children_of(field)) {
        if (clang_isExpression(clang_getCursorKind(child)) == 0) {
            continue;
        }
        if (written.has_value()) {
            return std::nullopt;
        }
        written = child;
    }
    return written;
}

// Adds to `parts`, the mem-initializers of a constructor of `record` that does
// not delegate, the constructor calls C++ makes on the subobjects they do not
// name ([class.base.init]): the default constructor of a direct base or of a
// member, an array's elements included, and the constructor a member's default
// member initializer names. One the program does not provide, or that is not
// resolved, is left out, and is refused where the subobject is planned.
void add_implicit_calls(CXCursor record, ConstructorParts& parts) {
    const CXType type = clang_getCanonicalType(clang_getCursorType(record));
    for (const CXCursor specifier : bases_of(type)) {
        const CXType base = clang_getCanonicalType(clang_getCursorType(specifier));
        if (clang_isVirtualBase(specifier) != 0 || !user_constructor(base) ||
            std::ranges::any_of(
                parts.bases, [&](const BaseInitializer& named) { return clang_equalTypes(named.type, base) != 0; })) {
            continue;
        }
        if (const std::optional<CXCursor> constructor = default_constructor_of(base)) {
            parts.bases.push_back(BaseInitializer{base, clang_getNullCursor(), false,
                                                  SubobjectCall{*constructor, clang_getNullCursor()}, specifier});
        }
    }
    for (const CXCursor field : record_fields(type)) {
        const CXType member = element_class(clang_getCursorType(field));
        const CXCursor owner = clang_getCanonicalCursor(clang_getCursorSemanticParent(field));
        if (member.kind != CXType_Record || !provides_constructor(member) ||
            clang_equalCursors(owner, clang_getCanonicalCursor(record)) == 0 ||
            std::ranges::any_of(parts.members, [&](const MemberInitializer& named) {
                return clang_equalCursors(named.field, field) != 0;
            })) {
            continue;
        }
        if (has_default_member_initializer(field)) {
            const std::optional<CXCursor> written = class_initializer(field);
            const std::optional<CXCursor> made =
                written.has_value() && clang_getCanonicalType(clang_getCursorType(field)).kind == CXType_Record
                    ? provided_construction(*written)
                    : std::nullopt;
            if (made.has_value()) {
                parts.members.push_back(
                    MemberInitializer{field, *written, SubobjectCall{clang_getCursorReferenced(*made), *made}, true});
            }
            continue;
        }
        if (const std::optional<CXCursor> constructor = default_constructor_of(member)) {
            parts.members.push_back(MemberInitializer{field, clang_getNullCursor(),
                                                      SubobjectCall{*constructor, clang_getNullCursor()}, false});
        }
    }
}

// Whether `definition`, a class's, is instantiated from a template or stands in
// a class that is.
bool instantiated(CXCursor definition) {
    CXCursor scope = definition;
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(scope);
        if (kind != CXCursor_StructDecl && kind != CXCursor_ClassDecl) {
            return false;
        }
        if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(scope)) == 0) {
            return true;
        }
        scope = clang_getCursorSemanticParent(scope);
    }
    return true;
}

} // namespace

std::optional<CXCursor> default_constructor_of(CXType record) {
    const CXType canonical = clang_getCanonicalType(record);
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(canonical));
    if (canonical.kind != CXType_Record || clang_Cursor_isNull(definition) != 0) {
        return std::nullopt;
    }
    std::optional<CXCursor> found;
    for (const CXCursor method : bridge::record_methods(canonical)) {
        if (clang_getCursorKind(method) != CXCursor_Constructor ||
            clang_CXXConstructor_isDefaultConstructor(method) == 0) {
            continue;
        }
        // Two of them are told apart by their constraints alone.
        if (found.has_value()) {
            return std::nullopt;
        }
        found = method;
    }
    if (!found.has_value() || clang_CXXMethod_isDefaulted(*found) != 0 || clang_CXXMethod_isDeleted(*found) != 0 ||
        clang_Cursor_isVariadic(*found) != 0) {
        return std::nullopt;
    }
    // A constructor that is no template is preferred to a template, unless a
    // constraint of its own, which only an instantiated class may state, leaves
    // it out ([over.match.best], [temp.constr.decl]).
    const bool templated = std::ranges::any_of(class_members(definition), [](CXCursor member) {
        return clang_getCursorKind(member) == CXCursor_FunctionTemplate &&
               clang_getTemplateCursorKind(member) == CXCursor_Constructor;
    });
    return templated && instantiated(definition) ? std::nullopt : found;
}

std::vector<CXCursor> implicit_constructors(CXCursor definition) {
    std::vector<CXCursor> constructors;
    if (clang_getCursorKind(definition) != CXCursor_Constructor) {
        return constructors;
    }
    const std::expected<ConstructorParts, std::string> parts = constructor_parts(definition);
    if (!parts.has_value()) {
        return constructors;
    }
    const auto collect = [&](const std::optional<SubobjectCall>& call) {
        if (call.has_value() && clang_Cursor_isNull(call->construction) != 0) {
            constructors.push_back(call->constructor);
        }
    };
    for (const BaseInitializer& base : parts->bases) {
        collect(base.call);
    }
    for (const MemberInitializer& member : parts->members) {
        collect(member.call);
    }
    return constructors;
}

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
            MemberInitializer member{clang_getCursorReferenced(child), children[index + 1]};
            const CXTypeKind held = clang_getCanonicalType(clang_getCursorType(member.field)).kind;
            if (held == CXType_Record) {
                if (const std::optional<CXCursor> made = provided_construction(member.value)) {
                    member.call = SubobjectCall{clang_getCursorReferenced(*made), *made};
                }
            }
            (held == CXType_LValueReference ? parts.references : parts.members).push_back(member);
            ++index;
            continue;
        }
        if (kind == CXCursor_NamespaceRef) {
            continue;
        }
        if (kind == CXCursor_TypeRef || kind == CXCursor_TemplateRef) {
            const CXCursor named = clang_getCursorReferenced(child);
            const CXType target = clang_getCanonicalType(clang_getCursorType(named));
            if (clang_equalTypes(target, clang_getCanonicalType(clang_getCursorType(record)))) {
                if (kind != CXCursor_TypeRef || parts.delegation || !parts.members.empty() || !parts.bases.empty() ||
                    index + 1 >= children.size())
                    return std::unexpected("a delegating initializer is not the unique resolved mem-initializer");
                const auto construction = provided_construction(children[index + 1]);
                if (!construction)
                    return std::unexpected("the delegating initializer has no resolved provided constructor");
                const auto callee = clang_getCursorReferenced(*construction);
                if (!clang_equalCursors(enclosing_record(callee), record) ||
                    clang_equalCursors(clang_getCanonicalCursor(callee), clang_getCanonicalCursor(definition)))
                    return std::unexpected("the delegation does not select a different constructor of the same class");
                parts.delegation = *construction;
                ++index;
                continue;
            }
            const auto bases = bases_of(clang_getCursorType(record));
            const auto direct = std::ranges::find_if(bases, [&](CXCursor base) {
                return clang_equalTypes(target, clang_getCanonicalType(clang_getCursorType(base))) != 0;
            });
            if (direct != bases.end() && clang_isVirtualBase(*direct) &&
                !declared_final(clang_getCursorDefinition(record)))
                return std::unexpected("it initializes virtual base '" + take(clang_getTypeSpelling(target)) +
                                       "' in a non-final class whose initializer can be skipped in a derived object "
                                       "(SPEC.md CONTRACT-011, CLASS-015)");
            if (kind != CXCursor_TypeRef || target.kind != CXType_Record || direct == bases.end() ||
                !bridge::base_positions(target, clang_getCursorType(record)) || index + 1 >= children.size() ||
                clang_isExpression(clang_getCursorKind(children[index + 1])) == 0) {
                return std::unexpected("its mem-initializers initialize what is not a direct base whose members the "
                                       "class holds as its own (SPEC.md CLASS-015, CLASS-019)");
            }
            const auto value = children[index + 1];
            if (is_product_type(target))
                return std::unexpected("it initializes base '" + take(clang_getTypeSpelling(target)) +
                                       "', a class of the library's whose initialization as a base is not modeled");
            const auto construction = provided_construction(value);
            const auto list = aggregates::braced_list(value);
            const bool zero = !construction && clang_Cursor_isNull(list) != 0 && implicitly_value_initializes(value);
            if (construction) {
                const auto callee = clang_getCursorReferenced(*construction);
                if (!clang_equalTypes(clang_getCanonicalType(clang_getCursorType(enclosing_record(callee))), target))
                    return std::unexpected("the base initializer selects a constructor of another class");
            } else if ((!zero && clang_Cursor_isNull(list)) ||
                       !clang_equalTypes(clang_getCanonicalType(clang_getCursorType(zero ? value : list)), target)) {
                return std::unexpected("the direct base initializer has no resolved construction or aggregate model");
            }
            if ((user_constructor(target) || effectful_base_construction(target)) && !construction)
                return std::unexpected("an effectful base hierarchy cannot be replaced with scalar initialization");
            if (record_has_base(target) && !construction && !zero && clang_Cursor_isNull(list))
                return std::unexpected("a nested base initializer has no structural model");
            // Before all direct bases are initialized, a member call on
            // the object under construction can be undefined. In this slice
            // base arguments cannot observe the constructing receiver at all.
            const auto uses_receiver = [](CXCursor at) {
                const auto expression_kind = clang_getCursorKind(at);
                return expression_kind == CXCursor_CXXThisExpr ||
                       (expression_kind == CXCursor_MemberRefExpr && names_no_object(at));
            };
            bool receiver_used = uses_receiver(value);
            struct Search {
                bool* found;
                decltype(uses_receiver)* predicate;
            } search{&receiver_used, &uses_receiver};
            clang_visitChildren(
                value,
                [](CXCursor at, CXCursor, CXClientData data) {
                    auto& state = *static_cast<Search*>(data);
                    if ((*state.predicate)(at)) {
                        *state.found = true;
                        return CXChildVisit_Break;
                    }
                    return CXChildVisit_Recurse;
                },
                &search);
            if (receiver_used)
                return std::unexpected("an explicit base initializer reads the constructing receiver");
            if (std::ranges::any_of(
                    parts.bases, [&](const BaseInitializer& base) { return clang_equalTypes(base.type, target) != 0; }))
                return std::unexpected("a direct base initializer is listed more than once");
            parts.bases.push_back(BaseInitializer{
                target, value, zero,
                construction ? std::optional(SubobjectCall{clang_getCursorReferenced(*construction), *construction})
                             : std::nullopt,
                *direct});
            ++index;
            continue;
        }
        if (kind == CXCursor_CompoundStmt || kind == CXCursor_CXXTryStmt) {
            parts.body = child;
            continue;
        }
        return std::unexpected("its definition holds '" + take(clang_getCursorKindSpelling(kind)) +
                               "', which is not modeled");
    }
    if (clang_Cursor_isNull(parts.body) != 0) {
        return std::unexpected("its definition has no body this implementation reads");
    }
    if (parts.delegation && (!parts.members.empty() || !parts.bases.empty()))
        return std::unexpected("a delegating constructor cannot also initialize members or bases");
    if (!parts.delegation) {
        add_implicit_calls(record, parts);
    }
    return parts;
}

std::optional<std::string> constructor_refusal(CXCursor constructor, const Receiver& receiver,
                                               const RefinementScope& known) {
    const bool move = clang_CXXConstructor_isMoveConstructor(constructor) != 0;
    const bool transfer = move || clang_CXXConstructor_isCopyConstructor(constructor) != 0;
    const CXType record = clang_getCanonicalType(clang_getCursorType(receiver.record));
    if (transfer) {
        const auto parameters = parameters_of(constructor);
        if (parameters.size() != 1 || clang_CXXMethod_isDefaulted(constructor) ||
            clang_Cursor_isNull(clang_getCursorDefinition(constructor)) || bridge::record_has_base(record) ||
            receiver.leaves.empty() ||
            !aggregates::structural(convert_type(record, 0, ReferenceModel::Opaque, &known)) ||
            std::ranges::any_of(receiver.leaves, [](const ReceiverLeaf& leaf) {
                return leaf.path.size() != 1 || leaf.mutable_member || !leaf.type.refinements.empty() ||
                       (leaf.type.kind != TypeKind::Int && leaf.type.kind != TypeKind::Bool);
            }))
            return "a copy or move needs a local definition, one source and direct unrefined integer or boolean "
                   "members without mutable storage or bases (SPEC.md CLASS-015, STORAGE-007, STORAGE-008)";
        const auto reference = clang_getCanonicalType(clang_getCursorType(parameters.front()));
        const auto bound = clang_getCanonicalType(clang_getPointeeType(reference));
        if (reference.kind != (move ? CXType_RValueReference : CXType_LValueReference) ||
            (clang_isConstQualifiedType(bound) != 0) == move || clang_isVolatileQualifiedType(bound) ||
            !clang_equalTypes(clang_getUnqualifiedType(bound), record))
            return "a verified copy takes a reference to const and a verified move takes a writable rvalue "
                   "reference to the same class (SPEC.md STORAGE-007, STORAGE-008)";
    }
    // A parameter a reference member is bound to is neither read nor written
    // by the constructor, whatever it designates (SPEC.md CLASS-044).
    const std::vector<BoundMember> followed = bound_members(record, &known);
    std::vector<std::uint32_t> binding;
    if (!followed.empty()) {
        if (transfer || clang_Cursor_isNull(clang_getCursorDefinition(constructor)) != 0) {
            return "its class holds a reference member, which only a constructor defined in this unit that is no "
                   "copy and no move binds (SPEC.md CLASS-044)";
        }
        std::expected<std::vector<std::uint32_t>, std::string> bound =
            bound_parameters(clang_getCursorDefinition(constructor), followed);
        if (!bound) {
            return bound.error();
        }
        binding = std::move(*bound);
    }
    const std::vector<CXCursor> taken = parameters_of(constructor);
    for (std::size_t position = 0; position < taken.size(); ++position) {
        const CXCursor parameter = taken[position];
        const CXType written = clang_getCursorType(parameter);
        if (std::ranges::contains(binding, static_cast<std::uint32_t>(position))) {
            continue;
        }
        if (!transfer && !takes_parameter(written, known)) {
            return "its parameter '" + take(clang_getCursorSpelling(parameter)) + "' has type '" +
                   take(clang_getTypeSpelling(written)) +
                   "', and a verified constructor takes scalars, records, arrays and library sums by value or by "
                   "reference to const only (SPEC.md CLASS-015)";
        }
    }
    if (effectful_base_construction(record) && clang_Cursor_isNull(clang_getCursorDefinition(constructor)))
        return "its base construction needs a local resolved definition";
    const CXCursor definition = clang_getCursorDefinition(constructor);
    const bool defined = clang_Cursor_isNull(definition) == 0;
    const auto parts = defined ? constructor_parts(definition) : std::expected<ConstructorParts, std::string>{};
    if (!parts)
        return parts.error();
    if (auto untracked = untracked_members(record, "", 0, defined ? &*parts : nullptr, &followed)) {
        return "its class's " + *untracked;
    }
    // The object's places are exactly the leaves a local of its class has, so
    // a caller tracks the object it constructs as the constructor did.
    // A class whose destructor is user code is modeled where a local of it
    // is destroyed (destructions.cpp); its places are its members here.
    const Type model = convert_type(record, 0, ReferenceModel::Opaque, &known, DestructorModel::Scoped);
    std::vector<std::vector<PlaceStep>> paths;
    bool agrees = (receiver.leaves.empty() && record_fields(record).size() == followed.size()) ||
                  (aggregates::structural(model) && aggregates::leaf_paths(model, {}, paths) &&
                   paths.size() == receiver.leaves.size());
    for (std::size_t leaf = 0; agrees && leaf < paths.size(); ++leaf) {
        agrees = paths[leaf] == receiver.leaves[leaf].path;
    }
    if (!agrees) {
        // An empty member has no scalar leaf. Diagnose its use before
        // construction even when the object cannot be assembled as a value.
        const auto fields = record_fields(record);
        for (const MemberInitializer& member : parts->members) {
            for (std::size_t index = 0; index < fields.size(); ++index) {
                if (clang_equalCursors(fields[index], member.field) != 0) {
                    if (auto reason = premature_member_use(member.value, index, receiver)) {
                        return reason;
                    }
                }
            }
        }
        return std::string("its class has members this implementation does not track as places of the object");
    }
    if (!defined)
        return std::nullopt;
    if (!parts->delegation) {
        for (const auto base : bases_of(record)) {
            const auto type = clang_getCanonicalType(clang_getCursorType(base));
            if ((user_constructor(type) || effectful_base_construction(type)) &&
                std::ranges::none_of(parts->bases, [&](const BaseInitializer& init) {
                    return init.call.has_value() && clang_equalTypes(init.type, type);
                }))
                return "its base '" + take(clang_getTypeSpelling(type)) +
                       "' is constructed by a constructor of the program's that is not resolved: name it in the "
                       "mem-initializers, or give the class one verified default constructor (SPEC.md CLASS-019)";
        }
    }
    // The plan resolves a provided constructor before trying aggregate initialization.
    for (const MemberInitializer& member : parts->members) {
        const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(member.field)).kind;
        if (member.call)
            continue;
        if ((kind == CXType_Record || kind == CXType_ConstantArray) &&
            clang_Cursor_isNull(aggregates::braced_list(member.value)) != 0 &&
            (kind != CXType_Record ||
             (!implicitly_value_initializes(member.value) && !aggregates::initializes_whole(member.value)))) {
            return "its mem-initializer of member '" + take(clang_getCursorSpelling(member.field)) +
                   "', of class or array type, is neither a braced list, a value of its class nor implicit "
                   "value-initialization";
        }
    }
    Refused refused{clang_CXXRecord_isAbstract(receiver.record) != 0, /*constructs=*/true, std::nullopt};
    clang_visitChildren(definition, refuse_inside, &refused);
    // Default member expressions live in the class declaration, not the
    // constructor cursor. Scan the ones actually selected by C++ as well;
    // otherwise an initializer could reach a pure virtual function of the class.
    const std::vector<CXCursor> fields = record_fields(record);
    const std::vector<bool> based = called_base_fields(record, *parts, fields.size());
    for (std::size_t index = 0; index < fields.size(); ++index) {
        const CXCursor field = fields[index];
        // Delegation runs the target's selected initializers exactly once, and
        // a base's constructor those of the base's members; this constructor
        // does not select its own defaults there.
        if (parts->delegation || based[index] || refused.reason || !has_default_member_initializer(field) ||
            constant_member_initializer(field, convert_type(clang_getCursorType(field))) ||
            std::ranges::any_of(parts->members, [&](const MemberInitializer& member) {
                return clang_equalCursors(member.field, field) != 0;
            }))
            continue;
        const auto initializer = default_member_expression(field);
        if (!initializer)
            return "a selected default initializer has no resolved expression";
        if (refuse_inside(*initializer, field, &refused) != CXChildVisit_Break)
            clang_visitChildren(*initializer, refuse_inside, &refused);
    }
    return refused.reason;
}

std::optional<std::string> destructor_refusal(CXCursor destructor) {
    const CXCursor definition = clang_getCursorDefinition(destructor);
    if (clang_Cursor_isNull(definition) != 0) {
        return std::nullopt;
    }
    Refused refused{clang_CXXRecord_isAbstract(enclosing_record(definition)) != 0, /*constructs=*/false, std::nullopt};
    clang_visitChildren(definition, refuse_inside, &refused);
    return refused.reason;
}

bool designates_apart(CXCursor parameter, CXType record) {
    // A modeled special member takes one live source on entry. Its
    // only admitted call constructs a different automatic object whose
    // storage is fresh (lower_constructed). Neither a subobject nor a
    // reference to the destination can serve as that source.
    const auto owner = clang_getCursorSemanticParent(parameter);
    if (clang_getCursorKind(owner) == CXCursor_Constructor &&
        (clang_CXXConstructor_isCopyConstructor(owner) || clang_CXXConstructor_isMoveConstructor(owner)) &&
        clang_Cursor_getNumArguments(owner) == 1)
        return true;
    const CXType designated = clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(parameter)));
    return clang_Type_getSizeOf(designated) > 1 && !holds_object_of(designated, record, 0);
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
        clang_CXXConstructor_isMoveConstructor(constructor) != 0 || clang_CXXMethod_isDefaulted(constructor) != 0 ||
        is_product_type(clang_getCursorType(construction))) {
        return std::nullopt;
    }
    return construction;
}

} // namespace cppl::clangbridge::detail
