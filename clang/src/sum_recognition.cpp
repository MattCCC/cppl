#include "sum_recognition.hpp"

#include "access.hpp"
#include "call_objects.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "places.hpp"
#include "sum_types.hpp"
#include "types.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

namespace {

using K = source::RepresentationKind;

// Whether `declaration` is declared in namespace `std` itself, inline
// namespaces being transparent.
bool in_std(CXCursor declaration) {
    CXCursor parent = bridge::enclosing_scope(declaration);
    while (clang_getCursorKind(parent) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(parent) != 0) {
        parent = bridge::enclosing_scope(parent);
    }
    return clang_getCursorKind(parent) == CXCursor_Namespace && take(clang_getCursorSpelling(parent)) == "std" &&
           clang_getCursorKind(bridge::enclosing_scope(parent)) == CXCursor_TranslationUnit;
}

} // namespace

namespace sums {

// For a nested comparison only library operators and built-in scalar
// comparisons may be involved. A user-defined class or enumeration could
// introduce its own operator through argument-dependent lookup.
bool comparable_composite(const Type& type, CXType written, unsigned depth) {
    const CXType native = clang_getCanonicalType(written);
    if (depth > kMaxPlaceDepth || native.kind == CXType_Invalid || clang_isVolatileQualifiedType(native) != 0)
        return false;
    if (depth > 0 && scalar_type(type))
        return native.kind != CXType_Enum && native.kind != CXType_Record && native.kind != CXType_LValueReference &&
               native.kind != CXType_RValueReference;
    if (depth > 0 && native.kind == CXType_Void)
        return true;
    const K kind = type.representation.kind;
    const bool sum = source::is_sum(kind);
    if ((!sum && !source::is_product(kind) && kind != K::StdArray) || native.kind != CXType_Record ||
        type.projections.empty() || !type.representation.rejection.empty() || (depth == 0 && !modeled_payload(type)))
        return false;
    const CXCursor declaration = clang_getTypeDeclaration(native);
    if (library_kind(declaration) != kind || clang_Location_isInSystemHeader(clang_getCursorLocation(declaration)) == 0)
        return false;
    const std::size_t first = sum ? 1 : 0;
    for (std::size_t index = first; index < type.projections.size(); ++index) {
        const auto argument = kind == K::StdArray ? 0U : static_cast<unsigned>(index - first);
        if (!comparable_composite(type.projections[index], clang_Type_getTemplateArgumentAsType(native, argument),
                                  depth + 1))
            return false;
    }
    return true;
}

// The object type an expression or a reference to one has, canonical and
// without its qualifiers.
CXType value_type(CXType type) {
    CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference) {
        canonical = clang_getCanonicalType(clang_getPointeeType(canonical));
    }
    return clang_getUnqualifiedType(canonical);
}

// Whether `type` is the class `name` of namespace `std` itself, such as
// `std::nullopt_t`, by declaration identity.
bool is_standard_class(CXType type, std::string_view name) {
    const CXCursor declaration = clang_getTypeDeclaration(value_type(type));
    return clang_Cursor_isNull(declaration) == 0 && take(clang_getCursorSpelling(declaration)) == name &&
           in_std(declaration);
}

// Type-named alternatives retain their cv-qualification. Exactly one
// position must match (STDMODEL-004).
static std::optional<std::uint32_t> unique_alternative(CXType variant, CXType wanted) {
    const CXType target = clang_getCanonicalType(wanted);
    const int count = clang_Type_getNumTemplateArguments(variant);
    std::optional<std::uint32_t> found;
    for (int position = 0; position < count; ++position) {
        const CXType alternative =
            clang_getCanonicalType(clang_Type_getTemplateArgumentAsType(variant, static_cast<unsigned>(position)));
        if (clang_equalTypes(alternative, target) != 0) {
            if (found.has_value()) {
                return std::nullopt;
            }
            found = static_cast<std::uint32_t>(position) + 1;
        }
    }
    return found;
}

// A converting construction or assignment requires an identity conversion
// to exactly one alternative (C++ [variant.ctor], [over.ics.rank]).
std::optional<std::uint32_t> alternative_of(CXType variant, CXType wanted) {
    return unique_alternative(variant, value_type(wanted));
}

// An emplace specialization returns exactly the selected alternative by
// reference. With repeated types libclang may expose the index only on the
// resolved member expression. Require its non-type template parameter,
// the object followed by a single constant argument, and a matching result.
std::optional<std::uint32_t> emplaced_alternative(const SumCall& call, CXCursor cursor) {
    const CXType result = clang_getCanonicalType(clang_getCursorResultType(call.callee));
    if (result.kind != CXType_LValueReference)
        return std::nullopt;
    const CXType payload = clang_getCanonicalType(clang_getPointeeType(result));
    if (const auto unique = unique_alternative(call.written, payload))
        return unique;
    const auto parameters = children_of(clang_getSpecializedCursorTemplate(call.callee));
    const auto children = children_of(cursor);
    if (parameters.empty() || clang_getCursorKind(parameters.front()) != CXCursor_NonTypeTemplateParameter ||
        children.empty() || clang_getCursorKind(children.front()) != CXCursor_MemberRefExpr ||
        clang_equalCursors(clang_getCursorReferenced(children.front()), call.callee) == 0)
        return std::nullopt;
    // The index is no operand of the member expression (SPEC.md EXPR-031).
    const auto member = bridge::written_children_of(children.front());
    if (member.size() != 2 || clang_equalCursors(member.front(), call.object) == 0)
        return std::nullopt;
    const auto index = constant_index_of(member.back());
    const int count = clang_Type_getNumTemplateArguments(call.written);
    if (!index || count < 0 || *index >= static_cast<unsigned>(count))
        return std::nullopt;
    const CXType selected = clang_getCanonicalType(clang_Type_getTemplateArgumentAsType(call.written, *index));
    if (clang_equalTypes(selected, payload) == 0)
        return std::nullopt;
    return *index + 1;
}

// The payload position the first template argument of `callee` names: the
// index of `std::get<I>` and `emplace<I>`, or the type of `std::get<T>`,
// `emplace<T>` and `std::holds_alternative<T>`, which C++ requires to occur
// exactly once among the alternatives.
std::optional<std::uint32_t> named_alternative(CXCursor callee, CXType variant) {
    if (clang_Cursor_getNumTemplateArguments(callee) < 1) {
        return std::nullopt;
    }
    const int count = clang_Type_getNumTemplateArguments(variant);
    switch (clang_Cursor_getTemplateArgumentKind(callee, 0)) {
        case CXTemplateArgumentKind_Integral: {
            const unsigned long long index = clang_Cursor_getTemplateArgumentUnsignedValue(callee, 0);
            if (count < 0 || index >= static_cast<unsigned long long>(count)) {
                return std::nullopt;
            }
            return static_cast<std::uint32_t>(index) + 1;
        }
        case CXTemplateArgumentKind_Type:
            return unique_alternative(variant, clang_Cursor_getTemplateArgumentType(callee, 0));
        default:
            return std::nullopt;
    }
}

// The payload position an access of `call` names: `*o`, `o.value()` and, for the
// `o->` of a member access, `arrow`, of an optional or an expected; `e.error()`
// of an expected; and `std::get<i>` and `std::get<T>` of a variant.
std::optional<std::uint32_t> named_payload(const SumCall& call, bool arrow) {
    if (call.constructor || !call.arguments.empty()) {
        return std::nullopt;
    }
    const K family = call.type.representation.kind;
    if (family == K::Variant) {
        return call.name == "get" ? named_alternative(call.callee, call.written) : std::nullopt;
    }
    if (call.name == "operator*" || call.name == "value" || (arrow && call.name == "operator->")) {
        return 1;
    }
    return family == K::Expected && call.name == "error" ? std::optional<std::uint32_t>{2} : std::nullopt;
}

} // namespace sums

using sums::is_standard_class;
using sums::named_payload;
using sums::unique_alternative;
using sums::value_type;

namespace {

K sum_kind(CXType type) {
    if (type.kind != CXType_Record) {
        return K::None;
    }
    const K kind = library_kind(clang_getTypeDeclaration(type));
    return source::is_sum(kind) ? kind : K::None;
}

// The payload a construction in place names by its first argument: the value of
// an optional or an expected for `std::in_place`, the alternative for
// `std::in_place_index<I>` and `std::in_place_type<T>`, and the error for
// `std::unexpect`. Each is a class of the library, known by identity.
std::optional<std::uint32_t> named_in_place(CXType given, K family, CXType written) {
    if (family == K::Variant) {
        if (is_standard_template(given, "in_place_index_t")) {
            const CXCursor named = clang_getTypeDeclaration(given);
            const int count = clang_Type_getNumTemplateArguments(written);
            if (clang_Cursor_getTemplateArgumentKind(named, 0) != CXTemplateArgumentKind_Integral || count < 0) {
                return std::nullopt;
            }
            const unsigned long long index = clang_Cursor_getTemplateArgumentUnsignedValue(named, 0);
            return index < static_cast<unsigned long long>(count)
                       ? std::optional<std::uint32_t>{static_cast<std::uint32_t>(index) + 1}
                       : std::nullopt;
        }
        return is_standard_template(given, "in_place_type_t")
                   ? unique_alternative(written, clang_Type_getTemplateArgumentAsType(given, 0))
                   : std::nullopt;
    }
    if (is_standard_class(given, "in_place_t")) {
        return 1;
    }
    return family == K::Expected && is_standard_class(given, "unexpect_t") ? std::optional<std::uint32_t>{2}
                                                                           : std::nullopt;
}

} // namespace

std::optional<SumCall> sum_call(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    const CXCursorKind kind = clang_getCursorKind(callee);
    const int count = clang_Cursor_getNumArguments(cursor);
    if (count < 0) {
        return std::nullopt;
    }
    SumCall call;
    call.callee = callee;
    call.name = take(clang_getCursorSpelling(callee));
    unsigned first = 0;
    CXType operated{CXType_Invalid, {nullptr, nullptr}};
    if (kind == CXCursor_Constructor) {
        call.constructor = true;
        operated = clang_getCursorType(cursor);
    } else if (kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction) {
        // An operator's object is its first argument; any other member call
        // names its method through a member reference to the object.
        const std::vector<CXCursor> children = children_of(cursor);
        if (children.empty()) {
            return std::nullopt;
        }
        if (clang_getCursorKind(children.front()) == CXCursor_MemberRefExpr &&
            clang_equalCursors(clang_getCursorReferenced(children.front()), callee) != 0) {
            // An explicit template argument list, as in `emplace<0>`, is no
            // part of the object.
            const std::optional<CXCursor> object = accessed_object(children.front());
            if (!object.has_value() || clang_Cursor_isNull(*object) != 0) {
                return std::nullopt;
            }
            call.object = *object;
        } else {
            if (count < 1) {
                return std::nullopt;
            }
            call.object = clang_Cursor_getArgument(cursor, 0);
            first = 1;
        }
        operated = clang_getCursorType(call.object);
        // SPEC: STDMODEL-003. libc++ can expose has_value and reset with
        // using-declarations. Clang then converts the implicit object to
        // a library base. Require the original receiver to be the public
        // optional itself and leave explicit casts and user types alone.
        if (kind == CXCursor_CXXMethod && count == 0 && (call.name == "has_value" || call.name == "reset") &&
            clang_CXXMethod_isStatic(callee) == 0 && clang_getCursorKind(call.object) == CXCursor_UnexposedExpr &&
            clang_Location_isInSystemHeader(clang_getCursorLocation(callee)) != 0 &&
            in_std(clang_getCursorSemanticParent(callee)) && sum_kind(value_type(operated)) == K::None) {
            const auto receiver = strip_parens(call.object);
            const auto type = value_type(clang_getCursorType(receiver));
            if (sum_kind(type) == K::Optional &&
                clang_Location_isInSystemHeader(clang_getCursorLocation(clang_getTypeDeclaration(type))) != 0) {
                call.object = receiver;
                operated = type;
            }
        }
    } else if (kind == CXCursor_FunctionDecl && count >= 1 &&
               (call.name == "get" || call.name == "holds_alternative") && in_std(callee)) {
        call.object = clang_Cursor_getArgument(cursor, 0);
        first = 1;
        operated = clang_getCursorType(call.object);
    } else if (kind == CXCursor_FunctionDecl && count == 2 &&
               (call.name == "operator==" || call.name == "operator!=") && in_std(callee)) {
        // Either side may be the value compared; the other is what it is
        // compared with, and which is written first makes no difference.
        const CXCursor left = clang_Cursor_getArgument(cursor, 0);
        const CXCursor right = clang_Cursor_getArgument(cursor, 1);
        const bool held = sum_kind(value_type(clang_getCursorType(left))) != K::None;
        call.object = held ? left : right;
        call.arguments.push_back(held ? right : left);
        first = 2;
        operated = clang_getCursorType(call.object);
    } else if (kind == CXCursor_FunctionDecl && call.name == "make_optional" && in_std(callee)) {
        call.constructor = true;
        call.in_place = 1;
        operated = clang_getCursorType(cursor);
    } else {
        return std::nullopt;
    }
    call.written = value_type(operated);
    if (sum_kind(call.written) == K::None) {
        return std::nullopt;
    }
    call.type = convert_type(call.written);
    for (unsigned index = first; index < static_cast<unsigned>(count); ++index) {
        call.arguments.push_back(clang_Cursor_getArgument(cursor, index));
    }
    if (call.constructor && !call.in_place.has_value() && !call.arguments.empty()) {
        call.in_place = named_in_place(value_type(clang_getCursorType(call.arguments.front())),
                                       call.type.representation.kind, call.written);
        if (call.in_place.has_value()) {
            call.arguments.erase(call.arguments.begin());
        }
    }
    return call;
}

std::optional<CXCursor> payload_arrow(CXCursor member) {
    const std::vector<CXCursor> children = children_of(member);
    if (clang_getCursorKind(member) != CXCursor_MemberRefExpr || children.size() != 1) {
        return std::nullopt;
    }
    const CXCursor object = strip_parens(children.front());
    const std::optional<SumCall> call = sum_call(object);
    return call.has_value() && call->name == "operator->" ? std::optional<CXCursor>{object} : std::nullopt;
}

std::optional<PayloadAccess> payload_access(CXCursor cursor) {
    const std::optional<CallAccess> access = call_access(cursor);
    if (!access.has_value()) {
        return std::nullopt;
    }
    std::optional<SumCall> call = sum_call(access->call);
    // `o->` is the pointer a member is selected through, and any other name of
    // a payload is the payload itself.
    if (!call.has_value() || access->through_pointer != (call->name == "operator->")) {
        return std::nullopt;
    }
    const std::optional<std::uint32_t> projection = named_payload(*call, access->through_pointer);
    if (!projection.has_value()) {
        return std::nullopt;
    }
    return PayloadAccess{std::move(*call), *projection, access->path};
}

} // namespace cppl::clangbridge::detail
