#include "sum_types.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// `std::optional`, `std::variant` and `std::expected` in a verified body
// (SPEC.md Annex J.3-J.5, STDMODEL-003 to STDMODEL-005).
//
// A value of one of them is one modeled value whose projection 0 is its state
// and each later projection a payload, the signature the case-analysis
// providers split on. Observing the state is a projection. Reading a payload is
// a call of a trusted library summary that owes the payload's state where the
// path reads it, and states the payload read; read in a contract clause, it
// owes that state where the clause would evaluate it. Constructing or writing
// one is a summary stating the state and payload it establishes, written to the
// place through the one write of tracked storage: a new version, so nothing
// known of the payload it held before describes it after. A payload is a
// scalar or a struct of them, which the summaries state member by member. What
// each summary assumes of the library is listed in TRUST.md TCB-LIB-012 to
// TCB-LIB-014.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

using K = source::RepresentationKind;
using Op = source::LibraryOperation;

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

// The object type an expression or a reference to one has, canonical and
// without its qualifiers.
CXType value_type(CXType type) {
    CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference) {
        canonical = clang_getCanonicalType(clang_getPointeeType(canonical));
    }
    return clang_getUnqualifiedType(canonical);
}

K sum_kind(CXType type) {
    if (type.kind != CXType_Record) {
        return K::None;
    }
    const K kind = library_kind(clang_getTypeDeclaration(type));
    return source::is_sum(kind) ? kind : K::None;
}

// Whether `type` is the class `name` of namespace `std` itself, such as
// `std::nullopt_t`, by declaration identity.
bool is_standard_class(CXType type, std::string_view name) {
    const CXCursor declaration = clang_getTypeDeclaration(value_type(type));
    return clang_Cursor_isNull(declaration) == 0 && take(clang_getCursorSpelling(declaration)) == name &&
           in_std(declaration);
}

// The payload position of the one alternative of `variant` whose type is
// exactly `wanted`, when exactly one is. A converting construction or
// assignment selects that alternative: its imaginary function takes the
// argument by an identity conversion, which every other one beats only by
// being identical (C++ [variant.ctor], [over.ics.rank]).
std::optional<std::uint32_t> alternative_of(CXType variant, CXType wanted) {
    const CXType target = value_type(wanted);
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
            return alternative_of(variant, clang_Cursor_getTemplateArgumentType(callee, 0));
        default:
            return std::nullopt;
    }
}

// The value a `std::unexpected` argument is constructed from in place:
// `std::unexpected(e)` or `std::unexpected<E>(e)`.
std::optional<CXCursor> unexpected_operand(CXCursor argument) {
    CXCursor constructed = strip_parens(argument);
    if (clang_getCursorKind(constructed) == CXCursor_CXXFunctionalCastExpr) {
        for (const CXCursor child : children_of(constructed)) {
            if (clang_isExpression(clang_getCursorKind(child)) != 0) {
                constructed = strip_parens(child);
                break;
            }
        }
    }
    if (clang_getCursorKind(constructed) != CXCursor_CallExpr ||
        clang_getCursorKind(clang_getCursorReferenced(constructed)) != CXCursor_Constructor ||
        clang_Cursor_getNumArguments(constructed) != 1 ||
        !is_standard_template(value_type(clang_getCursorType(constructed)), "unexpected")) {
        return std::nullopt;
    }
    const CXCursor operand = clang_Cursor_getArgument(constructed, 0);
    if (is_standard_template(value_type(clang_getCursorType(operand)), "unexpected")) {
        return std::nullopt;
    }
    return operand;
}

// Whether `type` is the value `std::expected<void, E>` holds, which is empty.
bool empty_value(const Type& type) {
    return type.representation.identity == "unit";
}

// The scalars a value of `type` is made of, counted up to the first past the
// most a body tracks.
std::size_t scalar_count(const Type& type, unsigned depth = 0) {
    if (type.kind != TypeKind::Value || depth > kMaxPlaceDepth) {
        return 1;
    }
    std::size_t count = 0;
    for (const Type& member : type.projections) {
        count += scalar_count(member, depth + 1);
        if (count > kMaxTrackedLeaves) {
            break;
        }
    }
    return count;
}

// Whether a payload of `type` is one the summaries state: a scalar, a struct or
// an array whose every member is such a payload, which they state member by
// member, or another case-analysis value of such payloads, stated by its state
// and its payloads (TRUST.md TCB-LIB-012, TCB-LIB-014). A struct the bridge
// models has no user-provided destructor at any depth (`convert_type`), so
// destroying the payload runs no code of the program's.
bool modeled_payload(const Type& type, unsigned depth = 0) {
    if (scalar_type(type) || empty_value(type)) {
        return true;
    }
    const bool held = source::is_sum(type.representation.kind) && type.representation.rejection.empty();
    if (depth > kMaxPlaceDepth || (depth == 0 && scalar_count(type) > kMaxTrackedLeaves) ||
        (!held && !aggregates::structural(type))) {
        return false;
    }
    return std::ranges::all_of(type.projections,
                               [depth](const Type& member) { return modeled_payload(member, depth + 1); });
}

// The C++ type of payload `projection` of `written`: the template argument that
// payload is, in the order of the type's own arguments (C++ [optional],
// [variant], [expected]).
CXType payload_type(CXType written, std::uint32_t projection) {
    return clang_getCanonicalType(clang_Type_getTemplateArgumentAsType(written, static_cast<unsigned>(projection) - 1));
}

// Why a payload of type `payload`, the C++ type `written`, is not one a value of
// the model holds; nothing where it is. A struct payload enters and leaves the
// value through C++'s memberwise copies only (TRUST.md TCB-AGGREGATE-002).
std::optional<std::string> payload_refusal(const Type& payload, CXType written) {
    if (scalar_type(payload) || empty_value(payload)) {
        return std::nullopt;
    }
    if (!modeled_payload(payload)) {
        return "a payload of type '" + payload.spelling +
               "', which is not modeled: only a scalar, or a struct whose members are all such payloads, is";
    }
    for (const aggregates::Copying copying : {aggregates::Copying::Construction, aggregates::Copying::Assignment}) {
        if (std::optional<std::string> copied = aggregates::user_provided_copy(written, copying)) {
            return "a payload of type '" + payload.spelling + "', which is not modeled: " + *copied;
        }
    }
    return std::nullopt;
}

// Whether every payload of a case-analysis type `type`, the C++ type `written`,
// is a modeled payload: a copy of such a value is that value.
bool copied_payloads(const Type& type, CXType written) {
    for (std::size_t position = 1; position < type.projections.size(); ++position) {
        const Type& payload = type.projections[position];
        if (payload_refusal(payload, payload_type(written, static_cast<std::uint32_t>(position))).has_value()) {
            return false;
        }
    }
    return true;
}

// The first payload type of `type`, the C++ type `written`, whose destruction
// may run a destructor the program provides, which replacing the payload held
// would run (SPEC.md CLASS-020).
std::optional<std::string> destroyed_payload(const Type& type, CXType written) {
    for (std::size_t position = 1; position < type.projections.size(); ++position) {
        if (destroys_program_object(payload_type(written, static_cast<std::uint32_t>(position)))) {
            return type.projections[position].spelling;
        }
    }
    return std::nullopt;
}

// `value` converted to `payload` as an initialization converts it (C++
// [dcl.init], [conv]): between scalar types, the conversion between them, which
// owes what any conversion owes where its target may not hold the value
// (SPEC.md ARITH-008, FLOAT-003). As it is where it is that
// payload already, or where its conversion is not modeled.
Expr converted_payload(Expr value, const Type& payload, CXCursor cursor) {
    if (!scalar_type(payload) || !scalar_type(value.type)) {
        return value;
    }
    std::optional<Expr> converted = scalar_conversion(value, payload, cursor);
    return converted.has_value() ? std::move(*converted) : value;
}

// The error `constructed`, a `std::unexpected<G>` constructed from `value`,
// holds: `value` converted to `G`, which is what an expected reads, not the value
// it was constructed from (C++ [expected.un.cons]).
Expr held_error(CXCursor constructed, Expr value) {
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    const Type error =
        convert_type(clang_Type_getTemplateArgumentAsType(value_type(clang_getCursorType(constructed)), 0));
    Expr held = converted_payload(std::move(value), error, constructed);
    if (same_modeled_value(error, held.type)) {
        return held;
    }
    return unsupported_expression(constructed, "a std::unexpected holding '" + error.spelling + "' is constructed from '" +
                                                   held.type.spelling + "', a conversion that is not modeled");
}

// `value` as the type of an integer or `bool` payload it is compared with,
// where that is the type C++ compares them at (C++ [expr.arith.conv]); nothing
// where they are compared at another.
std::optional<Expr> compared_payload(Expr value, const Type& payload, std::uint16_t int_width, CXCursor cursor) {
    if (same_modeled_value(payload, value.type)) {
        return value;
    }
    const bool enumeration =
        payload.representation.kind == K::ScopedEnum || value.type.representation.kind == K::ScopedEnum;
    if (!integral(payload) || !integral(value.type) || enumeration || int_width == 0 || payload.width < int_width) {
        return std::nullopt;
    }
    // The wider type, or of two as wide the unsigned one.
    const bool held = payload.is_signed && !value.type.is_signed ? value.type.width < payload.width
                                                                 : value.type.width <= payload.width;
    if (!held) {
        return std::nullopt;
    }
    Type converted = payload;
    converted.refinements.clear();
    converted.bit_width = 0;
    return integral_conversion(std::move(value), std::move(converted), cursor, false);
}

// A construction or write of `call`'s value holding `value` as payload
// `projection`: the summary stating that state and that payload (TRUST.md
// TCB-LIB-014).
Expr emplace_payload(const SumCall& call, std::uint32_t projection, Expr value, CXCursor cursor) {
    const K family = call.type.representation.kind;
    const std::string qualified = library_name(family, call.constructor ? std::string("constructor") : call.name);
    if (projection == 0 || projection >= call.type.projections.size()) {
        return unsupported_expression(cursor,
                                      "'" + qualified + "' establishes a payload outside the resolved signature");
    }
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    const Type& payload = call.type.projections[projection];
    if (const std::optional<std::string> refused = payload_refusal(payload, payload_type(call.written, projection))) {
        return unsupported_expression(cursor,
                                      "'" + qualified + "' establishes " + *refused + " (TRUST.md TCB-LIB-014)");
    }
    // A converting construction, an assignment and `emplace` initialize the
    // payload from the value given (C++ [optional.ctor], [optional.assign],
    // [expected.object.cons], [variant.mod]). A variant's alternative chosen
    // by a conversion is refused where it is chosen.
    value = converted_payload(std::move(value), payload, cursor);
    if (!same_modeled_value(payload, value.type)) {
        return unsupported_expression(cursor, "'" + qualified + "' is given '" + value.type.spelling +
                                                  "' for a payload of type '" + payload.spelling +
                                                  "', a conversion that is not modeled");
    }
    return library_call({family, Op::Emplace, projection}, call.type, qualified, {std::move(value)}, call.type, cursor);
}

// Whether the class `type` is an aggregate whose members parentheses initialize
// in order (C++20 [dcl.init.general]): it declares no constructor, derives from
// no class, and keeps no member from its users ([dcl.init.aggr]).
bool parenthesized_aggregate(CXType type) {
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(type));
    if (clang_Cursor_isNull(definition) != 0) {
        return false;
    }
    const std::vector<CXCursor> members = bridge::class_members(definition);
    return std::ranges::none_of(members, [](CXCursor member) {
        const CXCursorKind kind = clang_getCursorKind(member);
        return kind == CXCursor_Constructor || kind == CXCursor_CXXBaseSpecifier ||
               (kind == CXCursor_FunctionTemplate && clang_getTemplateCursorKind(member) == CXCursor_Constructor) ||
               (kind == CXCursor_FieldDecl && clang_getCXXAccessSpecifier(member) != CX_CXXPublic);
    });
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
                   ? alternative_of(written, clang_Type_getTemplateArgumentAsType(given, 0))
                   : std::nullopt;
    }
    if (is_standard_class(given, "in_place_t")) {
        return 1;
    }
    return family == K::Expected && is_standard_class(given, "unexpect_t") ? std::optional<std::uint32_t>{2}
                                                                           : std::nullopt;
}

} // namespace

CXCursor braced_payload(const SumCall& call) {
    if (!call.constructor || call.arguments.size() != 1) {
        return clang_getNullCursor();
    }
    const CXCursor list = aggregates::braced_list(strip_parens(aggregates::copied_value(call.arguments.front())));
    if (clang_Cursor_isNull(list) != 0 || !aggregates::structural(convert_type(clang_getCursorType(list)))) {
        return clang_getNullCursor();
    }
    return list;
}

Expr braced_construction(const SumCall& call, CXCursor list, Expr value, CXCursor cursor) {
    // The payload a struct converts to is the value of an optional or an
    // expected, and the one alternative of a variant of exactly its type.
    const std::optional<std::uint32_t> projection = call.type.representation.kind == K::Variant
                                                        ? alternative_of(call.written, clang_getCursorType(list))
                                                        : std::optional<std::uint32_t>{1};
    if (!projection.has_value()) {
        return unsupported_expression(cursor, "the braced list given to '" + call.type.spelling +
                                                  "' is not exactly one alternative of it");
    }
    return emplace_payload(call, *projection, std::move(value), cursor);
}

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
            // The object is the member reference's first child; an explicit
            // template argument list, as in `emplace<0>`, follows it.
            const std::vector<CXCursor> member = children_of(children.front());
            if (member.empty() || clang_isExpression(clang_getCursorKind(member.front())) == 0) {
                return std::nullopt;
            }
            call.object = member.front();
        } else {
            if (count < 1) {
                return std::nullopt;
            }
            call.object = clang_Cursor_getArgument(cursor, 0);
            first = 1;
        }
        operated = clang_getCursorType(call.object);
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

namespace {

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

// Whether the program may apply a function `name` of its own, such as
// `operator==` or `swap`, to values of the class or enumeration `type`, which
// the library would then call for two payloads: one taking that type, or one of
// its name, or a template, declared anywhere but in a namespace of the library's
// in a system header.
bool overloads(CXType type, std::string_view name) {
    struct Search {
        CXType type;
        std::string spelled;
        std::string_view name;
        bool found = false;
    };
    const CXCursor declaration = clang_getTypeDeclaration(value_type(type));
    Search search{value_type(type), take(clang_getCursorSpelling(declaration)), name};
    clang_visitChildren(
        clang_getTranslationUnitCursor(clang_Cursor_getTranslationUnit(declaration)),
        [](CXCursor cursor, CXCursor, CXClientData data) {
            auto& state = *static_cast<Search*>(data);
            switch (clang_getCursorKind(cursor)) {
                case CXCursor_Namespace: {
                    const std::string spelled = take(clang_getCursorSpelling(cursor));
                    const bool library = spelled == "std" || spelled.starts_with("__");
                    return library && clang_Location_isInSystemHeader(clang_getCursorLocation(cursor)) != 0
                               ? CXChildVisit_Continue
                               : CXChildVisit_Recurse;
                }
                case CXCursor_LinkageSpec:
                case CXCursor_UnexposedDecl:
                case CXCursor_StructDecl:
                case CXCursor_ClassDecl:
                case CXCursor_UnionDecl:
                case CXCursor_ClassTemplate:
                case CXCursor_ClassTemplatePartialSpecialization:
                case CXCursor_FriendDecl:
                    return CXChildVisit_Recurse;
                case CXCursor_FunctionTemplate:
                    state.found = take(clang_getCursorSpelling(cursor)) == state.name;
                    break;
                case CXCursor_FunctionDecl:
                    if (take(clang_getCursorSpelling(cursor)) == state.name) {
                        for (int index = 0; index < clang_Cursor_getNumArguments(cursor); ++index) {
                            // In a class template, a friend's parameter is of a
                            // type that depends on it, such as a member
                            // enumeration its specialization declares anew.
                            const CXType parameter = value_type(
                                clang_getCursorType(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index))));
                            state.found = state.found || clang_equalTypes(parameter, state.type) != 0 ||
                                          parameter.kind == CXType_Unexposed ||
                                          (parameter.kind == state.type.kind &&
                                           take(clang_getCursorSpelling(clang_getTypeDeclaration(parameter))) ==
                                               state.spelled);
                        }
                    }
                    break;
                default:
                    break;
            }
            return state.found ? CXChildVisit_Break : CXChildVisit_Continue;
        },
        &search);
    return search.found;
}

// Whether comparing two values of the enumeration `type` may call an operator
// the program declares. `a != b` of two optionals or variants compares their
// payloads with `!=`, and every other comparison with `==` (C++
// [optional.relops], [variant.relops], [expected.object.eq]).
bool compared_by_program(CXType type) {
    return overloads(type, "operator==") || overloads(type, "operator!=");
}

// Whether exchanging two values of `type` may call a `swap` the program
// declares, which the library finds for a class or an enumeration it holds, at
// any depth, before its own (C++ [swappable.requirements]).
bool swaps_with_program(CXType type, unsigned depth = 0) {
    const CXType value = value_type(type);
    if (depth > kMaxPlaceDepth) {
        return true;
    }
    if (value.kind == CXType_ConstantArray) {
        return swaps_with_program(clang_getArrayElementType(value), depth + 1);
    }
    if (value.kind != CXType_Record && value.kind != CXType_Enum) {
        return false;
    }
    const K family = value.kind == CXType_Record ? library_kind(clang_getTypeDeclaration(value)) : K::None;
    if (!source::is_sum(family) && family != K::StdArray) {
        return overloads(value, "swap");
    }
    for (int position = 0; position < clang_Type_getNumTemplateArguments(value); ++position) {
        const CXType held = clang_Type_getTemplateArgumentAsType(value, static_cast<unsigned>(position));
        if (held.kind != CXType_Invalid && swaps_with_program(held, depth + 1)) {
            return true;
        }
    }
    return false;
}

// `a == b` and `a != b`, where `a` is a case-analysis value and `b` is
// `std::nullopt`, a payload, an error, or another value of its type (C++
// [optional.relops], [optional.nullops], [optional.comp.with.t],
// [variant.relops], [expected.object.eq]). A comparison owes nothing, and its
// summary states what it answers for each state (TRUST.md TCB-LIB-013).
Expr sum_comparison(const SumCall& call, Expr subject, CXCursor cursor, const Signature& signature,
                    const Locals& locals, unsigned depth) {
    const K family = call.type.representation.kind;
    const std::string qualified = library_name(family, call.name);
    const source::SourceLocation location = presumed_location(clang_getCursorLocation(cursor));
    const Type answer = convert_type(clang_getCursorType(cursor));
    const auto negated = [&](Expr value) {
        Expr opposite;
        opposite.type = answer;
        opposite.location = location;
        opposite.node = Negation{{std::move(value)}};
        return opposite;
    };
    const bool equality = call.name == "operator==";
    const CXCursor compared = call.arguments.front();
    const CXType given = value_type(clang_getCursorType(compared));
    if (family == K::Optional && is_standard_class(given, "nullopt_t")) {
        Expr engaged;
        engaged.type = subject.type.projections.front();
        engaged.location = location;
        engaged.node = Projection{0, {std::move(subject)}};
        return equality ? negated(std::move(engaged)) : engaged;
    }
    const Type container = subject.type;
    const auto comparable = [&](std::size_t position) {
        const Type& payload = container.projections[position];
        return (payload.kind == TypeKind::Int || payload.kind == TypeKind::Bool) &&
               (payload.representation.kind != K::ScopedEnum ||
                !compared_by_program(payload_type(call.written, static_cast<std::uint32_t>(position))));
    };
    const auto refused = [&](const Type& payload) {
        return unsupported_expression(cursor, "'" + qualified + "' compares a payload of type '" + payload.spelling +
                                                  "', which is modeled only for integers, 'bool' and enumerations "
                                                  "the program declares no 'operator==' or '!=' of (TRUST.md TCB-LIB-013)");
    };
    if (clang_equalTypes(given, call.written) != 0) {
        for (std::size_t position = 1; position < container.projections.size(); ++position) {
            const Type& payload = container.projections[position];
            if (!comparable(position) && !empty_value(payload)) {
                return refused(payload);
            }
        }
        Expr other = build_expression(compared, signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(other.node)) {
            return other;
        }
        if (!same_modeled_value(container, other.type)) {
            return unsupported_expression(cursor,
                                          "the value '" + qualified + "' compares with is not one this body models");
        }
        Expr same = library_call({family, Op::SameValue, 0}, container, qualified,
                                 {std::move(subject), std::move(other)}, answer, cursor);
        return equality ? same : negated(std::move(same));
    }
    CXCursor operand = compared;
    std::uint32_t projection = 1;
    if (family == K::Expected && is_standard_template(given, "unexpected")) {
        const std::optional<CXCursor> error = unexpected_operand(compared);
        if (!error.has_value()) {
            return unsupported_expression(cursor, "an error is compared only with a std::unexpected constructed from "
                                                  "its value where it is used");
        }
        operand = *error;
        projection = 2;
    }
    if (family == K::Variant || projection >= container.projections.size()) {
        return unsupported_expression(cursor, "'" + qualified + "' compares '" + call.type.spelling + "' with '" +
                                                  take(clang_getTypeSpelling(given)) + "', which is not modeled");
    }
    const Type payload = container.projections[projection];
    if (!comparable(projection)) {
        return refused(payload);
    }
    Expr value = build_expression(operand, signature, locals, depth + 1);
    if (projection == 2) {
        value = held_error(compared, std::move(value));
    }
    if (std::holds_alternative<Unsupported>(value.node)) {
        return value;
    }
    const std::string written = value.type.spelling;
    std::optional<Expr> at_payload = compared_payload(std::move(value), payload, signature.int_width, cursor);
    if (!at_payload.has_value()) {
        return unsupported_expression(cursor, "'" + qualified + "' compares a payload of type '" + payload.spelling +
                                                  "' with '" + written +
                                                  "' at another type than the payload's, which is not modeled");
    }
    Expr holds = library_call({family, Op::HoldsValue, projection}, container, qualified,
                              {std::move(subject), std::move(*at_payload)}, answer, cursor);
    return equality ? holds : negated(std::move(holds));
}

} // namespace

bool is_sum_write(const SumCall& call) {
    return !call.constructor &&
           (call.name == "operator=" || call.name == "emplace" || call.name == "reset" || call.name == "swap");
}

namespace {

// `arrow` is whether the call is the `o->` of a member access, the one place its
// pointer is read as the payload it designates.
Expr sum_read(const SumCall& call, CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth,
              bool arrow) {
    const K family = call.type.representation.kind;
    const std::string qualified = library_name(family, call.name);
    const std::string model(source::describe_model(family));
    if (call.constructor) {
        return sum_value(call, cursor, signature, locals, depth);
    }
    if (is_sum_write(call)) {
        return unsupported_expression(cursor, "'" + qualified +
                                                  "' is modeled only as a statement of its own, which establishes "
                                                  "the new state of the value it writes (SPEC.md STDMODEL-003 to "
                                                  "STDMODEL-005)");
    }
    if (!call.type.representation.rejection.empty()) {
        return unsupported_expression(cursor, "'" + call.type.spelling +
                                                  "' is not modeled: " + call.type.representation.rejection);
    }
    Expr subject = build_expression(call.object, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(subject.node)) {
        return subject;
    }
    if (subject.type.representation.kind != family || subject.type.projections.empty()) {
        return unsupported_expression(cursor, "the value '" + qualified + "' operates on is not one this body models");
    }
    const source::SourceLocation location = presumed_location(clang_getCursorLocation(cursor));
    const auto observed_state = [&]() {
        Expr state;
        state.type = subject.type.projections.front();
        state.location = location;
        state.node = Projection{0, {subject}};
        return state;
    };
    const bool optional_like = family == K::Optional || family == K::Expected;

    if (call.name == "operator==" || call.name == "operator!=") {
        return sum_comparison(call, std::move(subject), cursor, signature, locals, depth);
    }

    // A payload where it is held, or else the value given, which is evaluated
    // either way (C++ [optional.observe], [expected.object.obs]).
    if (optional_like && call.arguments.size() == 1 &&
        (call.name == "value_or" || (family == K::Expected && call.name == "error_or"))) {
        const std::uint32_t either = call.name == "value_or" ? 1 : 2;
        const Type container = subject.type;
        if (either >= container.projections.size()) {
            return unsupported_expression(cursor, "'" + qualified + "' reads a payload outside the resolved signature");
        }
        const Type payload = container.projections[either];
        if (const std::optional<std::string> refused = payload_refusal(payload, payload_type(call.written, either))) {
            return unsupported_expression(cursor, "'" + qualified + "' reads " + *refused + " (TRUST.md TCB-LIB-012)");
        }
        Expr value =
            converted_payload(build_expression(call.arguments.front(), signature, locals, depth + 1), payload, cursor);
        if (std::holds_alternative<Unsupported>(value.node)) {
            return value;
        }
        if (!same_modeled_value(payload, value.type) || empty_value(payload)) {
            return unsupported_expression(cursor, "'" + qualified + "' is given '" + value.type.spelling +
                                                      "' for a payload of type '" + payload.spelling +
                                                      "', a conversion that is not modeled");
        }
        return library_call({family, Op::ValueOr, either}, container, qualified, {std::move(subject), std::move(value)},
                            payload, cursor);
    }

    // The state observations: `has_value()` and the contextual conversion to
    // `bool` of an optional or an expected, a variant's `index()`, and
    // `std::holds_alternative<T>`, which is `index() == i` for the one
    // alternative `i` of type `T` (TRUST.md TCB-LIB-013).
    if (call.arguments.empty() && ((optional_like && (call.name == "has_value" || call.name == "operator bool")) ||
                                   (family == K::Variant && call.name == "index"))) {
        return observed_state();
    }
    // `index()` is then `std::variant_npos`, the largest value of its type
    // (C++ [variant.status]).
    if (family == K::Variant && call.arguments.empty() && call.name == "valueless_by_exception") {
        Expr none;
        none.type = subject.type.projections.front();
        none.location = location;
        none.node = IntLiteral{-1};
        Expr test;
        test.type = convert_type(clang_getCursorType(cursor));
        test.location = location;
        test.node = Binary{BinaryOp::Equal, {observed_state(), std::move(none)}};
        return test;
    }
    if (family == K::Variant && call.name == "holds_alternative" && call.arguments.empty()) {
        const std::optional<std::uint32_t> position = named_alternative(call.callee, call.written);
        if (!position.has_value()) {
            return unsupported_expression(cursor, "the alternative '" + qualified +
                                                      "' tests for is not one "
                                                      "alternative of '" +
                                                      call.type.spelling + "'");
        }
        Expr index;
        index.type = subject.type.projections.front();
        index.location = location;
        index.node = IntLiteral{static_cast<std::int64_t>(*position) - 1};
        Expr test;
        test.type = convert_type(clang_getCursorType(cursor));
        test.location = location;
        test.node = Binary{BinaryOp::Equal, {observed_state(), std::move(index)}};
        return test;
    }

    // A payload: `*o` and `o.value()` of an optional, `*e`, `e.value()` and
    // `e.error()` of an expected, `std::get<i>` and `std::get<T>` of a
    // variant. Each owes the payload's state where the path reads it
    // (TRUST.md TCB-LIB-012).
    const std::optional<std::uint32_t> projection = named_payload(call, arrow);
    if (!projection.has_value() && family == K::Variant && call.name == "get" && call.arguments.empty()) {
        return unsupported_expression(cursor, "the alternative '" + qualified + "' names is not one alternative of '" +
                                                  call.type.spelling + "'");
    }
    if (!projection.has_value()) {
        return unsupported_expression(cursor, "'" + qualified + "' is not a modeled operation of " + model +
                                                  " (SPEC.md STDMODEL-003 to STDMODEL-005)");
    }
    // Read in a contract clause, the payload owes its state where the clause
    // would evaluate the read, as a divisor owes being nonzero there.
    if (*projection >= subject.type.projections.size()) {
        return unsupported_expression(cursor, "'" + qualified + "' reads a payload outside the resolved signature");
    }
    const Type payload = subject.type.projections[*projection];
    if (const std::optional<std::string> refused = payload_refusal(payload, payload_type(call.written, *projection))) {
        return unsupported_expression(cursor, "'" + qualified + "' reads " + *refused + " (TRUST.md TCB-LIB-012)");
    }
    // `o->` designates the payload `*o` is (C++ [optional.observe]).
    CXType returned = value_type(clang_getCursorType(cursor));
    if (call.name == "operator->" && returned.kind == CXType_Pointer) {
        returned = value_type(clang_getPointeeType(returned));
    }
    if (!same_modeled_value(convert_type(returned), payload)) {
        return unsupported_expression(cursor, "'" + qualified + "' returns a value that is not its payload type");
    }
    const Type container = subject.type;
    return library_call({family, Op::Get, *projection}, container, qualified, {std::move(subject)}, payload, cursor);
}

} // namespace

Expr sum_expression(const SumCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                    unsigned depth) {
    return sum_read(call, cursor, signature, locals, depth, false);
}

Expr arrow_payload(CXCursor arrow, const Signature& signature, const Locals& locals, unsigned depth) {
    const std::optional<SumCall> call = sum_call(arrow);
    if (!call.has_value()) {
        return unsupported_expression(arrow, "the object this member is selected through is not resolved");
    }
    return sum_read(*call, arrow, signature, locals, depth, true);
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

namespace {

// Why the payload `access` names of the value `holder` is not one a body writes.
std::optional<std::string> unwritten_payload(const PayloadAccess& access, const Type& holder) {
    const SumCall& call = access.call;
    if (!call.type.representation.rejection.empty()) {
        return "'" + call.type.spelling + "' is not modeled: " + call.type.representation.rejection;
    }
    if (!same_modeled_value(call.type, holder) || access.projection >= holder.projections.size()) {
        return "the value whose payload is written is not one this body models";
    }
    const Type& payload = holder.projections[access.projection];
    if (std::optional<std::string> refused = payload_refusal(payload, payload_type(call.written, access.projection))) {
        return "a write is made to " + *refused + " (TRUST.md TCB-LIB-014)";
    }
    if (empty_value(payload)) {
        return "the value '" + holder.spelling + "' holds is empty, and has nothing to write";
    }
    return std::nullopt;
}

} // namespace

Expr payload_held(const PayloadAccess& access, Expr holder, CXCursor cursor) {
    if (std::optional<std::string> refused = unwritten_payload(access, holder.type)) {
        return unsupported_expression(cursor, std::move(*refused));
    }
    const K family = access.call.type.representation.kind;
    const Type container = holder.type;
    const Type payload = container.projections[access.projection];
    return library_call({family, Op::Get, access.projection}, container, library_name(family, access.call.name),
                        {std::move(holder)}, payload, cursor);
}

Expr payload_stored(const PayloadAccess& access, Expr holder, Expr payload, CXCursor cursor) {
    if (std::optional<std::string> refused = unwritten_payload(access, holder.type)) {
        return unsupported_expression(cursor, std::move(*refused));
    }
    const K family = access.call.type.representation.kind;
    const Type container = holder.type;
    return library_call({family, Op::Store, access.projection}, container, library_name(family, access.call.name),
                        {std::move(holder), std::move(payload)}, container, cursor);
}

std::optional<std::uint32_t> assigned_payload(const SumCall& call) {
    if (call.constructor || call.name != "operator=" || call.arguments.size() != 1) {
        return std::nullopt;
    }
    const CXType given = value_type(clang_getCursorType(call.arguments.front()));
    if (clang_equalTypes(given, call.written) != 0 || is_standard_class(given, "nullopt_t") ||
        is_standard_template(given, "unexpected")) {
        return std::nullopt;
    }
    return call.type.representation.kind == K::Variant ? alternative_of(call.written, given)
                                                       : std::optional<std::uint32_t>{1};
}

Expr sum_value(const SumCall& call, CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth) {
    const K family = call.type.representation.kind;
    const std::string model(source::describe_model(family));
    const std::string qualified = library_name(family, call.constructor ? std::string("constructor") : call.name);
    if (!call.type.representation.rejection.empty()) {
        return unsupported_expression(cursor, "'" + call.type.spelling +
                                                  "' is not modeled: " + call.type.representation.rejection);
    }
    if (signature.clause) {
        return unsupported_expression(cursor, "a value of " + model + " is constructed only in a body");
    }
    if (!call.constructor) {
        if (const std::optional<std::string> destroyed = destroyed_payload(call.type, call.written)) {
            return unsupported_expression(cursor, "'" + qualified + "' destroys the payload held, and destroying '" +
                                                      *destroyed +
                                                      "' runs a destructor whose effects are not modeled there "
                                                      "(SPEC.md CLASS-020)");
        }
    }
    const auto emplaced = [&](std::uint32_t projection, const std::optional<CXCursor>& argument) -> Expr {
        if (projection >= call.type.projections.size()) {
            return unsupported_expression(cursor, "'" + qualified +
                                                      "' establishes a payload outside the resolved "
                                                      "signature");
        }
        Expr value;
        if (argument.has_value()) {
            value = build_expression(*argument, signature, locals, depth + 1);
            if (std::holds_alternative<Unsupported>(value.node)) {
                return value;
            }
        } else if (empty_value(call.type.projections[projection])) {
            // `std::expected<void, E>` holding its value holds nothing more.
            return library_call({family, Op::Emplace, projection}, call.type, qualified, {}, call.type, cursor);
        } else if (scalar_type(call.type.projections[projection])) {
            // A payload constructed from no argument is value-initialized,
            // which for a scalar is zero (C++ [dcl.init]).
            value = scalar_constant(call.type.projections[projection], 0, cursor);
        } else {
            return unsupported_expression(cursor, "'" + qualified + "' value-initializes a payload of type '" +
                                                      call.type.projections[projection].spelling +
                                                      "', which is modeled only from a value given for it");
        }
        return emplace_payload(call, projection, std::move(value), cursor);
    };
    const auto reset = [&]() {
        return library_call({family, Op::Reset, 0}, call.type, qualified, {}, call.type, cursor);
    };
    // A payload constructed in place from the arguments given for it (C++
    // [optional.ctor], [optional.assign], [variant.mod]): none, one that is its
    // value, or one for each member of an aggregate, in order.
    const auto constructed = [&](std::uint32_t projection) -> Expr {
        if (call.arguments.empty()) {
            return emplaced(projection, std::nullopt);
        }
        const Type payload = projection < call.type.projections.size() ? call.type.projections[projection] : Type{};
        const CXType class_type = payload_type(call.written, projection);
        const bool whole = call.arguments.size() == 1 &&
                           clang_equalTypes(value_type(clang_getCursorType(call.arguments.front())), class_type) != 0;
        if (whole || payload.representation.kind != K::Record || !aggregates::structural(payload)) {
            if (call.arguments.size() != 1) {
                return unsupported_expression(
                    cursor, "'" + qualified + "' constructs a payload of type '" + payload.spelling + "' from " +
                                std::to_string(call.arguments.size()) + " arguments, which is not modeled");
            }
            return emplaced(projection, call.arguments.front());
        }
        if (!parenthesized_aggregate(class_type) || call.arguments.size() != payload.projections.size() ||
            carries_refinement(payload)) {
            return unsupported_expression(cursor, "'" + qualified + "' constructs a payload of type '" +
                                                      payload.spelling +
                                                      "' from its arguments, which is modeled only for an aggregate "
                                                      "given one argument for each member, none of them refined");
        }
        Aggregate members;
        for (std::size_t member = 0; member < call.arguments.size(); ++member) {
            const Type& declared = payload.projections[member];
            Expr value = converted_payload(build_expression(call.arguments[member], signature, locals, depth + 1),
                                           declared, cursor);
            if (std::holds_alternative<Unsupported>(value.node)) {
                return value;
            }
            if (!same_modeled_value(declared, value.type)) {
                return unsupported_expression(cursor, "'" + qualified + "' is given '" + value.type.spelling +
                                                          "' for a member of type '" + declared.spelling +
                                                          "', a conversion that is not modeled");
            }
            members.operands.push_back(std::move(value));
        }
        Expr value;
        value.type = payload;
        value.location = presumed_location(clang_getCursorLocation(cursor));
        value.node = std::move(members);
        return emplace_payload(call, projection, std::move(value), cursor);
    };
    if (call.in_place.has_value()) {
        return constructed(*call.in_place);
    }

    if (call.constructor || call.name == "operator=") {
        if (call.arguments.empty()) {
            if (!call.constructor) {
                return unsupported_expression(cursor, "'" + qualified + "' is not modeled without an operand");
            }
            // An optional constructed from nothing holds nothing; a variant
            // holds its first alternative and an expected its value, each
            // value-initialized (C++ [optional.ctor], [variant.ctor],
            // [expected.object.cons]).
            return family == K::Optional ? reset() : emplaced(1, std::nullopt);
        }
        if (call.arguments.size() != 1) {
            return unsupported_expression(
                cursor, "this " + std::string(call.constructor ? "constructor" : "assignment") + " of '" +
                            call.type.spelling + "' is not modeled (SPEC.md STDMODEL-003 to STDMODEL-005)");
        }
        const CXCursor argument = call.arguments.front();
        const CXType given = value_type(clang_getCursorType(argument));
        // A copy is the value copied: a payload is a scalar, whose copy is
        // its value, or a struct of them C++ copies memberwise (TRUST.md
        // TCB-LIB-014). So is a move, which leaves its source in the state it
        // is in, holding the payload moved from (C++ [optional.ctor],
        // [variant.ctor], [expected.object.cons]): moving such a payload
        // copies it, so the source keeps the value it had.
        if (clang_equalTypes(given, call.written) != 0) {
            if (!copied_payloads(call.type, call.written)) {
                return unsupported_expression(cursor, "copying '" + call.type.spelling +
                                                          "' is modeled only with payloads that are scalars or "
                                                          "structs of them copied memberwise (TRUST.md TCB-LIB-014)");
            }
            Expr copied = build_expression(moved_operand_of(argument).value_or(argument), signature, locals, depth + 1);
            if (!std::holds_alternative<Unsupported>(copied.node) && !same_modeled_value(call.type, copied.type)) {
                return unsupported_expression(cursor, "the value copied into '" + call.type.spelling +
                                                          "' is not one this body models");
            }
            return copied;
        }
        if (family == K::Optional && is_standard_class(given, "nullopt_t")) {
            return reset();
        }
        if (family == K::Expected && is_standard_template(given, "unexpected")) {
            const std::optional<CXCursor> error = unexpected_operand(argument);
            if (!error.has_value()) {
                return unsupported_expression(cursor, "an error of '" + call.type.spelling +
                                                          "' is modeled only as a std::unexpected constructed from "
                                                          "its value where it is used");
            }
            return emplace_payload(
                call, 2, held_error(argument, build_expression(*error, signature, locals, depth + 1)), cursor);
        }
        const std::optional<std::uint32_t> projection =
            family == K::Variant ? alternative_of(call.written, given) : std::optional<std::uint32_t>{1};
        if (!projection.has_value()) {
            return unsupported_expression(cursor,
                                          "'" + qualified + "' is given '" + take(clang_getTypeSpelling(given)) +
                                              "', which is not exactly one alternative of '" + call.type.spelling +
                                              "'; an alternative chosen by a conversion is not modeled");
        }
        return emplaced(*projection, argument);
    }
    if (call.name == "reset" && family == K::Optional && call.arguments.empty()) {
        return reset();
    }
    // `emplace` constructs the payload from its arguments in place; from one
    // argument of the payload's own type, that is the argument's value.
    if (call.name == "emplace") {
        // A variant's `emplace<I>` and `emplace<T>` return the alternative
        // they construct. libclang reports no template argument of a member
        // function, so the alternative is the one of exactly that type, and
        // a variant repeating it is refused rather than guessed.
        const std::optional<std::uint32_t> projection =
            family == K::Variant ? alternative_of(call.written, clang_getCursorResultType(call.callee))
                                 : std::optional<std::uint32_t>{1};
        if (!projection.has_value()) {
            return unsupported_expression(cursor, "the alternative '" + qualified +
                                                      "' constructs is not one "
                                                      "alternative of '" +
                                                      call.type.spelling + "'");
        }
        return constructed(*projection);
    }
    return unsupported_expression(cursor, "'" + qualified + "' is not a modeled operation of " + model +
                                              " (SPEC.md STDMODEL-003 to STDMODEL-005)");
}

void note_sum_models(const Expr& expr, std::set<source::RepresentationKind>& models) {
    if (const auto* call = std::get_if<Call>(&expr.node);
        call != nullptr && call->library.has_value() &&
        (source::is_sum(call->library->container) || source::is_value_function(call->library->container))) {
        models.insert(call->library->container);
    }
    std::visit(
        [&models](const auto& node) {
            if constexpr (requires { node.operands; }) {
                for (const Expr& child : node.operands) {
                    note_sum_models(child, models);
                }
            }
            if constexpr (requires { node.arguments; }) {
                for (const Expr& child : node.arguments) {
                    note_sum_models(child, models);
                }
            }
            if constexpr (requires { node.body; }) {
                for (const Expr& child : node.body) {
                    note_sum_models(child, models);
                }
            }
            if constexpr (requires { node.extent; }) {
                for (const Expr& child : node.extent) {
                    note_sum_models(child, models);
                }
            }
        },
        expr.node);
}

// A write of a case-analysis value as a statement of its own (SPEC.md
// STDMODEL-003 to STDMODEL-005): the value it leaves is the one the
// operation's summary states, written to the place its object names through
// the one write of tracked storage. The place's new version is a new value,
// so a fact about the payload it held before no longer describes it, and an
// element or reference into the payload is never formed to go stale.
std::optional<Expr> BodyLowering::lower_sum_statement(const SumCall& call, CXCursor statement, const Continuation& next,
                                                      const Locals& locals, unsigned depth) {
    if (call.name == "swap") {
        return lower_sum_swap(call, statement, next, locals, depth);
    }
    Locals state = locals;
    for (const CXCursor argument : call.arguments) {
        if (!materialize(argument, state)) {
            return std::nullopt;
        }
    }
    if (std::optional<std::string> destroyed = destroyed_operand(call, state)) {
        return reject(std::move(*destroyed));
    }
    // The value written is itself the payload, or a member of it, of another.
    if (const std::optional<PayloadAccess> held = payload_access(call.object)) {
        library_models.insert(call.type.representation.kind);
        return write_payload(
            *held, statement, sum_value(call, statement, signature, state, 0), state,
            [&](const Locals& assigned, const Expr&) { return lower_statements(next, assigned, depth + 1); });
    }
    const std::optional<std::size_t> local = written_local(call.object, state);
    if (!local) {
        return std::nullopt;
    }
    Expr value = sum_value(call, statement, signature, state, 0);
    if (const auto* refused = std::get_if<Unsupported>(&value.node)) {
        return reject(refused->reason);
    }
    if (!same_modeled_value(state[*local].type, value.type)) {
        return reject("writing '" + state[*local].spelling + "' of type '" + state[*local].type.spelling + "' with '" +
                      value.type.spelling + "' is a conversion that is not modeled");
    }
    library_models.insert(call.type.representation.kind);
    return write(*local, std::move(value), statement, next, state, depth);
}

// `a.swap(b)` leaves in each the value the other held (C++ [optional.swap],
// [variant.swap], [expected.object.swap]): each payload is moved, which copies
// it, or exchanged by `std::swap`, which does as well, where no `swap` the
// program declares is the one the library finds for it.
std::optional<Expr> BodyLowering::lower_sum_swap(const SumCall& call, CXCursor statement, const Continuation& next,
                                                 const Locals& locals, unsigned depth) {
    const K family = call.type.representation.kind;
    const std::string qualified = library_name(family, call.name);
    if (!call.type.representation.rejection.empty()) {
        return reject("'" + call.type.spelling + "' is not modeled: " + call.type.representation.rejection);
    }
    if (const std::optional<std::string> destroyed = destroyed_payload(call.type, call.written)) {
        return reject("'" + qualified + "' destroys the payload held, and destroying '" + *destroyed +
                      "' runs a destructor whose effects are not modeled there (SPEC.md CLASS-020)");
    }
    if (call.arguments.size() != 1 ||
        clang_equalTypes(value_type(clang_getCursorType(call.arguments.front())), call.written) == 0) {
        return reject("'" + qualified + "' is modeled only with another value of type '" + call.type.spelling + "'");
    }
    if (!copied_payloads(call.type, call.written)) {
        return reject("exchanging two values of type '" + call.type.spelling +
                      "' is modeled only with payloads that are scalars or structs of them copied memberwise "
                      "(TRUST.md TCB-LIB-014)");
    }
    if (swaps_with_program(call.written)) {
        return reject("exchanging two values of type '" + call.type.spelling +
                      "' may call a 'swap' the program declares for a payload, whose effects are not modeled there");
    }
    Locals state = locals;
    const std::optional<std::size_t> left = updated_local(call.object, state);
    if (!left) {
        return std::nullopt;
    }
    const std::optional<std::size_t> right = updated_local(call.arguments.front(), state);
    if (!right) {
        return std::nullopt;
    }
    const Expr first = read_place(state, state[*left].referent.value_or(*left), call.object);
    const Expr second = read_place(state, state[*right].referent.value_or(*right), call.arguments.front());
    for (const Expr* held : {&first, &second}) {
        if (const auto* refused = std::get_if<Unsupported>(&held->node)) {
            return reject(refused->reason);
        }
        if (!same_modeled_value(call.type, held->type)) {
            return reject("a value '" + qualified + "' exchanges is not one this body models");
        }
    }
    library_models.insert(family);
    return write_then(*left, second, statement, state,
                      [&](const Locals& half) { return write(*right, first, statement, next, half, depth); });
}

} // namespace cppl::clangbridge::detail
