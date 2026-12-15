#include "sum_types.hpp"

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

bool scalar(const Type& type) {
    return type.kind == TypeKind::Int || type.kind == TypeKind::Bool;
}

// Whether a payload of `type` is one the summaries state: a scalar, or a struct
// whose every member is such a payload, which they state member by member
// (TRUST.md TCB-LIB-012, TCB-LIB-014). A struct the bridge models has no
// user-provided destructor at any depth (`convert_type`), so destroying the
// payload runs no code of the program's.
bool modeled_payload(const Type& type, unsigned depth = 0) {
    if (scalar(type)) {
        return true;
    }
    if (depth > kMaxPlaceDepth || type.representation.kind != source::RepresentationKind::Record ||
        !aggregates::structural(type)) {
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
    if (scalar(payload)) {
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
// is a modeled payload or the empty value of `std::expected<void, E>`: a copy of
// such a value is that value.
bool copied_payloads(const Type& type, CXType written) {
    for (std::size_t position = 1; position < type.projections.size(); ++position) {
        const Type& payload = type.projections[position];
        if (payload.representation.identity != "unit" &&
            payload_refusal(payload, payload_type(written, static_cast<std::uint32_t>(position))).has_value()) {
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
    const Type& payload = call.type.projections[projection];
    if (const std::optional<std::string> refused = payload_refusal(payload, payload_type(call.written, projection))) {
        return unsupported_expression(cursor,
                                      "'" + qualified + "' establishes " + *refused + " (TRUST.md TCB-LIB-014)");
    }
    // An optional's converting construction, assignment and `emplace`
    // initialize the payload from the value given, converted as an
    // initialization converts it (C++ [optional.ctor], [optional.assign]):
    // between integer types, the integral conversion, which owes what any
    // conversion owes where its target may not hold the value (SPEC.md
    // ARITH-008). A variant's alternative chosen by a conversion is refused
    // where it is chosen.
    if (!same_modeled_value(payload, value.type) && family == K::Optional && integral(payload) &&
        integral(value.type)) {
        Type converted = payload;
        converted.refinements.clear();
        converted.bit_width = 0;
        value = integral_conversion(std::move(value), std::move(converted), cursor, false);
    }
    if (!same_modeled_value(payload, value.type)) {
        return unsupported_expression(cursor, "'" + qualified + "' is given '" + value.type.spelling +
                                                  "' for a payload of type '" + payload.spelling +
                                                  "', a conversion that is not modeled");
    }
    return library_call({family, Op::Emplace, projection}, call.type, qualified, {std::move(value)}, call.type, cursor);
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
    return call;
}

bool is_sum_write(const SumCall& call) {
    return !call.constructor &&
           (call.name == "operator=" || call.name == "emplace" || call.name == "reset" || call.name == "swap");
}

Expr sum_expression(const SumCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                    unsigned depth) {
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

    // The state observations: `has_value()` and the contextual conversion to
    // `bool` of an optional or an expected, a variant's `index()`, and
    // `std::holds_alternative<T>`, which is `index() == i` for the one
    // alternative `i` of type `T` (TRUST.md TCB-LIB-013).
    if (call.arguments.empty() && ((optional_like && (call.name == "has_value" || call.name == "operator bool")) ||
                                   (family == K::Variant && call.name == "index"))) {
        return observed_state();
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
    std::optional<std::uint32_t> projection;
    if (optional_like && call.arguments.empty() && (call.name == "operator*" || call.name == "value")) {
        projection = 1;
    } else if (family == K::Expected && call.arguments.empty() && call.name == "error") {
        projection = 2;
    } else if (family == K::Variant && call.name == "get" && call.arguments.empty()) {
        projection = named_alternative(call.callee, call.written);
        if (!projection.has_value()) {
            return unsupported_expression(cursor, "the alternative '" + qualified +
                                                      "' names is not one alternative "
                                                      "of '" +
                                                      call.type.spelling + "'");
        }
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
    if (!same_modeled_value(convert_type(value_type(clang_getCursorType(cursor))), payload)) {
        return unsupported_expression(cursor, "'" + qualified + "' returns a value that is not its payload type");
    }
    const Type container = subject.type;
    return library_call({family, Op::Get, *projection}, container, qualified, {std::move(subject)}, payload, cursor);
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
        } else if (scalar(call.type.projections[projection])) {
            // A payload constructed from no argument is value-initialized,
            // which for a scalar is zero (C++ [dcl.init]).
            value.type = call.type.projections[projection];
            value.location = presumed_location(clang_getCursorLocation(cursor));
            value.node = IntLiteral{0};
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
        // TCB-LIB-014). A move is not modeled, since what it leaves in its
        // source is the library's to say.
        if (clang_equalTypes(given, call.written) != 0) {
            if (!copied_payloads(call.type, call.written)) {
                return unsupported_expression(cursor, "copying '" + call.type.spelling +
                                                          "' is modeled only with payloads that are scalars or "
                                                          "structs of them copied memberwise (TRUST.md TCB-LIB-014)");
            }
            if (moved_operand_of(argument).has_value()) {
                return unsupported_expression(cursor, "moving from a value of '" + call.type.spelling +
                                                          "' is not modeled; copy it instead");
            }
            Expr copied = build_expression(argument, signature, locals, depth + 1);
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
            return emplaced(2, error);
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
    // `emplace` constructs the payload from its argument in place; from one
    // argument of the payload's own scalar type, that is the argument's value.
    if (call.name == "emplace" && call.arguments.size() == 1) {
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
        return emplaced(*projection, call.arguments.front());
    }
    return unsupported_expression(cursor, "'" + qualified + "' is not a modeled operation of " + model +
                                              " (SPEC.md STDMODEL-003 to STDMODEL-005)");
}

void note_sum_models(const Expr& expr, std::set<source::RepresentationKind>& models) {
    if (const auto* call = std::get_if<Call>(&expr.node);
        call != nullptr && call->library.has_value() &&
        (source::is_sum(call->library->container) || call->library->container == source::RepresentationKind::Clamp)) {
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
    Locals state = locals;
    for (const CXCursor argument : call.arguments) {
        if (!materialize(argument, state)) {
            return std::nullopt;
        }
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

} // namespace cppl::clangbridge::detail
