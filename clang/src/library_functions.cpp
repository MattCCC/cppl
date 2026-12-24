#include "library_functions.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "expectations.hpp"
#include "expressions.hpp"
#include "numeric_functions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "smart_pointers.hpp"
#include "types.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// `std::clamp`, `std::min`, `std::max`, `std::midpoint` and the functions of
// numeric_functions.hpp in a verified body (SPEC.md STDOBL-043). Nothing of the
// library's implementation is unfolded or verified: each call is a trusted
// summary of the value the standard states ([alg.clamp], [alg.min.max],
// [numeric.ops.midpoint], [c.math]), and a precondition is owed where the call
// is evaluated (TRUST.md TCB-LIB-015).
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::take;

bool in_std(CXCursor declaration) {
    CXCursor parent = bridge::enclosing_scope(declaration);
    while (clang_getCursorKind(parent) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(parent) != 0) {
        parent = bridge::enclosing_scope(parent);
    }
    return clang_getCursorKind(parent) == CXCursor_Namespace && take(clang_getCursorSpelling(parent)) == "std" &&
           clang_getCursorKind(bridge::enclosing_scope(parent)) == CXCursor_TranslationUnit;
}

bool system_declaration(CXCursor declaration) {
    if (clang_Location_isInSystemHeader(clang_getCursorLocation(declaration)) == 0)
        return false;
    const CXCursor definition = clang_getCursorDefinition(declaration);
    return clang_Cursor_isNull(definition) != 0 ||
           clang_Location_isInSystemHeader(clang_getCursorLocation(definition)) != 0;
}

bool standard_math_function(CXCursor function) {
    const CXCursor declaration = clang_getCanonicalCursor(function);
    if (!system_declaration(declaration))
        return false;
    if (in_std(declaration))
        return true;
    const CXCursor scope = bridge::enclosing_scope(declaration);
    return clang_getCursorKind(scope) == CXCursor_Namespace && take(clang_getCursorSpelling(scope)) == "__math" &&
           in_std(scope);
}

namespace {

// The types a function of `model` is modeled over: every standard integer type
// but `bool` and the character types of a stated encoding, and, but for a
// midpoint, `float` and `double`.
bool modeled_at(source::RepresentationKind model, CXType type) {
    switch (clang_getCanonicalType(type).kind) {
        case CXType_Float:
        case CXType_Double:
            return model != source::RepresentationKind::Midpoint;
        case CXType_Char_U:
        case CXType_UChar:
        case CXType_UShort:
        case CXType_UInt:
        case CXType_ULong:
        case CXType_ULongLong:
        case CXType_Char_S:
        case CXType_SChar:
        case CXType_Short:
        case CXType_Int:
        case CXType_Long:
        case CXType_LongLong:
            return true;
        default:
            return false;
    }
}

// The function a call resolves to when it is a specialization, at one type
// and no comparison, of a function template of the library that is modeled.
source::RepresentationKind modeled_function(CXCursor callee) {
    using K = source::RepresentationKind;
    const int arguments = clang_Cursor_getNumTemplateArguments(callee);
    if (clang_getCursorKind(callee) != CXCursor_FunctionDecl || arguments < 1 ||
        clang_Cursor_getTemplateArgumentKind(callee, 0) != CXTemplateArgumentKind_Type) {
        return K::None;
    }
    // A second type is a comparison's, which no model states; a value is how
    // a library constrains the template.
    for (int index = 1; index < arguments; ++index) {
        if (clang_Cursor_getTemplateArgumentKind(callee, static_cast<unsigned>(index)) !=
            CXTemplateArgumentKind_Integral) {
            return K::None;
        }
    }
    const CXCursor primary = clang_getSpecializedCursorTemplate(callee);
    if (clang_Cursor_isNull(primary) != 0 || clang_getCursorKind(primary) != CXCursor_FunctionTemplate ||
        !in_std(clang_getCanonicalCursor(primary)) || !system_declaration(clang_getCanonicalCursor(primary))) {
        return K::None;
    }
    const std::string name = take(clang_getCursorSpelling(primary));
    if (name == "clamp") {
        return K::Clamp;
    }
    if (name == "min") {
        return K::Min;
    }
    if (name == "max") {
        return K::Max;
    }
    return name == "midpoint" ? K::Midpoint : K::None;
}

// Whether a parameter is of `type`, by value or by reference to a constant.
bool takes(CXCursor parameter, CXType type) {
    CXType declared = clang_getCanonicalType(clang_getCursorType(parameter));
    if (declared.kind == CXType_LValueReference) {
        declared = clang_getPointeeType(declared);
    }
    return clang_equalTypes(clang_getUnqualifiedType(declared), clang_getUnqualifiedType(type)) != 0;
}

// The elements of the braced list an argument of type
// `std::initializer_list` is written as, looked through what the conversion
// and the materialized array put around it. Nothing where it is an object.
std::optional<std::vector<CXCursor>> listed_values(CXCursor argument) {
    constexpr unsigned kMaxLayers = 8;
    for (unsigned layer = 0; layer < kMaxLayers; ++layer) {
        if (clang_getCursorKind(argument) == CXCursor_InitListExpr) {
            return bridge::children_of(argument);
        }
        const std::optional<CXCursor> inner = bridge::implicit_operand(argument);
        if (!inner.has_value()) {
            return std::nullopt;
        }
        argument = *inner;
    }
    return std::nullopt;
}

source::LibraryOperation operation_of(source::RepresentationKind model) {
    switch (model) {
        case source::RepresentationKind::Min:
            return source::LibraryOperation::Min;
        case source::RepresentationKind::Max:
            return source::LibraryOperation::Max;
        case source::RepresentationKind::Midpoint:
            return source::LibraryOperation::Midpoint;
        case source::RepresentationKind::IsNan:
            return source::LibraryOperation::IsNan;
        case source::RepresentationKind::IsInf:
            return source::LibraryOperation::IsInf;
        case source::RepresentationKind::IsFinite:
            return source::LibraryOperation::IsFinite;
        case source::RepresentationKind::Magnitude:
            return source::LibraryOperation::Magnitude;
        default:
            return source::LibraryOperation::Clamp;
    }
}

// The most values one least or greatest is taken of: its summary states one
// case for each, and a clause's term repeats each where it is compared.
constexpr std::size_t kMaxListed = 16;
constexpr std::size_t kMaxListedInClause = 4;

Expr value_expression(const ValueCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                      unsigned depth) {
    if (source::is_computed_function(call.model)) {
        return computed_expression(call, cursor, signature, locals, depth);
    }
    const std::string name(source::describe_model(call.model));
    const bool selects = call.model == source::RepresentationKind::Min || call.model == source::RepresentationKind::Max;
    const bool bounds =
        call.model == source::RepresentationKind::Clamp || call.model == source::RepresentationKind::Midpoint;
    if (signature.clause) {
        if (std::optional<std::string> refused = clause_refusal(call)) {
            return unsupported_expression(cursor, std::move(*refused));
        }
    }
    // The least and the greatest integer owe nothing, so a clause states them.
    if (bounds) {
        if (signature.clause) {
            return unsupported_expression(
                cursor, call.model == source::RepresentationKind::Clamp
                            ? "'std::clamp' owes '!(hi < lo)' where it is evaluated, which a "
                              "contract clause is not; state the bounds it needs instead "
                              "(SPEC.md STDOBL-043)"
                            : "'" + name +
                                  "' is modeled where a body evaluates it, which a contract clause does "
                                  "not; state the bounds it needs instead (SPEC.md STDOBL-043)");
        }
    } else if (signature.clause && call.arguments.size() > kMaxListedInClause) {
        return unsupported_expression(cursor, "'" + name + "' of more than " + std::to_string(kMaxListedInClause) +
                                                  " values is not modeled in a contract clause (SPEC.md STDOBL-043)");
    }
    const Type type = convert_type(call.type);
    std::vector<Expr> arguments;
    arguments.reserve(call.arguments.size());
    for (const CXCursor argument : call.arguments) {
        Expr value = build_expression(argument, signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(value.node)) {
            return value;
        }
        if (!bridge::same_modeled_value(value.type, type)) {
            return unsupported_expression(argument, "an argument of '" + name + "' is not a value of '" +
                                                        type.spelling + "', the type it is " +
                                                        (selects ? "compared" : "taken") + " at");
        }
        arguments.push_back(std::move(value));
    }
    Call node;
    // One summary for each count of values, which its parameters are.
    node.callee_usr = "cppl-library:" + name + "::" + std::string(source::describe(operation_of(call.model))) + "#" +
                      take(clang_getTypeSpelling(call.type)) + "#" + std::to_string(arguments.size());
    node.callee_name = name;
    node.arguments = std::move(arguments);
    node.library = source::LibraryCall{call.model, operation_of(call.model), 0};
    const bool classifies = call.model == source::RepresentationKind::IsNan ||
                            call.model == source::RepresentationKind::IsInf ||
                            call.model == source::RepresentationKind::IsFinite;
    const bool finite = signature.clause && call.model == source::RepresentationKind::IsFinite;
    const std::optional<Expr> subject = finite ? std::optional{node.arguments.front()} : std::nullopt;
    Expr expression;
    expression.type = classifies ? convert_type(clang_getCursorType(cursor)) : type;
    expression.location = presumed_location(clang_getCursorLocation(cursor));
    expression.node = std::move(node);
    return subject ? finite_in_clause(std::move(expression), *subject, cursor) : expression;
}

} // namespace

std::optional<ValueCall> value_call(CXCursor cursor) {
    using K = source::RepresentationKind;
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr) {
        return std::nullopt;
    }
    if (std::optional<ValueCall> numeric = numeric_call(cursor)) {
        return numeric;
    }
    if (std::optional<ValueCall> computed = computed_call(cursor)) {
        return computed;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    const K model = modeled_function(callee);
    if (model == K::None) {
        return std::nullopt;
    }
    const CXType type = clang_getCanonicalType(clang_Cursor_getTemplateArgumentType(callee, 0));
    if (!modeled_at(model, type)) {
        return std::nullopt;
    }
    ValueCall call{.model = model, .arguments = {}, .type = type};
    const int written = clang_Cursor_getNumArguments(cursor);
    if (written < 1 || written != clang_Cursor_getNumArguments(callee)) {
        return std::nullopt;
    }
    if (written == 1) {
        // `std::min` and `std::max` of a list: the one form of one argument.
        const CXCursor argument = clang_Cursor_getArgument(cursor, 0);
        if ((model != K::Min && model != K::Max) ||
            !is_standard_template(clang_getCursorType(clang_Cursor_getArgument(callee, 0)), "initializer_list")) {
            return std::nullopt;
        }
        std::optional<std::vector<CXCursor>> listed = listed_values(argument);
        if (!listed.has_value() || listed->empty() || listed->size() > kMaxListed) {
            return std::nullopt;
        }
        call.arguments = std::move(*listed);
        return call;
    }
    if (written != (model == K::Clamp ? 3 : 2)) {
        return std::nullopt;
    }
    for (int index = 0; index < written; ++index) {
        // A midpoint of pointers is another overload, which takes `T*`.
        if (!takes(clang_Cursor_getArgument(callee, static_cast<unsigned>(index)), type)) {
            return std::nullopt;
        }
        call.arguments.push_back(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index)));
    }
    return call;
}

std::optional<Expr> library_value(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth) {
    if (auto observation = owner_observation(cursor, locals)) {
        return observation;
    }
    if (std::optional<Expr> constant = numeric_constant(cursor)) {
        return constant;
    }
    if (auto expected = expected_value(cursor)) {
        return expected->has_value() ? build_expression(**expected, signature, locals, depth + 1)
                                     : unsupported_expression(cursor, std::move(expected->error()));
    }
    const std::optional<ValueCall> call = value_call(cursor);
    return call ? std::optional{value_expression(*call, cursor, signature, locals, depth)} : std::nullopt;
}

} // namespace cppl::clangbridge::detail
