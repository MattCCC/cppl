#include "aggregate_values.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "default_arguments.hpp"
#include "expressions.hpp"
#include "library_functions.hpp"
#include "places.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "symbols.hpp"
#include "types.hpp"

#include <array>
#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {
namespace {

using K = source::RepresentationKind;
using bridge::strip_parens;
using bridge::take;

// [utility.intcmp] excludes bool, plain char and the encoded characters.
bool standard_integer(CXType type) {
    switch (clang_getCanonicalType(type).kind) {
        case CXType_SChar:
        case CXType_UChar:
        case CXType_Short:
        case CXType_UShort:
        case CXType_Int:
        case CXType_UInt:
        case CXType_Long:
        case CXType_ULong:
        case CXType_LongLong:
        case CXType_ULongLong:
            return true;
        default:
            return false;
    }
}

bool same_type(CXType a, CXType b) {
    return clang_equalTypes(clang_getUnqualifiedType(clang_getCanonicalType(a)),
                            clang_getUnqualifiedType(clang_getCanonicalType(b))) != 0;
}

K resolved_function(CXCursor function) {
    if (clang_getCursorKind(function) != CXCursor_FunctionDecl || !system_declaration(function))
        return K::None;
    const CXCursor primary = clang_getSpecializedCursorTemplate(function);
    const bool specialized = clang_getCursorKind(primary) == CXCursor_FunctionTemplate;
    const CXCursor declaration = clang_getCanonicalCursor(specialized ? primary : function);
    if (!system_declaration(declaration))
        return K::None;
    const std::string name = "std::" + take(clang_getCursorSpelling(declaration));
    for (const K model :
         std::array{K::IsLess, K::IsLessEqual, K::IsGreater, K::IsGreaterEqual, K::IsLessGreater, K::IsUnordered}) {
        if (name == source::describe_model(model) && standard_math_function(declaration))
            return model;
    }
    if (specialized && in_std(declaration)) {
        for (const K model : std::array{K::CmpEqual,
                                        K::CmpNotEqual,
                                        K::CmpLess,
                                        K::CmpLessEqual,
                                        K::CmpGreater,
                                        K::CmpGreaterEqual,
                                        K::InRange,
                                        K::Count,
                                        K::Equal,
                                        K::IsSorted,
                                        K::LexicographicalCompare,
                                        K::HasSingleBit,
                                        K::BitWidth,
                                        K::BitFloor,
                                        K::Popcount,
                                        K::CountlZero,
                                        K::CountlOne,
                                        K::CountrZero,
                                        K::CountrOne,
                                        K::RotateLeft,
                                        K::RotateRight,
                                        K::ByteSwap,
                                        K::BitCeil,
                                        K::Gcd,
                                        K::Exchange,
                                        K::Swap}) {
            if (name == source::describe_model(model))
                return model;
        }
    }
    return K::None;
}

std::optional<CXCursor> named_array(CXCursor object) {
    object = strip_parens(object);
    if (clang_getCursorKind(object) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const CXCursor declaration = clang_getCursorReferenced(object);
    const CXType native = clang_getCanonicalType(clang_getCursorType(declaration));
    if ((clang_getCursorKind(declaration) != CXCursor_VarDecl &&
         clang_getCursorKind(declaration) != CXCursor_ParmDecl) ||
        native.kind != CXType_Record || clang_isVolatileQualifiedType(native) != 0 ||
        !is_standard_template(native, "array") || !system_declaration(clang_getTypeDeclaration(native)))
        return std::nullopt;
    return object;
}

// A whole range has no iterator state to carry across an effect. Both endpoints
// must be direct observations of the very same array object (STDMODEL-011).
std::optional<CXCursor> endpoint(CXCursor expression, bool first) {
    const CXCursor endpoint_call = strip_parens(expression);
    if (clang_getCursorKind(endpoint_call) != CXCursor_CallExpr)
        return std::nullopt;
    const auto method = clang_getCursorReferenced(endpoint_call);
    const auto name = take(clang_getCursorSpelling(method));
    if (!system_declaration(method) ||
        (first ? (name != "begin" && name != "cbegin") : (name != "end" && name != "cend")))
        return std::nullopt;
    CXCursor object = clang_getNullCursor();
    if (const auto call = sequence_call(endpoint_call)) {
        if (call->family != K::StdArray || !call->arguments.empty())
            return std::nullopt;
        object = strip_parens(call->object);
    } else {
        const auto primary = clang_getSpecializedCursorTemplate(method);
        if (clang_getCursorKind(primary) != CXCursor_FunctionTemplate || !in_std(clang_getCanonicalCursor(primary)) ||
            clang_Cursor_getNumArguments(endpoint_call) != 1)
            return std::nullopt;
        object = strip_parens(clang_Cursor_getArgument(endpoint_call, 0));
    }
    return named_array(object);
}

std::optional<CXCursor> range(CXCursor cursor, unsigned position, bool has_end) {
    const auto first = endpoint(clang_Cursor_getArgument(cursor, position), true);
    if (!first || !has_end)
        return first;
    const auto last = endpoint(clang_Cursor_getArgument(cursor, position + 1), false);
    if (!last || clang_equalCursors(clang_getCursorReferenced(*first), clang_getCursorReferenced(*last)) == 0)
        return std::nullopt;
    return first;
}

bool takes_needle(K model) {
    return source::array_operation(model) == K::Count || model == K::RangesContains;
}

std::optional<ValueCall> algorithm(K model, CXCursor cursor, int arity, CXType result, bool ranges = false) {
    const K op = source::array_operation(model);
    const bool count = op == K::Count;
    const bool sorted = op == K::IsSorted;
    const bool prefix = !ranges && model == K::Equal && arity == 3;
    if ((!ranges && arity != (sorted ? 2 : (count || prefix ? 3 : 4))) ||
        (count ? !standard_integer(result) : result.kind != CXType_Bool))
        return std::nullopt;
    if (ranges) {
        // The implicit function object is the first argument. Accept only
        // the defaults for all comparisons and projections.
        const int supplied = sorted ? 2 : 3;
        if (arity < supplied)
            return std::nullopt;
        for (int index = supplied; index < arity; ++index) {
            if (!is_default_argument(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index))))
                return std::nullopt;
        }
    }
    const auto left = ranges ? named_array(clang_Cursor_getArgument(cursor, 1)) : range(cursor, 0, true);
    if (!left)
        return std::nullopt;
    const CXType array = clang_getCanonicalType(clang_getCursorType(*left));
    const CXType item = clang_getCanonicalType(clang_Type_getTemplateArgumentAsType(array, 0));
    // Sorting and lexicographic comparison require a strict weak ordering,
    // which floating point < does not provide in the presence of NaNs.
    const bool floating = item.kind == CXType_Float || item.kind == CXType_Double;
    const bool integral =
        standard_integer(item) || item.kind == CXType_Bool || item.kind == CXType_Char_U || item.kind == CXType_Char_S;
    const bool ordered = sorted || op == K::LexicographicalCompare;
    if (clang_isVolatileQualifiedType(item) != 0 || (!integral && (!floating || ordered)))
        return std::nullopt;
    ValueCall call{prefix ? K::PrefixEqual : model, {*left}, item};
    if (takes_needle(model)) {
        const CXCursor needle = clang_Cursor_getArgument(cursor, 2);
        if (!same_type(item, clang_getCursorType(needle)))
            return std::nullopt;
        call.arguments.push_back(needle);
    } else if (!sorted) {
        const auto right = ranges ? named_array(clang_Cursor_getArgument(cursor, 2)) : range(cursor, 2, !prefix);
        if (!right)
            return std::nullopt;
        const CXType other = clang_getCanonicalType(clang_getCursorType(*right));
        if (!same_type(item, clang_Type_getTemplateArgumentAsType(other, 0)) ||
            clang_isVolatileQualifiedType(clang_Type_getTemplateArgumentAsType(other, 0)) != 0)
            return std::nullopt;
        call.arguments.push_back(*right);
    }
    return call;
}

// A ranges customization point is a library object. Resolve both the
// object itself and its selected operator(), including inline namespaces.
std::optional<ValueCall> ranges_call(CXCursor cursor, CXCursor function, int arity) {
    if (arity < 2 || take(clang_getCursorSpelling(function)) != "operator()" || !system_declaration(function))
        return std::nullopt;
    const auto object = strip_parens(clang_Cursor_getArgument(cursor, 0));
    if (clang_getCursorKind(object) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const auto declaration = clang_getCanonicalCursor(clang_getCursorReferenced(object));
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl || !system_declaration(declaration))
        return std::nullopt;
    auto scope = bridge::enclosing_scope(declaration);
    while (clang_getCursorKind(scope) == CXCursor_Namespace && clang_Cursor_isInlineNamespace(scope) != 0)
        scope = bridge::enclosing_scope(scope);
    if (clang_getCursorKind(scope) != CXCursor_Namespace || take(clang_getCursorSpelling(scope)) != "ranges" ||
        !in_std(scope))
        return std::nullopt;
    const auto name = "std::ranges::" + take(clang_getCursorSpelling(declaration));
    for (const K model : std::array{K::RangesCount, K::RangesEqual, K::RangesIsSorted, K::RangesLexicographicalCompare,
                                    K::RangesContains, K::RangesStartsWith, K::RangesEndsWith}) {
        if (name == source::describe_model(model))
            return algorithm(model, cursor, arity, clang_getCanonicalType(clang_getCursorResultType(function)), true);
    }
    return std::nullopt;
}

// A constant evaluation proposes a Euclidean trace. It supplies no
// evidence. All arguments still lower normally, and the summary checks
// every remainder against their actual values (STDOBL-043).
std::optional<std::uint64_t> magnitude_hint(CXCursor argument) {
    CXEvalResult evaluated = clang_Cursor_Evaluate(argument);
    if (evaluated == nullptr)
        return std::nullopt;
    std::optional<std::uint64_t> magnitude;
    if (clang_EvalResult_getKind(evaluated) == CXEval_Int) {
        if (clang_EvalResult_isUnsignedInt(evaluated) != 0) {
            magnitude = clang_EvalResult_getAsUnsigned(evaluated);
        } else {
            const auto value = clang_EvalResult_getAsLongLong(evaluated);
            magnitude = value < 0 ? static_cast<std::uint64_t>(-(value + 1)) + 1 : static_cast<std::uint64_t>(value);
        }
    }
    clang_EvalResult_dispose(evaluated);
    return magnitude;
}

bool propose_remainders(Call& node, const ValueCall& call, CXCursor cursor) {
    const auto left = magnitude_hint(call.arguments[0]);
    const auto right = magnitude_hint(call.arguments[1]);
    if (!right || (*right != 0 && !left))
        return false;
    auto a = left.value_or(0);
    auto b = *right;
    const auto type = convert_type(call.type);
    while (b != 0) {
        const auto remainder = a % b;
        node.arguments.push_back(scalar_constant(type, static_cast<std::int64_t>(remainder), cursor));
        a = b;
        b = remainder;
    }
    // Two calls of the same specialization can have different arities.
    node.callee_usr += "#euclid-" + std::to_string(node.arguments.size());
    return true;
}

} // namespace

// [utility.exchange], [utility.swap]. Each input is a single direct
// read or a literal. The extra arguments retain precisely the entry
// values of the places that will receive post-call versions.
std::optional<Expr> scalar_transfer(CXCursor cursor, const Signature& signature, const Locals& locals) {
    if (signature.clause || clang_getCursorKind(cursor) != CXCursor_CallExpr ||
        clang_Cursor_getNumArguments(cursor) != 2)
        return std::nullopt;
    const auto function = clang_getCursorReferenced(cursor);
    const K model = resolved_function(function);
    const bool swap = model == K::Swap;
    if ((!swap && model != K::Exchange) || clang_Cursor_getNumArguments(function) != 2)
        return std::nullopt;
    const auto result = clang_getCanonicalType(clang_getCursorResultType(function));
    Call node;
    node.callee_name = source::describe_model(model);
    node.callee_usr = "cppl-library:" + node.callee_name + "#" + symbol_of(function);
    node.library = source::LibraryCall{model, source::LibraryOperation::Transfer, 0};
    const CXType target = clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(cursor, 0)));
    if (!standard_integer(target) || (swap ? result.kind != CXType_Void : !same_type(result, target)))
        return std::nullopt;
    for (unsigned index = 0; index < 2; ++index) {
        const auto parameter = clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(function, index)));
        const bool writes = swap || index == 0;
        if (parameter.kind != CXType_LValueReference && (writes || parameter.kind != CXType_RValueReference))
            return std::nullopt;
        const auto bound = clang_getPointeeType(parameter);
        const auto argument = clang_Cursor_getArgument(cursor, index);
        if (!same_type(target, bound) || !same_type(target, clang_getCursorType(argument)) ||
            clang_isVolatileQualifiedType(bound) != 0 || (writes && clang_isConstQualifiedType(bound) != 0))
            return unsupported_expression(
                argument, "'" + node.callee_name + "' requires two nonvolatile arguments of the same integer type");
        const auto object = bridge::handed_object(argument);
        const auto kind = clang_getCursorKind(object);
        if (kind != CXCursor_DeclRefExpr && (writes || kind != CXCursor_IntegerLiteral))
            return std::nullopt;
        auto value = build_expression(argument, signature, locals, 0);
        if (std::holds_alternative<Unsupported>(value.node))
            return value;
        if (!bridge::same_modeled_value(value.type, convert_type(target)) ||
            (!std::holds_alternative<PlaceRef>(value.node) && !std::holds_alternative<ParameterRef>(value.node) &&
             !std::holds_alternative<InitializedRead>(value.node) &&
             (writes || !std::holds_alternative<IntLiteral>(value.node))))
            return std::nullopt;
        node.arguments.push_back(std::move(value));
    }
    node.arguments.push_back(node.arguments[0]);
    if (swap)
        node.arguments.push_back(node.arguments[1]);
    Expr expression;
    expression.type = convert_type(result);
    expression.location = bridge::presumed_location(clang_getCursorLocation(cursor));
    expression.node = std::move(node);
    return expression;
}

std::optional<ValueCall> computed_call(CXCursor cursor) {
    const CXCursor function = clang_getCursorReferenced(cursor);
    const int arity = clang_Cursor_getNumArguments(cursor);
    if (clang_getCursorKind(function) == CXCursor_CXXMethod)
        return ranges_call(cursor, function, arity);
    const K model = resolved_function(function);
    if (model == K::None || model == K::Exchange || model == K::Swap || arity != clang_Cursor_getNumArguments(function))
        return std::nullopt;
    const CXType result = clang_getCanonicalType(clang_getCursorResultType(function));
    if (source::is_array_algorithm(model))
        return algorithm(model, cursor, arity, result);
    if (model == K::Gcd) {
        if (arity != 2 || !standard_integer(result))
            return std::nullopt;
        ValueCall call{model, {}, result};
        for (unsigned index = 0; index < 2; ++index) {
            const auto parameter = clang_getCursorType(clang_Cursor_getArgument(function, index));
            const auto argument = clang_Cursor_getArgument(cursor, index);
            if (!same_type(result, parameter) || !same_type(result, clang_getCursorType(argument)))
                return std::nullopt;
            call.arguments.push_back(argument);
        }
        return call;
    }
    if (source::is_bit_query(model)) {
        const bool rotate = model == K::RotateLeft || model == K::RotateRight;
        if (arity != (rotate ? 2 : 1) ||
            (model == K::HasSingleBit ? result.kind != CXType_Bool : !standard_integer(result)))
            return std::nullopt;
        const auto input = clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(function, 0)));
        const auto argument = clang_Cursor_getArgument(cursor, 0);
        if (!standard_integer(input) || (model != K::ByteSwap && convert_type(input).is_signed) ||
            !same_type(input, clang_getCursorType(argument)))
            return std::nullopt;
        if ((rotate || model == K::ByteSwap || model == K::BitCeil) && !same_type(input, result))
            return std::nullopt;
        if (rotate) {
            const auto count = clang_Cursor_getArgument(cursor, 1);
            const auto parameter = clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(function, 1)));
            if (parameter.kind != CXType_Int || !same_type(parameter, clang_getCursorType(count)))
                return std::nullopt;
            return ValueCall{model, {argument, count}, input};
        }
        return ValueCall{model, {argument}, input};
    }
    if (arity != (model == K::InRange ? 1 : 2) || result.kind != CXType_Bool)
        return std::nullopt;

    const bool floating = model == K::IsLess || model == K::IsLessEqual || model == K::IsGreater ||
                          model == K::IsGreaterEqual || model == K::IsLessGreater || model == K::IsUnordered;
    ValueCall call;
    call.model = model;
    for (unsigned index = 0; index < static_cast<unsigned>(arity); ++index) {
        const CXType type = clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(function, index)));
        const CXCursor actual = clang_Cursor_getArgument(cursor, index);
        if (!same_type(type, clang_getCursorType(actual)))
            return std::nullopt;
        if (floating) {
            if ((type.kind != CXType_Float && type.kind != CXType_Double) ||
                (index != 0 && !same_type(type, call.type)))
                return std::nullopt;
        } else if (!standard_integer(type)) {
            return std::nullopt;
        }
        call.arguments.push_back(actual);
        call.type = type;
    }
    if (model == K::InRange) {
        if (clang_Cursor_getNumTemplateArguments(function) < 1 ||
            clang_Cursor_getTemplateArgumentKind(function, 0) != CXTemplateArgumentKind_Type)
            return std::nullopt;
        call.type = clang_getCanonicalType(clang_Cursor_getTemplateArgumentType(function, 0));
        if (!standard_integer(call.type))
            return std::nullopt;
    }
    return call;
}

Expr computed_expression(const ValueCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                         unsigned depth) {
    if (signature.clause && call.model == K::Gcd)
        return unsupported_expression(cursor, "'std::gcd' requires checked remainders at an evaluated call site "
                                              "(SPEC.md STDOBL-043)");
    if (signature.clause && call.model == K::BitCeil)
        return unsupported_expression(cursor, "'std::bit_ceil' requires a representable result at an evaluated "
                                              "call site (SPEC.md STDOBL-043)");
    Call node;
    node.callee_name = source::describe_model(call.model);
    node.callee_usr = "cppl-library:" + node.callee_name + "#" + symbol_of(clang_getCursorReferenced(cursor));
    node.library = source::LibraryCall{call.model, source::LibraryOperation::ComputeValue, 0};
    for (const CXCursor argument : call.arguments) {
        Expr value = build_expression(argument, signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(value.node))
            return value;
        const Type expected = convert_type(clang_getCursorType(argument));
        // Different extents often instantiate the same iterator overload.
        // They still need distinct pre/postcondition signatures.
        node.callee_usr += "#" + take(clang_getTypeSpelling(clang_getCanonicalType(clang_getCursorType(argument))));
        if (!bridge::same_modeled_value(value.type, expected))
            return unsupported_expression(argument, "the native argument type differs from the value modeled for '" +
                                                        node.callee_name + "'");
        if (source::is_array_algorithm(call.model) && (node.arguments.empty() || !takes_needle(call.model))) {
            if (expected.representation.kind != K::StdArray || !aggregates::structural(expected) ||
                expected.projections.size() > source::kMaxAlgorithmExtent)
                return unsupported_expression(
                    argument,
                    "'" + node.callee_name + "' needs a whole scalar std::array within the algorithm expansion limit");
        }
        node.arguments.push_back(std::move(value));
    }
    if (call.model == K::PrefixEqual &&
        node.arguments[0].type.projections.size() > node.arguments[1].type.projections.size())
        return unsupported_expression(cursor, "std::equal requires at least as many elements in its second range "
                                              "as in its first (SPEC.md STDOBL-043)");
    // A type witness keeps the destination width and signedness in the
    // summary signature without converting (and possibly narrowing) x.
    if (call.model == K::InRange)
        node.arguments.push_back(scalar_constant(convert_type(call.type), 0, cursor));
    if (call.model == K::Gcd && !propose_remainders(node, call, cursor))
        return unsupported_expression(cursor, "'std::gcd' needs constant operands or a zero second operand "
                                              "(SPEC.md STDOBL-043)");
    Expr expression;
    expression.type = convert_type(clang_getCursorType(cursor));
    expression.location = bridge::presumed_location(clang_getCursorLocation(cursor));
    expression.node = std::move(node);
    return expression;
}

} // namespace cppl::clangbridge::detail
