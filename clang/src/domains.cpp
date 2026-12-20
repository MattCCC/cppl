// The proof-only mathematical integers `@Z` and `@N` (SPEC.md 19.1).
//
// The projector writes each `@Z` and `@N` of a specification into the analysis
// text as the scoped enumeration `$Z` or `$N` it declares there, together with
// the operators a domain has (frontend/src/domains.cpp). Clang then resolves
// every operation on a domain value to one of those declarations, so nothing
// here re-derives C++'s overload resolution: a call of one is read back as the
// exact operation it names, at the integer type of width 0 the core gives the
// integers (KERNEL.md 3), whose quotient truncates (SPEC.md CXXTYPE-011). `@N`
// is that type at its nonnegative values; what keeps a value there is owed
// where it is formed (obligations/definedness.cpp).
//
// A domain value has no machine representation, so no implicit conversion
// relates one to a machine integer in either direction, nor `@N` to `@Z`
// (SPEC.md CXXTYPE-007, SPEC.md CXXTYPE-012): a machine operand of a domain
// operation is admitted only as an integer literal, which denotes its exact
// value, and anything else is refused with the explicit conversion that would
// say it.

#include "domains.hpp"

#include "constant_values.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/refinement_index.hpp"
#include "expressions.hpp"
#include "index_definitions.hpp"
#include "places.hpp"
#include "refinement_indices.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::take;

namespace {

constexpr std::string_view kNoImplicitConversion =
    "there is no implicit conversion between a machine integer and a mathematical domain; write @Z(x) or "
    "@N(x) (SPEC.md 19.1)";

// What the domain is written as in the program.
std::string domain_spelling(bool natural) {
    return natural ? "@N" : "@Z";
}

// The same for a collection: its family over its type arguments, each by the
// name it is written with.
std::string collection_spelling(source::MathDomain family, const std::vector<Type>& arguments) {
    std::string spelled = family == source::MathDomain::Sequence ? std::string("@Seq<")
                          : family == source::MathDomain::Set    ? std::string("@Set<")
                                                                 : std::string("@Map<");
    for (std::size_t index = 0; index < arguments.size(); ++index) {
        const Type& argument = arguments[index];
        spelled += index == 0 ? "" : ", ";
        spelled += !argument.refinements.empty()                                  ? argument.refinements.front().name
                   : source::is_math_collection(argument.representation.identity) ? argument.representation.name
                                                                                  : argument.spelling;
    }
    return spelled + ">";
}

std::optional<bool> domain_of_cursor_type(CXCursor cursor) {
    return mathematical_domain(clang_getCanonicalType(clang_getCursorType(cursor)));
}

// Through the nodes Clang inserts around an operand: parentheses and the
// implicit conversions an argument of `long long` receives.
CXCursor unwrapped(CXCursor cursor) {
    while (clang_getCursorKind(cursor) == CXCursor_UnexposedExpr || clang_getCursorKind(cursor) == CXCursor_ParenExpr) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() != 1) {
            break;
        }
        cursor = inner[0];
    }
    return cursor;
}

Type domain_type(bool natural) {
    Type type;
    type.kind = TypeKind::Int;
    type.width = 0;
    type.is_signed = !natural;
    type.spelling = domain_spelling(natural);
    return type;
}

// CXXTYPE-005, CXXTYPE-012. Only a domain operator or a lookup supplies
// a mathematical literal context. Discard the synthetic long long
// conversion, keeping every bit of the source literal before applying
// its mathematical sign. Explicit @Z(x) and @N(x) use C++ evaluation.
std::optional<Expr> domain_literal(CXCursor at, bool natural) {
    auto cursor = unwrapped(at);
    bool negative = false;
    while (clang_getCursorKind(cursor) == CXCursor_UnaryOperator) {
        const auto op = clang_getCursorUnaryOperatorKind(cursor);
        if (op != CXUnaryOperator_Minus && op != CXUnaryOperator_Plus)
            return std::nullopt;
        const auto inner = children_of(cursor);
        if (inner.size() != 1)
            return std::nullopt;
        if (op == CXUnaryOperator_Minus)
            negative = !negative;
        cursor = unwrapped(inner.front());
    }
    if (clang_getCursorKind(cursor) != CXCursor_IntegerLiteral)
        return std::nullopt;
    Expr machine = build_integer_literal(cursor);
    const auto* literal = std::get_if<IntLiteral>(&machine.node);
    if (!literal || !integral(machine.type) || machine.type.width == 0 || machine.type.width > 64 ||
        (machine.type.is_signed && literal->value < 0))
        return unsupported_expression(at, "this integer literal has no exact modeled magnitude (SPEC.md CXXTYPE-014)");
    if (natural && negative && literal->value != 0)
        return unsupported_expression(at, "a negative value is not a valid @N literal (SPEC.md 19.1)");

    Expr result;
    result.type = domain_type(natural);
    result.location = presumed_location(clang_getCursorLocation(at));
    if (literal->value >= 0) {
        result.node = IntLiteral{negative ? -literal->value : literal->value};
    } else {
        // The signed carrier holds the bits of a large unsigned literal.
        // Widen at its original unsigned type, then negate in the domain.
        result.node = Conversion{{std::move(machine)}, true};
        if (negative) {
            Expr negated;
            negated.type = result.type;
            negated.location = result.location;
            negated.node = Minus{{std::move(result)}};
            return negated;
        }
    }
    return result;
}

struct DomainOperator {
    std::string_view spelling;
    BinaryOp op;
};

constexpr auto kOperators = std::to_array<DomainOperator>({
    {"operator+", BinaryOp::Add},
    {"operator-", BinaryOp::Sub},
    {"operator*", BinaryOp::Mul},
    {"operator/", BinaryOp::Div},
    {"operator%", BinaryOp::Rem},
    {"operator<", BinaryOp::Less},
    {"operator<=", BinaryOp::LessEqual},
    {"operator>", BinaryOp::Greater},
    {"operator>=", BinaryOp::GreaterEqual},
    {"operator==", BinaryOp::Equal},
    {"operator!=", BinaryOp::NotEqual},
});

// A call of an operator the projector declared for a domain: one whose every
// parameter is a domain or the `long long` a literal operand is passed as, at
// least one of them a domain. No other declaration can have such a parameter,
// because no code that runs can name a domain.
std::optional<Expr> operator_call(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth) {
    const CXCursor referenced = clang_getCursorReferenced(cursor);
    if (clang_Cursor_isNull(referenced) != 0 || clang_getCursorKind(referenced) != CXCursor_FunctionDecl) {
        return std::nullopt;
    }
    const int parameters = clang_Cursor_getNumArguments(referenced);
    std::optional<bool> natural;
    for (int index = 0; index < parameters; ++index) {
        const CXCursor parameter = clang_Cursor_getArgument(referenced, static_cast<unsigned>(index));
        if (const std::optional<bool> domain = domain_of_cursor_type(parameter)) {
            natural = domain;
        }
    }
    if (!natural.has_value() || !mathematical_namespace(referenced)) {
        return std::nullopt;
    }
    const std::string name = take(clang_getCursorSpelling(referenced));
    const DomainOperator* chosen = nullptr;
    for (const DomainOperator& candidate : kOperators) {
        if (candidate.spelling == name) {
            chosen = &candidate;
        }
    }
    const int arguments = clang_Cursor_getNumArguments(cursor);
    if (chosen == nullptr || arguments != parameters || arguments < 1 || arguments > 2) {
        return unsupported_expression(cursor, "'" + name + "' is not an operation of a mathematical domain");
    }

    std::vector<Expr> operands;
    for (int index = 0; index < arguments; ++index) {
        const CXCursor argument = clang_Cursor_getArgument(cursor, static_cast<unsigned>(index));
        if (domain_of_cursor_type(clang_Cursor_getArgument(referenced, static_cast<unsigned>(index)))) {
            operands.push_back(build_expression(argument, signature, locals, depth + 1));
        } else if (auto literal = domain_literal(argument, *natural)) {
            operands.push_back(std::move(*literal));
        } else {
            return unsupported_expression(argument, std::string(kNoImplicitConversion));
        }
        if (std::holds_alternative<Unsupported>(operands.back().node)) {
            return std::move(operands.back());
        }
    }

    Expr expression;
    expression.type = convert_type(clang_getCursorType(cursor));
    expression.location = presumed_location(clang_getCursorLocation(cursor));
    if (operands.size() == 1) {
        if (chosen->op != BinaryOp::Sub || *natural) {
            return unsupported_expression(cursor, "'" + name + "' is not an operation of a mathematical domain");
        }
        expression.node = Minus{std::move(operands)};
        return expression;
    }
    expression.node = Binary{chosen->op, std::move(operands)};
    return expression;
}

// A lookup channel stores its key and result signature as type metadata. It
// is not a C++ object and no source construct may project those metadata fields.
Type lookup_type(Type key, Type result) {
    Type type;
    type.kind = TypeKind::Value;
    type.spelling = "mathematical lookup";
    type.representation.identity = std::string(source::kMathLookup);
    type.representation.name = type.spelling;
    type.projections = {std::move(key), std::move(result)};
    return type;
}

Type boolean_type() {
    Type type;
    type.kind = TypeKind::Bool;
    type.spelling = "bool";
    return type;
}

Expr observe(Expr subject, std::uint32_t slot, CXCursor at) {
    if (slot >= subject.type.projections.size())
        return unsupported_expression(at, "malformed mathematical collection signature");
    Expr result;
    result.type = subject.type.projections[slot];
    result.location = presumed_location(clang_getCursorLocation(at));
    result.node = Projection{slot, {std::move(subject)}};
    return result;
}

bool collection_copy_constructor(CXCursor cursor) {
    const CXCursor declaration = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(declaration) != CXCursor_Constructor ||
        (!clang_CXXConstructor_isCopyConstructor(declaration) &&
         !clang_CXXConstructor_isMoveConstructor(declaration)) ||
        clang_Cursor_getNumArguments(cursor) != 1)
        return false;
    const auto type = collection_type(clang_getCursorType(cursor), 0, nullptr);
    const auto from = collection_type(clang_getCursorType(clang_Cursor_getArgument(cursor, 0)), 0, nullptr);
    return type && from && type->kind == TypeKind::Value && from->kind == TypeKind::Value &&
           type->representation == from->representation;
}

// Crossing a key's refinement is a proof obligation, not a C++ conversion.
// This compares the erased type recursively while retaining @N/@Z identity.
bool same_math_base_type(const Type& left, const Type& right, unsigned depth = 0) {
    if (depth > 32 || !same_modeled_value(left, right) || left.bit_width != right.bit_width ||
        left.projections.size() != right.projections.size())
        return false;
    for (std::size_t i = 0; i < left.projections.size(); ++i)
        if (!same_math_base_type(left.projections[i], right.projections[i], depth + 1))
            return false;
    return true;
}

std::optional<Expr> collection_call(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth) {
    const int count = clang_Cursor_getNumArguments(cursor);
    if (count < 1)
        return std::nullopt;
    const CXCursor first = clang_Cursor_getArgument(cursor, 0);
    const auto nominal = collection_type(clang_getCursorType(first), 0, nullptr);
    if (!nominal)
        return std::nullopt;
    if (nominal->kind == TypeKind::Unsupported)
        return unsupported_expression(cursor, "the mathematical collection has an unresolved type argument");
    const CXCursor declaration = clang_getCursorReferenced(cursor);
    if (clang_Cursor_isNull(declaration) != 0 || clang_getCursorKind(declaration) != CXCursor_FunctionDecl ||
        !mathematical_namespace(declaration))
        return std::nullopt;
    const std::string name = take(clang_getCursorSpelling(declaration));
    Expr subject = build_expression(first, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(subject.node))
        return subject;
    const auto family = source::math_domain(subject.type.representation.identity);
    if (family == source::MathDomain::Sequence && name == "size" && count == 1)
        return observe(std::move(subject), 0, cursor);
    if (count != 2 || (name != "contains" && name != "at"))
        return unsupported_expression(cursor, "this is not a mathematical collection intrinsic (CXXTYPE-006)");
    std::uint32_t slot = 0;
    if (family == source::MathDomain::Sequence && name == "at")
        slot = 1;
    else if (family == source::MathDomain::Set && name == "contains")
        slot = 0;
    else if (family == source::MathDomain::Map)
        slot = name == "at" ? 1 : 0;
    else
        return unsupported_expression(cursor, "the collection has no such proof intrinsic (CXXTYPE-006)");
    Expr table = observe(std::move(subject), slot, cursor);
    if (source::math_domain(table.type.representation.identity) != source::MathDomain::Lookup ||
        table.type.projections.size() != 2)
        return unsupported_expression(cursor, "malformed mathematical lookup signature");
    const Type key_type = table.type.projections[0];
    const CXCursor argument = clang_Cursor_getArgument(cursor, 1);
    Expr key;
    if (key_type.width == 0 && key_type.kind == TypeKind::Int && !domain_of_cursor_type(argument)) {
        if (auto literal = domain_literal(argument, !key_type.is_signed))
            key = std::move(*literal);
        else
            return unsupported_expression(argument, std::string(kNoImplicitConversion));
    } else {
        key = build_expression(argument, signature, locals, depth + 1);
    }
    if (std::holds_alternative<Unsupported>(key.node))
        return key;
    if (!same_math_base_type(key_type, key.type))
        return unsupported_expression(argument, "the lookup key does not have the mathematical collection's key type");
    Expr result;
    result.type = table.type.projections[1];
    result.location = presumed_location(clang_getCursorLocation(cursor));
    result.node = Element{{std::move(table), std::move(key)}};
    return result;
}

// `@Z(x)` and `@N(x)`: the exact value of a modeled integer, or of the other
// domain's value, at the domain written. A unary minus here belongs
// to the machine expression and must run before the mathematical lift.
Expr conversion_into(CXCursor cursor, CXCursor operand, bool natural, const Signature& signature, const Locals& locals,
                     unsigned depth) {
    const Type source = convert_type(clang_getCursorType(operand));
    const std::optional<bool> from = domain_of_cursor_type(operand);
    if (!from.has_value() && !integral(source)) {
        return unsupported_expression(cursor, "'" + source.spelling + "' is not a modeled integer type, so " +
                                                  domain_spelling(natural) + "(x) has no value for it (SPEC.md 19.1)");
    }
    Expr value = build_expression(operand, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(value.node) || from == natural) {
        return value;
    }
    Expr converted;
    converted.type = domain_type(natural);
    converted.location = presumed_location(clang_getCursorLocation(cursor));
    converted.node = Conversion{{std::move(value)}, true};
    return converted;
}

} // namespace

bool mathematical_namespace(CXCursor cursor) {
    const CXCursor parent = clang_getCursorSemanticParent(cursor);
    return clang_getCursorKind(parent) == CXCursor_Namespace && take(clang_getCursorSpelling(parent)) == "$math" &&
           clang_getCursorKind(clang_getCursorSemanticParent(parent)) == CXCursor_TranslationUnit;
}

bool same_math_value_type(const Type& left, const Type& right) {
    if (!same_modeled_value(left, right) || left.refinements != right.refinements ||
        left.bit_width != right.bit_width || left.projections.size() != right.projections.size())
        return false;
    for (std::size_t i = 0; i < left.projections.size(); ++i)
        if (!same_math_value_type(left.projections[i], right.projections[i]))
            return false;
    return true;
}

bool mathematical_intrinsic_call(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr)
        return false;
    if (collection_copy_constructor(cursor))
        return true;
    const CXCursor declaration = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(declaration) != CXCursor_FunctionDecl || !mathematical_namespace(declaration))
        return false;
    const std::string name = take(clang_getCursorSpelling(declaration));
    if (name == "size" || name == "contains" || name == "at")
        return true;
    for (const DomainOperator& op : kOperators)
        if (name == op.spelling)
            return true;
    return false;
}

namespace {

bool index_marker(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr)
        return false;
    const auto callee = clang_getCursorReferenced(cursor);
    return mathematical_namespace(callee) && take(clang_getCursorSpelling(callee)) == "$indexed";
}

// Never expose a generated alias marker, placeholder index or probe USR
// as if it were the spelling of an unsupported source type.
std::string rejected_collection_spelling(CXType written) {
    auto text = take(clang_getTypeSpelling(written));
    if (!text.contains("$indexed"))
        return text;
    const auto start = text.find('$');
    const auto end = text.find('<', start);
    if (start == std::string::npos || end == std::string::npos)
        return "mathematical collection";
    const auto family = text.substr(start + 1, end - start - 1);
    if (family == "Map" || family == "Seq" || family == "Set")
        return "@" + family + "<...>";
    return "mathematical collection";
}

CXCursor transparent_operand(CXCursor cursor) {
    for (unsigned i = 0; i < kMaxExpressionDepth; ++i) {
        const auto kind = clang_getCursorKind(cursor);
        if (kind != CXCursor_ParenExpr && kind != CXCursor_UnexposedExpr)
            return cursor;
        const auto children = children_of(cursor);
        if (children.size() != 1)
            break;
        cursor = children.front();
    }
    return clang_getNullCursor();
}

// A chain of integral embeddings has the value of its original parameter.
// Check each edge, including the implicit conversions beneath explicit
// casts. A narrowing followed by a widening is not an embedding (DEP-006).
std::optional<CXCursor> bound_parameter(CXCursor cursor, refinement_indices::Integer target) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        const auto actual = refinement_indices::type(cursor);
        if (!actual || !refinement_indices::embeds(*actual, target))
            return std::nullopt;
        const auto kind = clang_getCursorKind(cursor);
        if (kind == CXCursor_DeclRefExpr && clang_getCursorKind(clang_getCursorReferenced(cursor)) == CXCursor_ParmDecl)
            return cursor;
        if (kind != CXCursor_ParenExpr && kind != CXCursor_UnexposedExpr && kind != CXCursor_CXXStaticCastExpr &&
            kind != CXCursor_CStyleCastExpr && kind != CXCursor_CXXFunctionalCastExpr &&
            kind != CXCursor_InitListExpr &&
            (kind != CXCursor_UnaryOperator || clang_getCursorUnaryOperatorKind(cursor) != CXUnaryOperator_Plus))
            return std::nullopt;
        std::optional<CXCursor> operand;
        for (const auto& child : children_of(cursor)) {
            const auto part = clang_getCursorKind(child);
            if (part == CXCursor_TypeRef || part == CXCursor_NamespaceRef)
                continue;
            if (operand || !clang_isExpression(part))
                return std::nullopt;
            operand = child;
        }
        if (!operand)
            return std::nullopt;
        cursor = *operand;
        target = *actual;
    }
    return std::nullopt;
}

// DEP-006. A type has no runtime subtree. Retain the resolved integer
// operations and binder identities in it, without carrying a Clang cursor
// across translation units. C++ promotions and usual arithmetic conversions
// are already explicit in build_expression's result.
std::optional<source::BoundIndex> index_term(const Expr& expr, const Signature& scope, std::uint32_t slot,
                                             std::optional<std::uint32_t> self, IndexExpansion& expansion,
                                             const IndexExpansion::Arguments* arguments = nullptr, unsigned depth = 0) {
    using Op = source::IndexOperation;
    const auto& type = expr.type;
    const bool boolean = type.kind == TypeKind::Bool;
    if (depth >= kMaxExpressionDepth ||
        (!boolean && (type.kind != TypeKind::Int || type.width == 0 || type.width > 64 || type.bit_width != 0)) ||
        !type.representation.rejection.empty())
        return std::nullopt;
    source::BoundIndex result{slot, 0, static_cast<std::uint16_t>(boolean ? 1 : type.width), !boolean && type.is_signed,
                              boolean};
    if (const auto* ref = std::get_if<ParameterRef>(&expr.node)) {
        if (arguments)
            return expansion.substitute(*arguments, ref->index, type, depth);
        if (ref->index < scope.leaves() || (self && ref->index >= *self) ||
            ref->index - scope.leaves() >= scope.parameters.size())
            return std::nullopt;
        const auto declaration = scope.parameters[ref->index - scope.leaves()];
        const auto actual = refinement_indices::type(declaration);
        if (!actual || actual->width != result.width || actual->signedness != result.is_signed ||
            actual->boolean != boolean ||
            clang_isVolatileQualifiedType(clang_getCanonicalType(clang_getCursorType(declaration))))
            return std::nullopt;
        result.parameter = ref->index;
        return result;
    }
    if (const auto* literal = std::get_if<IntLiteral>(&expr.node)) {
        result.operation = Op::Literal;
        result.literal = literal->value;
        return result;
    }
    if (const auto* call = std::get_if<Call>(&expr.node))
        return expansion.apply(*call, scope, result, self, arguments, depth, index_term);
    std::span<const Expr> operands;
    if (const auto* binary = std::get_if<Binary>(&expr.node)) {
        operands = binary->operands;
        switch (binary->op) {
            case BinaryOp::Add:
                result.operation = Op::Add;
                break;
            case BinaryOp::Sub:
                result.operation = Op::Sub;
                break;
            case BinaryOp::Mul:
                result.operation = Op::Mul;
                break;
            case BinaryOp::Div:
                result.operation = Op::Div;
                break;
            case BinaryOp::Rem:
                result.operation = Op::Rem;
                break;
            case BinaryOp::Equal:
                result.operation = Op::Equal;
                break;
            case BinaryOp::NotEqual:
                result.operation = Op::NotEqual;
                break;
            case BinaryOp::Less:
                result.operation = Op::Less;
                break;
            case BinaryOp::LessEqual:
                result.operation = Op::LessEqual;
                break;
            case BinaryOp::Greater:
                result.operation = Op::Greater;
                break;
            case BinaryOp::GreaterEqual:
                result.operation = Op::GreaterEqual;
                break;
            case BinaryOp::And:
                result.operation = Op::And;
                break;
            case BinaryOp::Or:
                result.operation = Op::Or;
                break;
            case BinaryOp::BitAnd:
                result.operation = Op::BitAnd;
                break;
            case BinaryOp::BitOr:
                result.operation = Op::BitOr;
                break;
            case BinaryOp::BitXor:
                result.operation = Op::BitXor;
                break;
            case BinaryOp::ShiftLeft:
                result.operation = scope.cxx20_or_later ? Op::ShiftLeftCxx20 : Op::ShiftLeft;
                break;
            case BinaryOp::ShiftRight:
                result.operation = scope.cxx20_or_later ? Op::ShiftRightCxx20 : Op::ShiftRight;
                break;
            default:
                return std::nullopt;
        }
    } else if (const auto* conversion = std::get_if<Conversion>(&expr.node)) {
        if (conversion->stored || conversion->enumerated || boolean)
            return std::nullopt;
        operands = conversion->operands;
        result.operation = conversion->written ? Op::Cast : Op::Convert;
    } else if (const auto* minus = std::get_if<Minus>(&expr.node)) {
        operands = minus->operands;
        result.operation = Op::Minus;
    } else if (const auto* negation = std::get_if<Negation>(&expr.node)) {
        operands = negation->operands;
        result.operation = Op::Negate;
    } else if (const auto* branch = std::get_if<Conditional>(&expr.node)) {
        operands = branch->operands;
        result.operation = Op::Select;
    } else {
        return std::nullopt;
    }
    for (const auto& operand : operands) {
        auto child = index_term(operand, scope, slot, self, expansion, arguments, depth + 1);
        if (!child)
            return std::nullopt;
        result.operands.push_back(std::move(*child));
    }
    return result;
}

// DEP-006, CXXTYPE-015. Recover each application from the same unevaluated
// call that supplies its carrier. No argument of the zero-instantiated
// identity marker contributes to the actual predicate.
std::optional<Refinement> bound_component(CXCursor application, CXType component, CXCursor owner,
                                          const Signature& scope) {
    const int count = clang_Cursor_getNumArguments(application);
    if (count < 3 || count > 34 ||
        !clang_equalTypes(clang_getCanonicalType(component), clang_getCanonicalType(clang_getCursorType(application))))
        return std::nullopt;
    const auto marker = transparent_operand(clang_Cursor_getArgument(application, 0));
    const auto pointer = clang_getCursorType(marker);
    if (clang_getCursorKind(marker) != CXCursor_CXXStaticCastExpr || pointer.kind != CXType_Pointer)
        return std::nullopt;
    const auto written = clang_getPointeeType(pointer);
    auto alias = refinements_of(marker, written, scope.refinements);
    if (!alias || alias->empty() ||
        !clang_equalTypes(clang_getCanonicalType(component), clang_getCanonicalType(written)))
        return std::nullopt;
    const auto address = transparent_operand(clang_Cursor_getArgument(application, 1));
    const auto named = children_of(address);
    if (clang_getCursorKind(address) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(address) != CXUnaryOperator_AddrOf || named.size() != 1)
        return std::nullopt;
    const auto probe = clang_getCursorReferenced(named.front());
    const auto parameters = parameters_of(probe);
    auto result = alias->front();
    const auto arity = static_cast<unsigned>(count) - 2;
    if (result.identity != take(clang_getCursorSpelling(probe)) || result.arguments.size() != arity ||
        parameters.size() != arity + 1 ||
        !clang_equalTypes(clang_getCanonicalType(component),
                          clang_getCanonicalType(clang_getCursorType(parameters.back()))))
        return std::nullopt;
    result.arguments.clear();
    for (unsigned i = 0; i < arity; ++i) {
        const auto written_argument = clang_Cursor_getArgument(application, i + 2);
        const auto argument = transparent_operand(written_argument);
        const auto expected = refinement_indices::type(parameters[i]);
        if (!expected || !refinement_indices::type(argument))
            return std::nullopt;
        if (const auto parameter = bound_parameter(written_argument, *expected)) {
            const auto declaration = clang_getCursorReferenced(*parameter);
            const auto actual = refinement_indices::type(declaration);
            const auto position = scope.position_of(declaration);
            const auto self = scope.position_of(owner);
            if (!actual || !position || (self && *position >= *self) ||
                clang_isVolatileQualifiedType(clang_getCanonicalType(clang_getCursorType(declaration))) ||
                !refinement_indices::embeds(*actual, *expected))
                return std::nullopt;
            result.bindings.push_back(
                {i, *position, static_cast<std::uint16_t>(actual->width), actual->signedness, actual->boolean});
        } else {
            auto constant = constant_value(argument);
            if (!constant) {
                refinement_indices::Budget budget{.scope = &scope.refinements};
                constant = refinement_indices::evaluate(argument, {}, budget);
                if (budget.guarded_call)
                    constant.reset(); // Rebuild it as a checked application below (PURE-008).
                else if (constant != refinement_indices::constant(argument))
                    return std::nullopt;
            }
            if (constant) {
                if (!refinement_indices::fits(*expected, refinement_indices::exact(*constant)))
                    return std::nullopt;
                result.arguments.push_back(*constant);
                continue;
            }
            const auto actual = refinement_indices::type(written_argument);
            if (!actual || !refinement_indices::embeds(*actual, *expected))
                return std::nullopt;
            IndexExpansion expansion;
            auto tree = index_term(build_expression(written_argument, scope, {}, 0), scope, i, scope.position_of(owner),
                                   expansion);
            if (!tree || tree->width != actual->width || tree->is_signed != actual->signedness ||
                tree->boolean != actual->boolean)
                return std::nullopt;
            // DEP-009 permits explicitly written conversions. A chain
            // that failed the embedding test must retain every reduction,
            // including one followed by a widening back to the source type.
            // Only a written cast can justify a lossy edge on a bare name.
            const auto* base = &*tree;
            bool written_cast = false;
            bool implicit_loss = false;
            while ((base->operation == source::IndexOperation::Cast ||
                    base->operation == source::IndexOperation::Convert) &&
                   base->operands.size() == 1) {
                const auto& operand = base->operands.front();
                if (base->operation == source::IndexOperation::Cast)
                    written_cast = true;
                else if (!refinement_indices::embeds({operand.width, operand.is_signed, operand.boolean},
                                                     {base->width, base->is_signed, base->boolean}))
                    implicit_loss = true;
                base = &operand;
            }
            if ((base->operation == source::IndexOperation::Parameter &&
                 ((!written_cast && !expansion.unfolded) || implicit_loss)) ||
                (base->operation == source::IndexOperation::Literal && !expansion.unfolded))
                return std::nullopt;
            result.bindings.push_back(std::move(*tree));
        }
    }
    return result;
}

std::optional<Type> collection_model(CXType written, unsigned depth, const RefinementScope* known, CXCursor owner,
                                     std::span<const CXCursor>& applications, const Signature* scope) {
    CXType canonical = clang_getCanonicalType(written);
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference)
        canonical = clang_getCanonicalType(clang_getPointeeType(canonical));
    if (canonical.kind != CXType_Record)
        return std::nullopt;
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    CXCursor primary = clang_getSpecializedCursorTemplate(declaration);
    if (clang_Cursor_isNull(primary) != 0)
        primary = declaration;
    if (!mathematical_namespace(primary))
        return std::nullopt;
    const std::string name = take(clang_getCursorSpelling(primary));
    const auto family = name == "$Seq"   ? source::MathDomain::Sequence
                        : name == "$Set" ? source::MathDomain::Set
                        : name == "$Map" ? source::MathDomain::Map
                                         : source::MathDomain::None;
    if (family == source::MathDomain::None)
        return std::nullopt;
    const auto refused = [&](std::string reason) {
        Type result;
        result.spelling = rejected_collection_spelling(written);
        result.representation.rejection = std::move(reason);
        return result;
    };
    if (clang_isVolatileQualifiedType(canonical))
        return refused("a volatile collection has no proof-only value (SPEC.md CXXTYPE-005)");
    const int count = family == source::MathDomain::Map ? 2 : 1;
    if (depth >= 32 || clang_Type_getNumTemplateArguments(canonical) != count)
        return refused("collection arguments are unresolved or exceed 32 levels (SPEC.md CXXTYPE-015)");
    // Follow the written alias before inspecting its arguments. The canonical
    // specialization alone may have discarded a verification-level alias.
    CXType spelling = written;
    for (unsigned step = 0; step < 32; ++step) {
        if (spelling.kind == CXType_LValueReference || spelling.kind == CXType_RValueReference) {
            spelling = clang_getPointeeType(spelling);
            continue;
        }
        // The number of arguments is not enough: an ordinary alias template
        // can reorder, repeat or transform its arguments. Only the resolved
        // collection template itself supplies the actual channel telescope.
        CXCursor written_decl = clang_getTypeDeclaration(spelling);
        CXCursor written_primary = clang_getSpecializedCursorTemplate(written_decl);
        if (clang_Cursor_isNull(written_primary) != 0)
            written_primary = written_decl;
        if (clang_Type_getNumTemplateArguments(spelling) == count &&
            clang_equalCursors(clang_getCanonicalCursor(written_primary), clang_getCanonicalCursor(primary)) != 0)
            break;
        if (spelling.kind == CXType_Elaborated) {
            spelling = clang_Type_getNamedType(spelling);
            continue;
        }
        const CXType next = clang_getTypedefDeclUnderlyingType(clang_getTypeDeclaration(spelling));
        if (next.kind == CXType_Invalid)
            break;
        spelling = next;
    }
    CXCursor written_decl = clang_getTypeDeclaration(spelling);
    CXCursor written_primary = clang_getSpecializedCursorTemplate(written_decl);
    if (clang_Cursor_isNull(written_primary) != 0)
        written_primary = written_decl;
    const bool resolved_telescope =
        clang_Type_getNumTemplateArguments(spelling) == count &&
        clang_equalCursors(clang_getCanonicalCursor(written_primary), clang_getCanonicalCursor(primary)) != 0;
    if (!resolved_telescope) {
        if (known != nullptr && !known->empty())
            return refused("cannot resolve refinements in the written collection arguments (SPEC.md REFINE-015)");
        spelling = canonical;
    }
    std::vector<Type> arguments;
    for (int i = 0; i < count; ++i) {
        CXType argument = clang_Type_getTemplateArgumentAsType(spelling, static_cast<unsigned>(i));
        if (argument.kind == CXType_Invalid) {
            if (known != nullptr && !known->empty())
                return refused("a collection argument lost its written refinement identity (SPEC.md REFINE-015)");
            argument = clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(i));
        }
        // Only the enclosing probe's parameter may be a reference. A
        // nested collection must itself denote a value, just like a leaf.
        const auto argument_kind = clang_getCanonicalType(argument).kind;
        if (argument_kind == CXType_LValueReference || argument_kind == CXType_RValueReference)
            return refused("a collection element cannot be a reference (SPEC.md CXXTYPE-005)");
        if (known && !applications.empty() && index_marker(applications.front()) &&
            take(clang_getTypeSpelling(argument)).starts_with("decltype(::$math::$indexed(")) {
            const auto bound = scope ? bound_component(applications.front(), argument, owner, *scope) : std::nullopt;
            if (!bound)
                return refused(
                    "a collection index must resolve to a representable constant, a defined integer "
                    "expression over earlier binders, or an earlier integral binder with a "
                    "value-preserving conversion (SPEC.md DEP-006, CXXTYPE-015). A call must owe no precondition "
                    "unless its guard is checked at the application (SPEC.md DEP-009, PURE-008)");
            applications = applications.subspan(1);
            Type resolved = convert_type(clang_getCanonicalType(argument), depth + 1, ReferenceModel::Opaque, known);
            if ((resolved.kind != TypeKind::Int && resolved.kind != TypeKind::Bool &&
                 resolved.kind != TypeKind::Value) ||
                !resolved.representation.rejection.empty())
                return refused("a dependent collection component has no modeled carrier (SPEC.md DEP-007)");
            resolved.refinements = {*bound};
            arguments.push_back(std::move(resolved));
            continue;
        }
        auto nested = collection_model(argument, depth + 1, known, owner, applications, scope);
        if (nested && !nested->representation.rejection.empty())
            return refused(std::move(nested->representation.rejection));
        Type resolved = nested ? std::move(*nested) : convert_type(argument, depth + 1, ReferenceModel::Opaque, known);
        if (resolved.kind == TypeKind::Unsupported || resolved.kind == TypeKind::Void ||
            resolved.kind == TypeKind::Proposition || !resolved.representation.rejection.empty())
            return refused("the collection contains a type with no formal value model (SPEC.md CXXTYPE-005)");
        if (known != nullptr) {
            auto refined = refinements_of(owner, argument, *known, &applications);
            if (!refined)
                return refused("the collection's refinement argument cannot be resolved: " + refined.error().message);
            resolved.refinements = std::move(*refined);
        }
        arguments.push_back(std::move(resolved));
    }
    const std::string usr = take(clang_getCursorUSR(declaration));
    if (usr.empty())
        return refused("the collection specialization has no resolved identity (SPEC.md CXXTYPE-015)");
    Type result;
    result.kind = TypeKind::Value;
    result.spelling = take(clang_getTypeSpelling(canonical));
    result.representation.name = collection_spelling(family, arguments);
    if (family == source::MathDomain::Sequence) {
        result.representation.identity = std::string(source::kMathSequence) + usr;
        result.projections = {domain_type(true), lookup_type(domain_type(true), std::move(arguments[0]))};
    } else if (family == source::MathDomain::Set) {
        result.representation.identity = std::string(source::kMathSet) + usr;
        result.projections = {lookup_type(std::move(arguments[0]), boolean_type())};
    } else {
        result.representation.identity = std::string(source::kMathMap) + usr;
        result.projections = {lookup_type(arguments[0], boolean_type()),
                              lookup_type(std::move(arguments[0]), std::move(arguments[1]))};
    }
    return result;
}

} // namespace

std::optional<Type> collection_type(CXType written, unsigned depth, const RefinementScope* known, CXCursor owner,
                                    const Signature* scope) {
    // CXXTYPE-006, CXXTYPE-015. Clang places references from nested
    // template arguments on the enclosing declaration, in source order.
    // Traverse the written types in that order. Each alias must match its
    // own declaration and exact expression extent, including repeated uses
    // of one family with different indices on the two sides of a map.
    std::vector<CXCursor> references;
    bool ordered = true;
    const auto kind = clang_getCanonicalType(written).kind;
    if ((kind == CXType_Record || kind == CXType_LValueReference || kind == CXType_RValueReference) && known &&
        !known->empty() && !clang_Cursor_isNull(owner)) {
        for (const auto child : children_of(owner)) {
            if (index_marker(child) ||
                (clang_getCursorKind(child) == CXCursor_TemplateRef &&
                 clang_getCursorKind(clang_getCursorReferenced(child)) == CXCursor_TypeAliasTemplateDecl)) {
                if (!references.empty() && physical_offset(references.back()) >= physical_offset(child))
                    ordered = false;
                references.push_back(child);
            }
        }
    }
    std::span<const CXCursor> applications(references);
    auto result = collection_model(written, depth, known, owner, applications, scope);
    if (result && result->kind == TypeKind::Value && (!ordered || !applications.empty())) {
        Type refused;
        refused.spelling = rejected_collection_spelling(written);
        refused.representation.rejection = "unmatched collection argument reference (SPEC.md CXXTYPE-015, REFINE-015)";
        return refused;
    }
    return result;
}

std::optional<bool> mathematical_domain(CXType canonical) {
    if (canonical.kind != CXType_Enum) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    if (!mathematical_namespace(declaration)) {
        return std::nullopt;
    }
    const std::string name = take(clang_getCursorSpelling(declaration));
    if (name == "$Z") {
        return false;
    }
    if (name == "$N") {
        return true;
    }
    return std::nullopt;
}

std::optional<Expr> domain_expression(CXCursor cursor, const Signature& signature, const Locals& locals,
                                      unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_CallExpr) {
        if (collection_copy_constructor(cursor)) {
            auto target = collection_type(clang_getCursorType(cursor), 0, &signature.refinements);
            Expr source = build_expression(clang_Cursor_getArgument(cursor, 0), signature, locals, depth + 1);
            if (std::holds_alternative<Unsupported>(source.node))
                return source;
            if (!target || target->kind != TypeKind::Value || !same_math_value_type(source.type, *target))
                return unsupported_expression(cursor,
                                              "a mathematical collection copy must preserve its exact formal type");
            // No constructor, runtime object or new logical inhabitant is
            // produced. Clang's synthetic copy is the same proof-only value.
            return source;
        }
        if (auto observed = collection_call(cursor, signature, locals, depth))
            return observed;
        return operator_call(cursor, signature, locals, depth);
    }
    if (kind != CXCursor_CXXStaticCastExpr && kind != CXCursor_CStyleCastExpr &&
        kind != CXCursor_CXXFunctionalCastExpr) {
        return std::nullopt;
    }
    CXCursor operand = clang_getNullCursor();
    for (const CXCursor child : children_of(cursor)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            operand = child;
        }
    }
    const std::optional<bool> into = domain_of_cursor_type(cursor);
    const std::optional<bool> from =
        clang_Cursor_isNull(operand) != 0 ? std::nullopt : domain_of_cursor_type(unwrapped(operand));
    if (!into.has_value() && !from.has_value()) {
        return std::nullopt;
    }
    if (!into.has_value()) {
        return unsupported_expression(
            cursor, "a value of " + domain_spelling(*from) +
                        " has no conversion back to a machine integer: relate the two by stating that the machine "
                        "value equals it, as " +
                        domain_spelling(*from) + "(x) == e (SPEC.md CXXTYPE-007)");
    }
    if (kind != CXCursor_CXXFunctionalCastExpr || clang_Cursor_isNull(operand) != 0) {
        return unsupported_expression(cursor, "a conversion into " + domain_spelling(*into) + " is written " +
                                                  domain_spelling(*into) + "(x) (SPEC.md 19.1)");
    }
    return conversion_into(cursor, operand, *into, signature, locals, depth);
}

bool declared_constexpr(CXCursor declaration) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(declaration);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(declaration), &tokens, &count);
    const std::string name = take(clang_getCursorSpelling(declaration));
    bool constant_expression = false;
    for (unsigned index = 0; index < count; ++index) {
        const std::string spelled = take(clang_getTokenSpelling(unit, tokens[index]));
        if (spelled == name || spelled == "=" || spelled == "{") {
            break;
        }
        constant_expression = constant_expression || spelled == "constexpr";
    }
    clang_disposeTokens(unit, tokens, count);
    return constant_expression;
}

// Whether C++ guarantees the value Clang computes for the constant `variable`:
// a `constexpr` initializer is checked to be a constant expression, and a
// literal, a negated one or an enumerator performs no operation that could be
// undefined. Clang folds any other initializer it can, the overflowing
// `2147483647 + 1` included, which no constant expression is ([expr.const]);
// a read of such a constant is lowered as its initializer (constants.cpp).
bool initializer_is_checked(CXCursor variable) {
    CXCursor declaration = clang_getCursorDefinition(variable);
    if (clang_Cursor_isNull(declaration) != 0) {
        declaration = variable;
    }
    if (declared_constexpr(declaration)) {
        return true;
    }
    CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    for (unsigned depth = 0; depth < kMaxExpressionDepth && clang_Cursor_isNull(initializer) == 0; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(initializer);
        const std::vector<CXCursor> inner = children_of(initializer);
        const bool sign =
            kind == CXCursor_UnaryOperator && (clang_getCursorUnaryOperatorKind(initializer) == CXUnaryOperator_Minus ||
                                               clang_getCursorUnaryOperatorKind(initializer) == CXUnaryOperator_Plus);
        if ((kind != CXCursor_UnexposedExpr && kind != CXCursor_ParenExpr && kind != CXCursor_InitListExpr && !sign) ||
            inner.size() != 1) {
            break;
        }
        initializer = inner.front();
    }
    const CXCursorKind kind = clang_getCursorKind(initializer);
    // A floating literal is the value of a floating constant, finite where a
    // conversion between the two formats does not overflow, which floating.cpp
    // checks; converted to an integer, it may be one the type does not hold.
    const bool floating = convert_type(clang_getCursorType(declaration)).kind == TypeKind::Float;
    return kind == CXCursor_IntegerLiteral || kind == CXCursor_CharacterLiteral ||
           kind == CXCursor_CXXBoolLiteralExpr || (floating && kind == CXCursor_FloatingLiteral) ||
           (kind == CXCursor_DeclRefExpr &&
            clang_getCursorKind(clang_getCursorReferenced(initializer)) == CXCursor_EnumConstantDecl);
}

} // namespace cppl::clangbridge::detail
