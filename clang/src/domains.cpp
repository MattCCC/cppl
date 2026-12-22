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

#include "call_objects.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/math_domain.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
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

// Whether `declaration` is a member function of `$Seq`, `$Set` or `$Map`, the
// collection templates the projector declares in `$math`.
bool collection_member(CXCursor declaration) {
    if (clang_getCursorKind(declaration) != CXCursor_CXXMethod)
        return false;
    const CXCursor record = clang_getCursorSemanticParent(declaration);
    CXCursor primary = clang_getSpecializedCursorTemplate(record);
    if (clang_Cursor_isNull(primary) != 0)
        primary = record;
    const std::string family = take(clang_getCursorSpelling(primary));
    return mathematical_namespace(primary) && (family == "$Seq" || family == "$Set" || family == "$Map");
}

// CXXTYPE-006. A collection observation as a call writes it: the free function
// `size(s)`, `contains(s, k)` or `at(s, i)`, or the member of the collection
// that names the same observation, `s.size()`, `s.contains(k)`, `s.at(i)` or
// `s[i]`. Both spellings are one operation on the same subject and key.
struct Observation {
    std::string name;
    CXCursor subject = clang_getNullCursor();
    std::vector<CXCursor> keys;
    bool member = false;
};

std::optional<Observation> observation_of(CXCursor cursor) {
    const CXCursor declaration = clang_getCursorReferenced(cursor);
    const int count = clang_Cursor_getNumArguments(cursor);
    if (clang_Cursor_isNull(declaration) != 0 || count < 0)
        return std::nullopt;
    Observation observation;
    observation.name = take(clang_getCursorSpelling(declaration));
    const auto arguments_from = [&](int first) {
        for (int index = first; index < count; ++index)
            observation.keys.push_back(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index)));
    };
    if (clang_getCursorKind(declaration) == CXCursor_FunctionDecl) {
        if (count < 1 || !mathematical_namespace(declaration))
            return std::nullopt;
        observation.subject = clang_Cursor_getArgument(cursor, 0);
        arguments_from(1);
        return observation;
    }
    if (!collection_member(declaration))
        return std::nullopt;
    observation.member = true;
    if (operator_form(cursor, declaration)) {
        observation.subject = clang_Cursor_getArgument(cursor, 0);
        arguments_from(1);
        return observation;
    }
    const std::vector<CXCursor> children = children_of(cursor);
    if (!children.empty() && clang_getCursorKind(children.front()) == CXCursor_MemberRefExpr)
        observation.subject = accessed_object(children.front()).value_or(clang_getNullCursor());
    arguments_from(0);
    return observation;
}

std::optional<Expr> collection_call(CXCursor cursor, const Signature& signature, const Locals& locals, unsigned depth) {
    const std::optional<Observation> observation = observation_of(cursor);
    if (!observation)
        return std::nullopt;
    const auto nominal = clang_Cursor_isNull(observation->subject) != 0
                             ? std::nullopt
                             : collection_type(clang_getCursorType(observation->subject), 0, nullptr);
    if (!nominal && observation->member)
        return unsupported_expression(cursor, "this is not a mathematical collection intrinsic (CXXTYPE-006)");
    if (!nominal)
        return std::nullopt;
    if (nominal->kind == TypeKind::Unsupported)
        return unsupported_expression(cursor, "the mathematical collection has an unresolved type argument");
    const std::string name = observation->name == "operator[]" && observation->member ? "at" : observation->name;
    const std::size_t count = observation->keys.size() + 1;
    Expr subject = build_expression(observation->subject, signature, locals, depth + 1);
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
    const CXCursor argument = observation->keys.front();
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

Type domain_type(bool natural) {
    Type type;
    type.kind = TypeKind::Int;
    type.width = 0;
    type.is_signed = !natural;
    type.spelling = domain_spelling(natural);
    return type;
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
    const std::string name = take(clang_getCursorSpelling(declaration));
    if (collection_member(declaration))
        return name == "size" || name == "contains" || name == "at" || name == "operator[]";
    if (clang_getCursorKind(declaration) != CXCursor_FunctionDecl || !mathematical_namespace(declaration))
        return false;
    if (name == "size" || name == "contains" || name == "at")
        return true;
    for (const DomainOperator& op : kOperators)
        if (name == op.spelling)
            return true;
    return false;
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
