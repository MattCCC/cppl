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

#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/math_domain.hpp"
#include "expressions.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <limits>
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

// The value of an integer literal, negated as many times as a unary minus is
// written before it, or nothing when the operand is anything else or its value
// is outside what the bridge carries.
std::optional<std::int64_t> literal_value(CXCursor cursor) {
    cursor = unwrapped(cursor);
    if (clang_getCursorKind(cursor) == CXCursor_UnaryOperator &&
        clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_Minus) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() != 1) {
            return std::nullopt;
        }
        const std::optional<std::int64_t> value = literal_value(inner[0]);
        if (!value || *value == std::numeric_limits<std::int64_t>::min()) {
            return std::nullopt;
        }
        return -*value;
    }
    if (clang_getCursorKind(cursor) != CXCursor_IntegerLiteral) {
        return std::nullopt;
    }
    CXEvalResult evaluated = clang_Cursor_Evaluate(cursor);
    if (evaluated == nullptr) {
        return std::nullopt;
    }
    std::optional<std::int64_t> value;
    if (clang_EvalResult_getKind(evaluated) == CXEval_Int) {
        if (clang_EvalResult_isUnsignedInt(evaluated) == 0) {
            value = static_cast<std::int64_t>(clang_EvalResult_getAsLongLong(evaluated));
        } else if (const unsigned long long magnitude = clang_EvalResult_getAsUnsigned(evaluated);
                   magnitude <= static_cast<unsigned long long>(std::numeric_limits<std::int64_t>::max())) {
            value = static_cast<std::int64_t>(magnitude);
        }
    }
    clang_EvalResult_dispose(evaluated);
    return value;
}

Type domain_type(bool natural) {
    Type type;
    type.kind = TypeKind::Int;
    type.width = 0;
    type.is_signed = !natural;
    type.spelling = domain_spelling(natural);
    return type;
}

Expr literal_expression(CXCursor at, std::int64_t value, bool natural) {
    if (natural && value < 0) {
        return unsupported_expression(at, "a negative value is not a valid @N literal (SPEC.md 19.1)");
    }
    Expr literal;
    literal.type = domain_type(natural);
    literal.location = presumed_location(clang_getCursorLocation(at));
    literal.node = IntLiteral{value};
    return literal;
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
        } else if (const std::optional<std::int64_t> value = literal_value(argument)) {
            operands.push_back(literal_expression(argument, *value, *natural));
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
        if (const auto literal = literal_value(argument))
            key = literal_expression(argument, *literal, !key_type.is_signed);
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
// domain's value, at the domain written. A literal is that value directly.
Expr conversion_into(CXCursor cursor, CXCursor operand, bool natural, const Signature& signature, const Locals& locals,
                     unsigned depth) {
    if (const std::optional<std::int64_t> value = literal_value(operand)) {
        return literal_expression(cursor, *value, natural);
    }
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

std::optional<Type> collection_type(CXType written, unsigned depth, const std::vector<Selection::Refinement>* known) {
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
        result.spelling = take(clang_getTypeSpelling(written));
        result.representation.rejection = std::move(reason);
        return result;
    };
    const int count = family == source::MathDomain::Map ? 2 : 1;
    if (depth >= 32 || clang_Type_getNumTemplateArguments(canonical) != count)
        return refused("mathematical collection type arguments are unresolved or too deep");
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
            return refused("the collection's written type arguments cannot be inspected for refinements");
        spelling = canonical;
    }
    std::vector<Type> arguments;
    for (int i = 0; i < count; ++i) {
        CXType argument = clang_Type_getTemplateArgumentAsType(spelling, static_cast<unsigned>(i));
        if (argument.kind == CXType_Invalid) {
            if (known != nullptr && !known->empty())
                return refused("a collection type argument lost its written refinement identity");
            argument = clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(i));
        }
        Type resolved = convert_type(argument, depth + 1, ReferenceModel::Opaque, known);
        if (resolved.kind == TypeKind::Unsupported || resolved.kind == TypeKind::Void ||
            resolved.kind == TypeKind::Proposition || !resolved.representation.rejection.empty())
            return refused("the collection contains a type with no formal value model");
        if (known != nullptr) {
            auto refined = refinements_of(clang_getNullCursor(), argument, *known);
            if (!refined)
                return refused("the collection's refinement argument cannot be resolved: " + refined.error().message);
            // A non-indexed alias is recoverable from its physical declaration.
            // An indexed alias whose argument was canonicalized away must fail
            // in refinements_of, not silently lose its predicate.
            resolved.refinements = std::move(*refined);
        }
        arguments.push_back(std::move(resolved));
    }
    const std::string usr = take(clang_getCursorUSR(declaration));
    if (usr.empty())
        return refused("the mathematical collection specialization has no resolved identity");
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
