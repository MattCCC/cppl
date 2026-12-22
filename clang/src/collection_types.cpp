// The analysis-only mathematical collections `@Seq`, `@Set` and `@Map` as
// types (SPEC.md CXXTYPE-006, CXXTYPE-015).
//
// The projector declares each family as a class template of its own `$math`
// namespace (frontend/src/domains.cpp). The bridge recovers a collection from
// the resolved template declaration, never from the printed C++ type, and
// models it as a proof-only value whose projections are its observation
// channels: a sequence its length and its lookup from indices, a set its
// membership lookup, a map its membership and value lookups. A dependent
// component, `@Seq<Fin<n>>`, keeps the index term its refinement applies.

#include "constant_values.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/refinement_index.hpp"
#include "domains.hpp"
#include "expressions.hpp"
#include "index_definitions.hpp"
#include "places.hpp"
#include "refinement_indices.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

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

} // namespace cppl::clangbridge::detail
