#include "product_comparison.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "collect.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "expressions.hpp"
#include "implementation_entities.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "three_way.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// The comparison of two arrays, pairs or tuples is written out over their
// components. Equality needs every component, order the first differing
// component. A scalar is compared as a built-in comparison compares it:
// an integer and `bool` at the type C++ promotes them to, an enumeration at its
// own. What the conjunction reads must owe nothing: C++ evaluates both operands
// whole before the operator compares anything, and an obligation standing
// beneath `&&` would be owed only where the components before it are equal.
namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

using K = source::RepresentationKind;

CXType object_type(CXType type) {
    CXType canonical = clang_getCanonicalType(type);
    if (canonical.kind == CXType_LValueReference || canonical.kind == CXType_RValueReference) {
        canonical = clang_getCanonicalType(clang_getPointeeType(canonical));
    }
    return clang_getUnqualifiedType(canonical);
}

bool compared_by_component(const Type& type) {
    return (source::is_product(type.representation.kind) || type.representation.kind == K::StdArray) &&
           type.representation.rejection.empty();
}

// The type of the component of `object` at `index`: a template argument of a
// pair or a tuple, and an array's element type.
std::optional<CXType> component_type(CXType object, const Type& type, std::size_t index) {
    const std::vector<CXType> arguments = component_types(object);
    const std::size_t position = type.representation.kind == K::StdArray ? 0 : index;
    if (position >= arguments.size() || arguments[position].kind == CXType_Invalid) {
        return std::nullopt;
    }
    return arguments[position];
}

// Whether a conversion from `from` keeps every value, and so owes nothing.
bool widens(const Type& from, const Type& to) {
    if (from.kind == TypeKind::Bool) {
        return integral(to);
    }
    if (!integral(from) || !integral(to)) {
        return false;
    }
    const auto width = from.bit_width != 0 ? from.bit_width : from.width;
    return from.is_signed == to.is_signed ? width <= to.width : !from.is_signed && width < to.width;
}

// Whether `value` is read without owing anything.
bool settled(const Expr& value, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    const auto all = [&](const std::vector<Expr>& operands) {
        return std::ranges::all_of(operands, [&](const Expr& operand) { return settled(operand, depth + 1); });
    };
    if (std::holds_alternative<ParameterRef>(value.node) || std::holds_alternative<PlaceRef>(value.node) ||
        std::holds_alternative<IntLiteral>(value.node) || std::holds_alternative<CaseBinder>(value.node)) {
        return true;
    }
    if (const auto* projection = std::get_if<Projection>(&value.node)) {
        return all(projection->operands);
    }
    if (const auto* whole = std::get_if<Aggregate>(&value.node)) {
        return all(whole->operands);
    }
    if (const auto* entry = std::get_if<EntryValue>(&value.node)) {
        return all(entry->operands);
    }
    if (const auto* conversion = std::get_if<Conversion>(&value.node)) {
        return !conversion->stored && conversion->operands.size() == 1 &&
               widens(conversion->operands.front().type, value.type) && all(conversion->operands);
    }
    return false;
}

// The component of `whole` at `index`.
Expr component_of(const Expr& whole, std::uint32_t index) {
    if (const auto* held = std::get_if<Aggregate>(&whole.node); held != nullptr && index < held->operands.size()) {
        return held->operands[index];
    }
    Expr component;
    component.type = whole.type.projections[index];
    component.location = whole.location;
    if (const auto* entry = std::get_if<EntryValue>(&whole.node); entry != nullptr && entry->operands.size() == 1) {
        component.node = EntryValue{{component_of(entry->operands.front(), index)}};
        return component;
    }
    component.node = Projection{index, {whole}};
    return component;
}

// Both operands of one comparison, read in one frame.
struct Comparison {
    const Signature& signature;
    const Locals& locals;
    CXCursor at;
    std::vector<Expr> equal; // one per scalar compared, in order
    std::optional<std::string> refusal;
    std::vector<Expr> less = {};
    bool ordered = false;

    Expr operand(CXCursor written, const Type& type, CXType object, unsigned depth);
    void compare(const Expr& left, const Expr& right, const Type& type, CXType object, unsigned depth);
    void compare_scalars(const Expr& left, const Expr& right, const Type& type, CXType object);
};

// The value `written` has, as the product of its components where it is a
// construction from them.
Expr Comparison::operand(CXCursor written, const Type& type, CXType object, unsigned depth) {
    const std::optional<ProductConstruction> made = product_construction(written);
    if (!made.has_value()) {
        Expr value = build_expression(written, signature, locals, depth + 1);
        if (!std::holds_alternative<Unsupported>(value.node) && !same_modeled_value(type, value.type)) {
            return unsupported_expression(written, "a value compared as '" + type.spelling + "' is of type '" +
                                                       value.type.spelling + "', which is not modeled");
        }
        return value;
    }
    if (made->refusal.has_value()) {
        return unsupported_expression(written, "the '" + type.spelling + "' compared " + *made->refusal);
    }
    if (made->converting || made->elements.size() != type.projections.size() || depth > kMaxExpressionDepth) {
        return unsupported_expression(written, "the '" + type.spelling +
                                                   "' compared is not constructed from one value for each component; "
                                                   "name it in a local of its own");
    }
    Aggregate whole;
    for (std::size_t index = 0; index < type.projections.size(); ++index) {
        const Type& component = type.projections[index];
        const CXCursor element = made->elements[index];
        const std::optional<CXType> declared = component_type(object, type, index);
        if (!declared.has_value()) {
            return unsupported_expression(written, "the components of '" + type.spelling + "' could not be resolved");
        }
        Expr value = operand(element, component, *declared, depth + 1);
        if (scalar_type(component) && std::holds_alternative<Unsupported>(value.node)) {
            // Converted to the component's type, as its constructor does.
            Expr given = build_expression(element, signature, locals, depth + 1);
            if (std::holds_alternative<Unsupported>(given.node)) {
                return given;
            }
            std::optional<Expr> converted = scalar_conversion(std::move(given), component, element);
            if (!converted.has_value()) {
                return value;
            }
            value = std::move(*converted);
        }
        if (std::holds_alternative<Unsupported>(value.node)) {
            return value;
        }
        whole.operands.push_back(std::move(value));
    }
    Expr value;
    value.type = type;
    value.location = presumed_location(clang_getCursorLocation(written));
    value.node = std::move(whole);
    return value;
}

void Comparison::compare_scalars(const Expr& left, const Expr& right, const Type& type, CXType object) {
    const bool enumeration = !type.representation.identity.empty();
    if (ordered && (enumeration || (type.kind != TypeKind::Int && type.kind != TypeKind::Bool))) {
        refusal = "ordering requires built-in integer or bool components";
        return;
    }
    if ((type.kind != TypeKind::Int && type.kind != TypeKind::Bool) ||
        (enumeration && (type.representation.kind != K::ScopedEnum || overloads(object, "operator==")))) {
        refusal = "a component of type '" + type.spelling +
                  "' is compared, which is modeled only for integers, 'bool' and enumerations the program declares no "
                  "'operator==' of";
        return;
    }
    Expr first = left;
    Expr second = right;
    if (!enumeration) {
        const std::optional<Type> promoted = promoted_type(type, object, signature.int_width);
        if (!promoted.has_value()) {
            refusal = "a component of type '" + type.spelling + "' is compared at a type that is not established";
            return;
        }
        if (!same_modeled_value(*promoted, type)) {
            first = integral_conversion(std::move(first), *promoted, at, false);
            second = integral_conversion(std::move(second), *promoted, at, false);
        }
    }
    Expr same;
    same.type = convert_type(clang_getCursorType(at));
    same.location = presumed_location(clang_getCursorLocation(at));
    if (ordered) {
        Expr before;
        before.type = same.type;
        before.location = same.location;
        before.node = Binary{BinaryOp::Less, {first, second}};
        less.push_back(std::move(before));
    }
    same.node = Binary{BinaryOp::Equal, {std::move(first), std::move(second)}};
    equal.push_back(std::move(same));
}

void Comparison::compare(const Expr& left, const Expr& right, const Type& type, CXType object, unsigned depth) {
    if (refusal.has_value()) {
        return;
    }
    if (equal.size() >= kMaxTrackedLeaves || depth > kMaxPlaceDepth) {
        refusal = "it compares more components than the proof resource limit allows";
        return;
    }
    if (!compared_by_component(type)) {
        compare_scalars(left, right, type, object);
        return;
    }
    for (std::uint32_t index = 0; index < type.projections.size(); ++index) {
        const std::optional<CXType> declared = component_type(object, type, index);
        if (!declared.has_value()) {
            refusal = "the components of '" + type.spelling + "' could not be resolved";
            return;
        }
        compare(component_of(left, index), component_of(right, index), type.projections[index], *declared, depth + 1);
    }
}

// Whether `operand` names an array through a reference parameter, whose elements
// a body does not follow (SPEC.md STDMODEL-011).
bool referenced_array(CXCursor operand, const Expr& value) {
    const CXCursor named = strip_parens(operand);
    return std::holds_alternative<ParameterRef>(value.node) && value.type.representation.kind == K::StdArray &&
           clang_getCursorKind(named) == CXCursor_DeclRefExpr &&
           source::aliases_storage(passing_of(clang_getCursorType(clang_getCursorReferenced(named))));
}

Expr logical(BinaryOp op, Expr first, Expr second) {
    Expr result;
    result.type = first.type;
    result.location = first.location;
    result.node = Binary{op, {std::move(first), std::move(second)}};
    return result;
}

Expr opposite_of(Expr value) {
    Expr result;
    result.type = value.type;
    result.location = value.location;
    result.node = Negation{{std::move(value)}};
    return result;
}

// [optional.relops]. No payload is touched until both state checks
// hold. The ordinary Get summaries owe their engagement preconditions.
Expr optional_less(Comparison& made, const Expr& left, const Expr& right, CXType object) {
    const auto& type = left.type;
    if (type.projections.size() != 2 || type.projections.front().kind != TypeKind::Bool)
        return unsupported_expression(made.at, "optional comparison requires a state and one payload");
    const auto& payload = type.projections[1];
    const auto get = [&](const Expr& value) {
        return library_call({K::Optional, source::LibraryOperation::Get, 1}, type,
                            library_name(K::Optional, "operator*"), {value}, payload, made.at);
    };
    made.compare_scalars(get(left), get(right), payload, clang_Type_getTemplateArgumentAsType(object, 0));
    if (made.refusal)
        return unsupported_expression(made.at, *made.refusal);
    return logical(BinaryOp::And, component_of(right, 0),
                   logical(BinaryOp::Or, opposite_of(component_of(left, 0)), std::move(made.less.front())));
}

} // namespace

std::optional<ProductComparison> product_comparison(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 2) {
        return std::nullopt;
    }
    if (const auto order = library_order(cursor)) {
        const auto type = object_type(clang_getCursorType(order->left));
        if (type.kind != CXType_Record)
            return std::nullopt;
        const auto family = library_kind(clang_getTypeDeclaration(type));
        if (!source::is_product(family) && family != K::StdArray && family != K::Optional)
            return std::nullopt;
        return ProductComparison{order->left, order->right, family, true, order->op};
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    const std::string name = take(clang_getCursorSpelling(callee));
    if (clang_getCursorKind(callee) != CXCursor_FunctionDecl || (name != "operator==" && name != "operator!=") ||
        !library_entity(callee) || clang_Cursor_getNumArguments(callee) != 2) {
        return std::nullopt;
    }
    ProductComparison comparison;
    comparison.left = clang_Cursor_getArgument(cursor, 0);
    comparison.right = clang_Cursor_getArgument(cursor, 1);
    comparison.equality = name == "operator==";
    const CXType compared = object_type(clang_getCursorType(clang_Cursor_getArgument(callee, 0)));
    if (compared.kind != CXType_Record) {
        return std::nullopt;
    }
    comparison.family = library_kind(clang_getTypeDeclaration(compared));
    if (!source::is_product(comparison.family) && comparison.family != K::StdArray) {
        return std::nullopt;
    }
    return comparison;
}

Expr comparison_value(const ProductComparison& comparison, CXCursor cursor, const Signature& signature,
                      const Locals& locals, unsigned depth) {
    const CXType object = object_type(clang_getCursorType(comparison.left));
    const Type type = convert_type(object);
    const std::string relation = comparison.order ? "ordering" : comparison.equality ? "'=='" : "'!='";
    const std::string named = relation + " between values of type '" + type.spelling + "' is not modeled: ";
    if (clang_equalTypes(object, object_type(clang_getCursorType(comparison.right))) == 0) {
        return unsupported_expression(
            cursor, named + "the other is of type '" +
                        take(clang_getTypeSpelling(object_type(clang_getCursorType(comparison.right)))) + "'");
    }
    const bool optional = comparison.order && comparison.family == K::Optional;
    if (!type.representation.rejection.empty() ||
        (!optional && (!compared_by_component(type) || !aggregates::structural(type)))) {
        return unsupported_expression(cursor, named + (type.representation.rejection.empty()
                                                           ? std::string("it has no component this body follows")
                                                           : type.representation.rejection));
    }
    Comparison made{signature, locals, cursor, {}, std::nullopt};
    Expr left = made.operand(comparison.left, type, object, depth + 1);
    if (std::holds_alternative<Unsupported>(left.node)) {
        return left;
    }
    Expr right = made.operand(comparison.right, type, object, depth + 1);
    if (std::holds_alternative<Unsupported>(right.node)) {
        return right;
    }
    if (!signature.clause && (referenced_array(comparison.left, left) || referenced_array(comparison.right, right))) {
        return unsupported_expression(cursor, named + "an element of the std::array a reference designates is not "
                                                      "modeled; take the array by value (SPEC.md STDMODEL-011)");
    }
    if (!settled(left, 0) || !settled(right, 0)) {
        return unsupported_expression(cursor, named + "an operand is computed by a call or an operation that may owe "
                                                      "something where it is evaluated; name its value in a local, or "
                                                      "compare each component on its own");
    }
    // a > b is b < a. For total orders, a <= b is !(b < a) and
    // a >= b is !(a < b). No floating or user-defined comparisons.
    const bool negate = comparison.order == BinaryOp::LessEqual || comparison.order == BinaryOp::GreaterEqual;
    if (comparison.order == BinaryOp::Greater || comparison.order == BinaryOp::LessEqual)
        std::swap(left, right);
    made.ordered = comparison.order.has_value();
    if (optional) {
        Expr less = optional_less(made, left, right, object);
        if (negate && !std::holds_alternative<Unsupported>(less.node))
            return opposite_of(std::move(less));
        return less;
    }
    // No elements compare unequal. Both operands must still be settled.
    if (made.ordered && type.representation.kind == K::StdArray && type.projections.empty())
        return boolean_literal(negate, cursor);
    if (type.representation.kind == K::StdArray && type.projections.empty())
        return boolean_literal(comparison.equality, cursor);
    made.compare(left, right, type, object, 0);
    if (made.refusal.has_value()) {
        return unsupported_expression(cursor, named + *made.refusal);
    }
    if (made.equal.empty()) {
        return unsupported_expression(cursor, named + "it compares no component");
    }
    if (made.ordered) {
        Expr before = std::move(made.less.back());
        for (std::size_t next = made.less.size() - 1; next > 0; --next) {
            const auto index = next - 1;
            before = logical(BinaryOp::Or, std::move(made.less[index]),
                             logical(BinaryOp::And, std::move(made.equal[index]), std::move(before)));
        }
        return negate ? opposite_of(std::move(before)) : std::move(before);
    }
    Expr result = std::move(made.equal.front());
    for (std::size_t index = 1; index < made.equal.size(); ++index) {
        Expr both;
        both.type = result.type;
        both.location = result.location;
        both.node = Binary{BinaryOp::And, {std::move(result), std::move(made.equal[index])}};
        result = std::move(both);
    }
    if (comparison.equality) {
        return result;
    }
    Expr opposite;
    opposite.type = result.type;
    opposite.location = result.location;
    opposite.node = Negation{{std::move(result)}};
    return opposite;
}

bool overloads(CXType type, std::string_view name) {
    struct Search {
        CXType type;
        std::string spelled;
        std::string_view name;
        bool found = false;
    };
    const CXCursor declaration = clang_getTypeDeclaration(object_type(type));
    Search search{object_type(type), take(clang_getCursorSpelling(declaration)), name};
    const bool complete = visit_visible_declarations(
        clang_Cursor_getTranslationUnit(declaration),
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
                            const CXType parameter = object_type(
                                clang_getCursorType(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index))));
                            state.found =
                                state.found || clang_equalTypes(parameter, state.type) != 0 ||
                                parameter.kind == CXType_Unexposed ||
                                (parameter.kind == state.type.kind &&
                                 take(clang_getCursorSpelling(clang_getTypeDeclaration(parameter))) == state.spelled);
                        }
                    }
                    break;
                default:
                    break;
            }
            return state.found ? CXChildVisit_Break : CXChildVisit_Continue;
        },
        &search);
    return !complete || search.found;
}

} // namespace cppl::clangbridge::detail
