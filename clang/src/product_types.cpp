#include "product_types.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "default_arguments.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "types.hpp"
#include "unsafe.hpp"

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

// `std::pair` and `std::tuple` (SPEC.md Annex J.6). The class is never
// read as its library layout: its components are its template arguments, in
// order, each a member of the product, and nothing of its implementation is
// unfolded or verified.
namespace cppl::clangbridge::detail {

using bridge::children_of;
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

K family_of(CXType type) {
    const CXType canonical = object_type(type);
    return canonical.kind == CXType_Record ? library_kind(clang_getTypeDeclaration(canonical)) : K::None;
}

bool same_object_type(CXType first, CXType second) {
    return clang_equalTypes(object_type(first), object_type(second)) != 0;
}

bool is_expression(CXCursor cursor) {
    return clang_isExpression(clang_getCursorKind(cursor)) != 0;
}

// The one component of `product` whose type is exactly `wanted`: `std::get<T>`
// is well formed only where there is one (C++ [tuple.elem]).
std::optional<std::uint32_t> component_of_type(CXType product, CXType wanted) {
    std::optional<std::uint32_t> found;
    const std::vector<CXType> components = component_types(product);
    for (std::size_t index = 0; index < components.size(); ++index) {
        if (clang_equalTypes(components[index], clang_getCanonicalType(wanted)) == 0) {
            continue;
        }
        if (found.has_value()) {
            return std::nullopt;
        }
        found = static_cast<std::uint32_t>(index);
    }
    return found;
}

// Whether the first value a construction is handed is a tag of the library's
// that gives the ones after it another meaning, or a pack of constructor
// arguments (C++ [pairs.pair], [tuple.cnstr]).
bool is_construction_tag(CXType type) {
    const CXCursor declaration = clang_getTypeDeclaration(object_type(type));
    const std::string name = take(clang_getCursorSpelling(declaration));
    return (name == "piecewise_construct_t" || name == "allocator_arg_t") && declared_in_std(declaration);
}

// Matches the values `given` to `count` components.
ProductConstruction arranged(CXCursor formed, std::vector<CXCursor> given, std::size_t count) {
    ProductConstruction made;
    made.formed = formed;
    if (!given.empty() && is_construction_tag(clang_getCursorType(given.front()))) {
        made.refusal = "is constructed from a tag and the arguments after it, which is not modeled";
        return made;
    }
    if (given.size() == 1) {
        const K family = family_of(clang_getCursorType(given.front()));
        const bool product = source::is_product(family);
        if (count == 1 && (product || family == K::StdArray)) {
            made.refusal = "has one component and is constructed from a pair, a tuple or an array, which C++ may "
                           "take whole or component by component; that is not modeled";
            return made;
        }
        made.converting = count != 1 && product;
    }
    if (!given.empty() && given.size() != count && !made.converting) {
        made.refusal = "is constructed by a form that does not give each component one value, which is not modeled";
        return made;
    }
    made.elements = std::move(given);
    return made;
}

// The template arguments `written` states, each as it is spelled, where it names
// the class itself through no template of the program's.
std::vector<CXType> written_components(CXType written, std::size_t count) {
    for (unsigned step = 0; step < kMaxExpressionDepth; ++step) {
        if (written.kind == CXType_LValueReference || written.kind == CXType_RValueReference) {
            written = clang_getPointeeType(written);
            continue;
        }
        if (written.kind == CXType_Elaborated) {
            written = clang_Type_getNamedType(written);
            continue;
        }
        const CXCursor declaration = clang_getTypeDeclaration(written);
        const CXCursorKind kind = clang_getCursorKind(declaration);
        if (kind != CXCursor_TypedefDecl && kind != CXCursor_TypeAliasDecl) {
            break;
        }
        written = clang_getTypedefDeclUnderlyingType(declaration);
    }
    // An alias template's own arguments are not the class's.
    std::string spelled = take(clang_getTypeSpelling(clang_getUnqualifiedType(written)));
    for (const std::string_view qualifier : {"const ", "volatile ", "::", "std::", "__1::"}) {
        if (spelled.starts_with(qualifier)) {
            spelled.erase(0, qualifier.size());
        }
    }
    const std::vector<CXType> canonical = component_types(written);
    if ((!spelled.starts_with("pair<") && !spelled.starts_with("tuple<")) || canonical.size() != count ||
        clang_Type_getNumTemplateArguments(written) != static_cast<int>(count)) {
        return {};
    }
    std::vector<CXType> components;
    for (std::size_t index = 0; index < count; ++index) {
        const CXType component = clang_Type_getTemplateArgumentAsType(written, static_cast<unsigned>(index));
        if (component.kind == CXType_Invalid ||
            clang_equalTypes(clang_getCanonicalType(component), canonical[index]) == 0) {
            return {};
        }
        components.push_back(component);
    }
    return components;
}

// Whether evaluating `cursor` may write storage by a call it makes. The write
// of an operator is a step of its own, ordered where the walk over the
// expression finds it (nested_effects.cpp).
bool may_write_by_call(CXCursor cursor, UnsafeEffects* unsafe, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_LambdaExpr || kind == CXCursor_StmtExpr || kind == CXCursor_BlockExpr ||
        closure_call(cursor).has_value()) {
        return true;
    }
    if (kind == CXCursor_CallExpr && !component_access(cursor).has_value() &&
        !product_construction(cursor).has_value()) {
        if (writes_of(cursor, unsafe).has_value()) {
            return true;
        }
        const CXCursor callee = clang_getCursorReferenced(cursor);
        // A std::optional, a std::variant or a std::expected is made from its
        // payload's value, which its construction only reads.
        if (clang_getCursorKind(callee) == CXCursor_Constructor &&
            !source::is_sum(family_of(clang_getCursorType(cursor))) &&
            std::ranges::any_of(parameters_of(callee), [&](CXCursor parameter) {
                return source::may_write(passing_at(callee, parameter)) &&
                       clang_CXXConstructor_isMoveConstructor(callee) == 0;
            })) {
            return true;
        }
    }
    return std::ranges::any_of(children_of(cursor),
                               [&](CXCursor child) { return may_write_by_call(child, unsafe, depth + 1); });
}

// Whether `cursor` names a variable, a parameter or the implicit object, or
// makes a call that may read one.
bool names_storage(CXCursor cursor, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_DeclRefExpr) {
        const CXCursorKind named = clang_getCursorKind(clang_getCursorReferenced(cursor));
        return named != CXCursor_EnumConstantDecl && named != CXCursor_FunctionDecl;
    }
    if (kind == CXCursor_CXXThisExpr || kind == CXCursor_MemberRefExpr || kind == CXCursor_LambdaExpr ||
        kind == CXCursor_StmtExpr || kind == CXCursor_BlockExpr ||
        (kind == CXCursor_CallExpr && !product_construction(cursor).has_value())) {
        return true;
    }
    return std::ranges::any_of(children_of(cursor), [&](CXCursor child) { return names_storage(child, depth + 1); });
}

// Whether each component of `source` converts to the one of `target` at its
// position as a scalar does, or is of its very type.
bool converts_by_component(const Type& target, const Type& source, unsigned depth) {
    if (same_modeled_value(target, source)) {
        return true;
    }
    if (scalar_type(target) && scalar_type(source)) {
        return true;
    }
    if (depth > kMaxPlaceDepth || !aggregates::structural(target) || !aggregates::structural(source) ||
        !source::is_product(target.representation.kind) || !source::is_product(source.representation.kind) ||
        target.projections.size() != source.projections.size()) {
        return false;
    }
    for (std::size_t index = 0; index < target.projections.size(); ++index) {
        if (!converts_by_component(target.projections[index], source.projections[index], depth + 1)) {
            return false;
        }
    }
    return true;
}

} // namespace

bool is_product_type(CXType type) {
    return source::is_product(family_of(type));
}

std::vector<CXType> component_types(CXType type) {
    const CXType canonical = object_type(type);
    std::vector<CXType> components;
    const int count = clang_Type_getNumTemplateArguments(canonical);
    if (count > 0)
        components.reserve(static_cast<std::size_t>(count));
    for (int index = 0; index < count; ++index) {
        components.push_back(
            clang_getCanonicalType(clang_Type_getTemplateArgumentAsType(canonical, static_cast<unsigned>(index))));
    }
    return components;
}

// `get` is one of the function templates the library declares over its own
// tuple-like classes; the object is the argument as it is, never one converted
// to a class it derives from.
std::optional<ComponentAccess> component_access(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 1) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(callee) != CXCursor_FunctionDecl || take(clang_getCursorSpelling(callee)) != "get" ||
        !declared_in_std(callee) || clang_Cursor_getNumTemplateArguments(callee) < 1 ||
        clang_Cursor_getNumArguments(callee) != 1) {
        return std::nullopt;
    }
    ComponentAccess access;
    access.object = strip_parens(designated_object(clang_Cursor_getArgument(cursor, 0)));
    const CXType type = object_type(clang_getCursorType(access.object));
    access.family = family_of(type);
    if ((!source::is_product(access.family) && access.family != K::StdArray) ||
        !same_object_type(clang_getCursorType(clang_Cursor_getArgument(callee, 0)), type)) {
        return std::nullopt;
    }
    std::optional<std::uint32_t> index;
    unsigned long long count = component_types(type).size();
    if (access.family == K::StdArray) {
        const CXCursor record = clang_getTypeDeclaration(type);
        if (clang_Cursor_getTemplateArgumentKind(record, 1) != CXTemplateArgumentKind_Integral) {
            return std::nullopt;
        }
        count = clang_Cursor_getTemplateArgumentUnsignedValue(record, 1);
    }
    const CXTemplateArgumentKind named = clang_Cursor_getTemplateArgumentKind(callee, 0);
    if (named == CXTemplateArgumentKind_Integral) {
        const unsigned long long position = clang_Cursor_getTemplateArgumentUnsignedValue(callee, 0);
        if (position < count && position < kMaxTrackedLeaves) {
            index = static_cast<std::uint32_t>(position);
        }
    } else if (named == CXTemplateArgumentKind_Type && source::is_product(access.family)) {
        index = component_of_type(type, clang_Cursor_getTemplateArgumentType(callee, 0));
    }
    if (!index.has_value()) {
        return std::nullopt;
    }
    access.step =
        PlaceStep{access.family == K::StdArray ? PlaceStep::Kind::Element : PlaceStep::Kind::Field, *index, 0};
    return access;
}

// As a member of a struct is read, or, of an array, an element of one: at its
// own current version where this body follows the object, and out of the value
// the object is otherwise.
Expr component_value(const ComponentAccess& component, CXCursor cursor, const Signature& signature,
                     const Locals& locals, unsigned depth) {
    if (const auto access = resolve_access(cursor); access && access->receiver) {
        return read_receiver(*access, cursor, signature, locals);
    }
    if (const auto place = tracked_place(cursor, locals, signature)) {
        return read_place(locals, *place, cursor);
    }
    if (std::optional<Expr> whole = aggregates::member_value(cursor, locals, frame_of(signature))) {
        return std::move(*whole);
    }
    if (component.family == K::StdArray && !signature.clause &&
        clang_getCursorKind(component.object) == CXCursor_DeclRefExpr &&
        source::aliases_storage(passing_of(clang_getCursorType(clang_getCursorReferenced(component.object))))) {
        return unsupported_expression(cursor, "an element of the std::array a reference designates is not modeled; "
                                              "take the array by value (SPEC.md STDMODEL-011)");
    }
    Expr subject = build_expression(component.object, signature, locals, depth + 1);
    if (std::holds_alternative<Unsupported>(subject.node)) {
        return subject;
    }
    const std::uint32_t index = component.step.index;
    if (subject.type.representation.kind != component.family || index >= subject.type.projections.size() ||
        !subject.type.representation.rejection.empty()) {
        return unsupported_expression(cursor, "the object 'std::get' is called on is not a value or storage this body "
                                              "models");
    }
    Expr selected;
    selected.type = subject.type.projections[index];
    selected.location = presumed_location(clang_getCursorLocation(cursor));
    selected.node = Projection{index, {std::move(subject)}};
    return selected;
}

void note_product_models(CXCursor cursor, std::set<source::RepresentationKind>& models) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        cursor = strip_parens(cursor);
        if (const std::optional<ComponentAccess> component = component_access(cursor)) {
            models.insert(component->family);
            cursor = component->object;
            continue;
        }
        const CXCursorKind kind = clang_getCursorKind(cursor);
        if (kind == CXCursor_MemberRefExpr) {
            const K family = library_kind(clang_getCursorSemanticParent(clang_getCursorReferenced(cursor)));
            if (source::is_product(family)) {
                models.insert(family);
            }
        }
        const std::vector<CXCursor> children = children_of(cursor);
        if ((kind != CXCursor_MemberRefExpr && kind != CXCursor_ArraySubscriptExpr) || children.empty()) {
            return;
        }
        cursor = children.front();
    }
}

std::optional<ProductConstruction> product_construction(CXCursor cursor) {
    if (clang_Cursor_isNull(cursor) != 0) {
        return std::nullopt;
    }
    cursor = strip_parens(cursor);
    if (clang_getCursorKind(cursor) == CXCursor_CXXFunctionalCastExpr) {
        std::vector<CXCursor> operands = children_of(cursor);
        std::erase_if(operands, [](CXCursor child) { return !is_expression(child); });
        if (operands.size() != 1) {
            return std::nullopt;
        }
        cursor = strip_parens(operands.front());
    }
    const CXType type = clang_getCanonicalType(clang_getCursorType(cursor));
    const K family = type.kind == CXType_Record ? family_of(type) : K::None;
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || !source::is_product(family)) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    const bool constructor = clang_getCursorKind(callee) == CXCursor_Constructor;
    if (constructor &&
        (clang_CXXConstructor_isCopyConstructor(callee) != 0 || clang_CXXConstructor_isMoveConstructor(callee) != 0)) {
        return std::nullopt;
    }
    if (!constructor && (clang_getCursorKind(callee) != CXCursor_FunctionDecl ||
                         take(clang_getCursorSpelling(callee)) != (family == K::Pair ? "make_pair" : "make_tuple") ||
                         !declared_in_std(callee))) {
        return std::nullopt;
    }
    std::vector<CXCursor> given;
    for (int index = 0; index < clang_Cursor_getNumArguments(cursor); ++index) {
        const CXCursor argument = clang_Cursor_getArgument(cursor, static_cast<unsigned>(index));
        if (clang_Cursor_isNull(argument) != 0 || is_default_argument(argument)) {
            ProductConstruction made;
            made.formed = cursor;
            made.refusal = "is constructed with an argument this implementation does not read";
            return made;
        }
        given.push_back(argument);
    }
    ProductConstruction made = arranged(cursor, std::move(given), component_types(type).size());
    // `std::make_pair` and `std::make_tuple` take each component's value alone.
    if (!constructor && !made.refusal.has_value() &&
        (made.converting || made.elements.size() != component_types(type).size())) {
        made.refusal = "is made from arguments that are not one value for each component, which is not modeled";
    }
    return made;
}

ProductConstruction listed_product(CXCursor list, std::size_t count) {
    return arranged(list, children_of(list), count);
}

// Beneath an aggregate's braced list Clang shows the list a class with
// constructors is initialized from as it is written, with no type of its own.
bool product_elements(CXCursor cursor, std::vector<CXCursor>& elements) {
    if (clang_getCursorKind(cursor) == CXCursor_InitListExpr) {
        const CXTypeKind type = clang_getCanonicalType(clang_getCursorType(cursor)).kind;
        return type == CXType_Void || type == CXType_Invalid;
    }
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr) {
        return false;
    }
    std::optional<ProductConstruction> made = product_construction(cursor);
    if (!made.has_value() || made->refusal.has_value()) {
        return false;
    }
    elements = std::move(made->elements);
    return true;
}

bool writes_beside_reads(const std::vector<CXCursor>& elements, UnsafeEffects* unsafe) {
    for (std::size_t writer = 0; writer < elements.size(); ++writer) {
        if (!may_write_by_call(elements[writer], unsafe, 0)) {
            continue;
        }
        for (std::size_t other = 0; other < elements.size(); ++other) {
            if (other != writer && names_storage(elements[other], 0)) {
                return true;
            }
        }
    }
    return false;
}

std::optional<std::string> refined_component(CXType written, const std::vector<Selection::Refinement>& known,
                                             unsigned depth) {
    if (known.empty()) {
        return std::nullopt;
    }
    const std::string name = "std::" + std::string(family_of(written) == K::Pair ? "pair" : "tuple");
    if (depth > kMaxPlaceDepth) {
        return "its components nest deeper than this implementation tracks";
    }
    const std::size_t count = component_types(written).size();
    const std::vector<CXType> components = written_components(written, count);
    if (components.size() != count) {
        return "its component types could not be read from how the type is written";
    }
    for (const CXType component : components) {
        // An array's element type is read as it is written there, too.
        const std::vector<CXType> stated = family_of(component) == K::StdArray
                                               ? std::vector<CXType>{component, written_element_type(component)}
                                               : std::vector<CXType>{component};
        for (const CXType type : stated) {
            if (type.kind == CXType_Invalid) {
                return "a component's element type could not be read from how it is written";
            }
            const auto refinements = refinements_of(clang_getNullCursor(), type, known);
            if (!refinements) {
                return "a component type has " + refinements.error().message;
            }
            if (!refinements->empty()) {
                return "a component type is written as the refinement '" + refinements->front().name + "', which " +
                       name +
                       " does not state of what it holds; a struct's member declared at that refinement does "
                       "(SPEC.md STDMODEL-020)";
            }
        }
        if (is_product_type(component)) {
            if (std::optional<std::string> refined = refined_component(component, known, depth + 1)) {
                return refined;
            }
        }
    }
    return std::nullopt;
}

// The places a pair or a tuple local, or a member that is one, is initialized
// at. Each component is initialized from the argument at its position,
// converted to it, after every argument is evaluated; one left out, with every
// other, is value-initialized.
std::optional<std::string> BodyLowering::product_leaves(const Type& type, CXType object, CXCursor initializer,
                                                        const std::string& written,
                                                        const std::vector<PlaceStep>& prefix,
                                                        std::vector<AggregateLeaf>& leaves) {
    if (auto refusal = untracked_aggregate(type, written, prefix)) {
        return refusal;
    }
    if (const std::optional<CXCursor> whole = whole_source(type, initializer)) {
        return whole_leaves(type, *whole, written, prefix, leaves);
    }
    const std::string named = "'" + written + "' of type '" + type.spelling + "' ";
    const CXCursor given = strip_parens(initializer);
    const bool listed = clang_getCursorKind(given) == CXCursor_InitListExpr;
    if (!listed && is_product_type(clang_getCursorType(given)) &&
        !same_modeled_value(type, convert_type(object_type(clang_getCursorType(given))))) {
        return converted_leaves(type, given, written, prefix, leaves);
    }
    std::optional<ProductConstruction> made =
        listed ? std::optional{listed_product(given, type.projections.size())} : product_construction(initializer);
    if (!made.has_value()) {
        return named + "is not initialized from its components, from an object this body names or from a call's "
                       "result, so this body cannot state what each component holds";
    }
    if (made->refusal.has_value()) {
        return named + *made->refusal;
    }
    if (made->converting) {
        return converted_leaves(type, made->elements.front(), written, prefix, leaves);
    }
    if (!listed) {
        object = clang_getCursorType(made->formed);
    }
    const std::vector<CXType> components = component_types(object);
    if (!is_product_type(object) || components.size() != type.projections.size()) {
        return named + "has components this implementation does not match to the values initializing them";
    }
    if (made->elements.empty()) {
        return left_out(object, type, written, prefix, 0, false, named + "is value-initialized, and leaves ", leaves);
    }
    if (writes_beside_reads(made->elements, unsafe_effects)) {
        return named + "is constructed from a call that may write storage beside another argument that reads some, and "
                       "C++ does not order the two; write the call as a statement of its own (SPEC.md EXPR-002)";
    }
    for (std::size_t index = 0; index < components.size(); ++index) {
        if (leaves.size() >= kMaxTrackedLeaves) {
            return "'" + written + "' has more tracked members than the proof resource limit allows";
        }
        const Type& component = type.projections[index];
        const CXCursor element = made->elements[index];
        const std::string spelled = aggregates::component_spelling(written, type, index);
        std::vector<PlaceStep> path = prefix;
        path.push_back(aggregates::component_step(type, index));
        if (scalar_type(component)) {
            leaves.push_back(AggregateLeaf{std::move(path), component, element, spelled, false, false, std::nullopt});
            continue;
        }
        if (aggregates::held_whole(component)) {
            if (auto refusal = collect_leaves(component, element, spelled, path, leaves, components[index])) {
                return refusal;
            }
            continue;
        }
        // The component is copied or moved from the argument, by its class's
        // own constructor.
        if (const std::optional<std::string> copied = aggregates::user_provided_copy(components[index])) {
            std::string reason = "'";
            reason.append(spelled).append("' is copied into '").append(written).append("', and ").append(*copied);
            return reason;
        }
        const CXCursor value = strip_parens(element);
        const bool bare = clang_getCursorKind(value) == CXCursor_InitListExpr &&
                          clang_getCanonicalType(clang_getCursorType(value)).kind != CXType_Record &&
                          clang_getCanonicalType(clang_getCursorType(value)).kind != CXType_ConstantArray;
        if (component.kind != TypeKind::Value ||
            (!bare && !same_object_type(clang_getCursorType(value), components[index]) &&
             !(is_product_type(components[index]) && is_product_type(clang_getCursorType(value))))) {
            return "'" + spelled + "' of type '" + component.spelling + "' is initialized from a value of type '" +
                   take(clang_getTypeSpelling(clang_getCursorType(value))) + "', a conversion that is not modeled";
        }
        if (auto refusal = collect_leaves(component, element, spelled, path, leaves, components[index])) {
            return refusal;
        }
    }
    return std::nullopt;
}

// The places of a pair or a tuple constructed from another, `source`, whose
// components convert to its own (C++ [pairs.pair], [tuple.cnstr]): each takes
// the value the component of `source` at its position has, at that component's
// type first and then at its own.
std::optional<std::string> BodyLowering::converted_leaves(const Type& type, CXCursor source, const std::string& written,
                                                          const std::vector<PlaceStep>& prefix,
                                                          std::vector<AggregateLeaf>& leaves) {
    const CXType object = object_type(clang_getCursorType(strip_parens(source)));
    const Type held = convert_type(object, 0, ReferenceModel::Opaque, refinements);
    std::string refused = "'" + written + "' of type '" + type.spelling + "' is constructed from '" + held.spelling +
                          "', a conversion that is not modeled";
    if (!aggregates::structural(held) || !source::is_product(held.representation.kind) ||
        !converts_by_component(type, held, 0)) {
        return refused;
    }
    std::vector<AggregateLeaf> given;
    if (auto refusal = product_leaves(held, object, source, written, prefix, given)) {
        return refusal;
    }
    std::vector<AggregateLeaf> targets;
    if (auto refusal = collect_type_leaves(type, written, prefix, targets)) {
        return refusal;
    }
    if (given.size() != targets.size() || leaves.size() + given.size() > kMaxTrackedLeaves) {
        return refused;
    }
    for (std::size_t index = 0; index < given.size(); ++index) {
        AggregateLeaf& leaf = given[index];
        if (leaf.path != targets[index].path) {
            return refused;
        }
        if (!same_modeled_value(targets[index].type, leaf.type)) {
            if (leaf.through.has_value() || leaf.member_initializer.has_value()) {
                return refused;
            }
            if (!leaf.value_initialized) {
                leaf.through = leaf.type;
            }
        }
        leaf.type = targets[index].type;
        leaves.push_back(std::move(leaf));
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
