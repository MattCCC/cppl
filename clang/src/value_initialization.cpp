#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "constant_values.hpp"
#include "constructors.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "defaulted_members.hpp"
#include "floating.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "statements.hpp"
#include "sum_members.hpp"
#include "types.hpp"

#include <algorithm>
#include <charconv>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

// The members an aggregate initializer leaves out (C++ [dcl.init.aggr]): each is
// copy-initialized from an empty initializer list, which for a scalar is its
// zero, +0 for a floating one, and for an aggregate is the same rule again,
// member by member. A member with a default member initializer takes that
// initializer instead. Only supported constants are used for scalar members.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::class_members;
using bridge::record_fields;
using bridge::take;

namespace {

// libclang visits the width expression of a bit-field but omits its
// initializer. Ask Clang to print the same resolved declaration with and
// without initializers. Only an exact suffix can supply a value. An empty
// suffix here means the declaration could not be separated safely.
std::optional<std::string> bit_field_initializer(CXCursor field) {
    CXPrintingPolicy policy = clang_getCursorPrintingPolicy(field);
    if (!policy)
        return std::string{};
    clang_PrintingPolicy_setProperty(policy, CXPrintingPolicy_SuppressInitializers, 0);
    const auto full = take(clang_getCursorPrettyPrinted(field, policy));
    clang_PrintingPolicy_setProperty(policy, CXPrintingPolicy_SuppressInitializers, 1);
    const auto bare = take(clang_getCursorPrettyPrinted(field, policy));
    clang_PrintingPolicy_dispose(policy);
    if (bare.empty() || !full.starts_with(bare))
        return std::string{};
    if (full == bare)
        return std::nullopt;
    return full.substr(bare.size());
}

std::optional<std::int64_t> fitting_integer(std::int64_t value, const Type& model, int width) {
    if (model.kind == TypeKind::Bool)
        return value == 0 || value == 1 ? std::optional{value} : std::nullopt;
    if (model.kind != TypeKind::Int || width <= 0 || model.width == 0 || model.width > 64)
        return std::nullopt;
    const int bits = std::min<int>(width, model.width);
    if (model.is_signed) {
        if (bits == 64)
            return value;
        const auto bound = std::int64_t{1} << (bits - 1);
        return value >= -bound && value < bound ? std::optional{value} : std::nullopt;
    }
    if (value < 0 || (bits < 64 && static_cast<std::uint64_t>(value) >= (std::uint64_t{1} << bits)))
        return std::nullopt;
    return value;
}

// Only literal values in the intersection of the declared and stored
// ranges. In particular -1U is an expression in an unsigned type.
std::optional<std::int64_t> bit_field_literal(CXCursor field, const Type& model) {
    const auto printed = bit_field_initializer(field);
    if (!printed)
        return std::nullopt;
    std::string_view text = *printed;
    if (text.starts_with(" = "))
        text.remove_prefix(3);
    else if (text.starts_with(" {"))
        text.remove_prefix(1);
    else
        return std::nullopt;
    if (text.starts_with('{') && text.ends_with('}')) {
        text.remove_prefix(1);
        text.remove_suffix(1);
    }
    if (text == "true" || text == "false")
        text = text == "true" ? "1" : "0";
    std::int64_t value = 0;
    const auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), value);
    if (error != std::errc{})
        return std::nullopt;
    const std::string_view suffix(end, text.data() + text.size());
    const bool unsigned_suffix = suffix == "U" || suffix == "UL" || suffix == "ULL";
    if (unsigned_suffix ? value < 0 : !suffix.empty() && suffix != "L" && suffix != "LL")
        return std::nullopt;
    return fitting_integer(value, model, clang_getFieldDeclBitWidth(field));
}

} // namespace

// Whether `field` is declared with a default member initializer, `= value` or
// `{value}` after its declarator. The C API reports no such initializer, so it
// is read from the field's own tokens past its name: an array bound written
// there holds neither token, and anything that does is taken for one, which
// only refuses more.
bool has_default_member_initializer(CXCursor field) {
    if (clang_Cursor_isBitField(field) && bit_field_initializer(field).has_value())
        return true;
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(field);
    unsigned name_offset = 0;
    clang_getFileLocation(clang_getCursorLocation(field), nullptr, nullptr, nullptr, &name_offset);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(field), &tokens, &count);
    bool initialized = false;
    for (unsigned index = 0; index < count && !initialized; ++index) {
        unsigned offset = 0;
        clang_getFileLocation(clang_getTokenLocation(unit, tokens[index]), nullptr, nullptr, nullptr, &offset);
        const std::string spelled = take(clang_getTokenSpelling(unit, tokens[index]));
        initialized = offset > name_offset && (spelled == "=" || spelled == "{");
    }
    clang_disposeTokens(unit, tokens, count);
    return initialized;
}

std::optional<CXCursor> default_member_expression(CXCursor field) {
    if (clang_getCursorKind(field) != CXCursor_FieldDecl || clang_Cursor_isBitField(field) ||
        !has_default_member_initializer(field))
        return std::nullopt;
    const auto model = convert_type(clang_getCursorType(field));
    if (!scalar_type(model))
        return std::nullopt;
    std::optional<CXCursor> initializer;
    for (const auto child : children_of(field)) {
        if (!clang_isExpression(clang_getCursorKind(child)))
            continue;
        if (initializer)
            return std::nullopt;
        initializer = child;
    }
    if (!initializer)
        return std::nullopt;
    if (clang_getCursorKind(*initializer) == CXCursor_InitListExpr) {
        const auto elements = children_of(*initializer);
        if (elements.size() != 1 || !clang_isExpression(clang_getCursorKind(elements.front())))
            return std::nullopt;
        initializer = elements.front();
    }
    return initializer;
}

// The value the default member initializer of `field` gives a scalar member of
// type `model`: a constant it is decided to be (constant_values.cpp), which the
// member's type holds, as `scalar_constant` carries it. Anything else -- one that
// reads the object, calls, or names a scalar the member's type cannot hold -- is
// not modeled; of a floating member, only a literal or a checked constant is,
// since an operation Clang folds owes its conditions (SPEC.md FLOAT-003).
std::optional<std::int64_t> constant_member_initializer(CXCursor field, const Type& model) {
    if (!scalar_type(model)) {
        return std::nullopt;
    }
    if (clang_Cursor_isBitField(field))
        return bit_field_literal(field, model);
    std::optional<CXCursor> initializer;
    for (const CXCursor child : children_of(field)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            initializer = child;
        }
    }
    if (!initializer.has_value()) {
        return std::nullopt;
    }
    if (model.kind == TypeKind::Float) {
        if (!literal_floating_value(*initializer)) {
            return std::nullopt;
        }
        const std::expected<std::uint64_t, std::string> encoded = floating_constant(*initializer, model);
        return encoded ? std::optional{static_cast<std::int64_t>(*encoded)} : std::nullopt;
    }
    const std::optional<source::RefinementIndex> decided = constant_value(*initializer);
    if (!decided || (!decided->negative() &&
                     decided->magnitude() > static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max()))) {
        return std::nullopt;
    }
    const auto value = decided->negative() ? -static_cast<std::int64_t>(decided->magnitude() - 1) - 1
                                           : static_cast<std::int64_t>(decided->magnitude());
    return fitting_integer(value, model, model.width);
}

// The elements are then not matched to members by position.
bool designated_element(CXCursor element) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(element);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(element), &tokens, &count);
    const std::string first = count > 0 ? take(clang_getTokenSpelling(unit, tokens[0])) : std::string();
    clang_disposeTokens(unit, tokens, count);
    return first == "." || first == "[";
}

namespace {

// Whether the class `record`, canonical, declares a constructor of its own. C++
// then runs a constructor where the class is value-initialized, rather than
// initializing each member from an empty list.
bool declares_constructor(CXType record) {
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(record));
    for (const CXCursor member : class_members(definition)) {
        if (clang_getCursorKind(member) == CXCursor_Constructor ||
            clang_getCursorKind(member) == CXCursor_FunctionTemplate) {
            return true;
        }
    }
    return false;
}

// The type of each member of `aggregate`, canonical, in component order: its
// data members, its elements, a `std::array`'s elements, or the components of a
// pair or a tuple. Nothing when its members are not ones this reads, which
// refuses.
std::optional<std::vector<CXType>> member_types(CXType aggregate, std::size_t components) {
    const CXType canonical = clang_getCanonicalType(aggregate);
    std::vector<CXType> members;
    if (canonical.kind == CXType_ConstantArray) {
        members.assign(components, clang_getArrayElementType(canonical));
    } else if (canonical.kind == CXType_Record &&
               library_kind(clang_getTypeDeclaration(canonical)) == source::RepresentationKind::StdArray) {
        members.assign(components, clang_Type_getTemplateArgumentAsType(canonical, 0));
    } else if (is_product_type(canonical)) {
        members = component_types(canonical);
    } else if (canonical.kind == CXType_Record &&
               library_kind(clang_getTypeDeclaration(canonical)) == source::RepresentationKind::Record) {
        for (const CXCursor field : record_fields(canonical)) {
            members.push_back(clang_getCursorType(field));
        }
    }
    if (members.size() != components ||
        std::ranges::any_of(members, [](CXType member) { return member.kind == CXType_Invalid; })) {
        return std::nullopt;
    }
    return members;
}

// Whether an object of class type `given` is of another type than `member` and
// nothing converts it to that type, so the member's braces are left out and the
// object begins the members inside it (C++ [dcl.init.aggr]). One of a class with
// a base, a conversion function or a template may convert, as may one of a class
// whose members Clang does not list.
bool begins_members(CXType given, CXType member) {
    const CXType object = clang_getUnqualifiedType(clang_getCanonicalType(given));
    const CXType inner = clang_getUnqualifiedType(clang_getCanonicalType(member));
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(object));
    if (clang_equalTypes(object, inner) != 0 || clang_Cursor_isNull(definition) != 0 ||
        clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0 || bridge::record_has_base(object)) {
        return false;
    }
    return std::ranges::none_of(children_of(definition), [](CXCursor part) {
        const CXCursorKind kind = clang_getCursorKind(part);
        return kind == CXCursor_ConversionFunction || kind == CXCursor_FunctionTemplate;
    });
}

} // namespace

// The object a member of type `type` is a copy of where `initializer` gives it
// whole: one of that very type this body names, copied member by member, or one
// a step already made, a constructor's or a call's. A class whose copy runs a
// constructor the program provides is none, as Clang shows the element of a list
// without the copy it makes.
std::optional<CXCursor> BodyLowering::whole_source(const Type& type, CXCursor initializer, unsigned depth) const {
    if (depth > kMaxExpressionDepth || !aggregates::structural(type)) {
        return std::nullopt;
    }
    const CXCursor given = bridge::strip_parens(aggregates::copied_value(initializer));
    const CXCursor made = provided_construction(given).value_or(given);
    if (const ChosenArm* chosen = chosen_for(chosen_arms, made)) {
        const bool whole = chosen->arm ? whole_source(type, *chosen->arm, depth + 1).has_value()
                                       : chosen->lowered && same_modeled_value(type, chosen->constant.type);
        return whole ? std::optional<CXCursor>(made) : std::nullopt;
    }
    const CXCursor named = designated_object(given);
    const CXCursorKind kind = clang_getCursorKind(named);
    const bool names =
        kind == CXCursor_DeclRefExpr || kind == CXCursor_MemberRefExpr || kind == CXCursor_ArraySubscriptExpr ||
        (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(named) == CXUnaryOperator_Deref);
    if (!names || !same_modeled_value(type, convert_type(clang_getCursorType(named))) ||
        aggregates::user_provided_copy(clang_getCursorType(named)).has_value()) {
        return std::nullopt;
    }
    return named;
}

// An aggregate member given as `o` or as `{o}`, where `o` is of its own type, is
// a copy of `o` (C++ [dcl.init.aggr], [dcl.init.list]).
std::optional<CXCursor> BodyLowering::given_whole(const Type& type, CXCursor initializer) const {
    const CXCursor list = aggregates::braced_list(initializer);
    if (clang_getCursorKind(list) != CXCursor_InitListExpr) {
        return whole_source(type, initializer);
    }
    const std::vector<CXCursor> elements = children_of(list);
    if (elements.size() != 1 || designated_element(elements.front()) ||
        clang_getCanonicalType(clang_getCursorType(elements.front())).kind != CXType_Record ||
        declares_constructor(clang_getCanonicalType(clang_getCursorType(elements.front())))) {
        return std::nullopt;
    }
    return whole_source(type, elements.front());
}

std::optional<std::string> BodyLowering::whole_leaves(const Type& type, CXCursor source, const std::string& written,
                                                      const std::vector<PlaceStep>& prefix,
                                                      std::vector<AggregateLeaf>& leaves) {
    std::vector<AggregateLeaf> members;
    if (auto refusal = collect_type_leaves(type, written, prefix, members)) {
        return refusal;
    }
    if (leaves.size() + members.size() > kMaxTrackedLeaves) {
        return "'" + written + "' has more tracked members than the proof resource limit allows";
    }
    for (AggregateLeaf& leaf : members) {
        leaf.initializer = source;
        leaf.selected.assign(leaf.path.begin() + static_cast<std::ptrdiff_t>(prefix.size()), leaf.path.end());
        leaves.push_back(std::move(leaf));
    }
    return std::nullopt;
}

// Whether `type` is an aggregate an initializer is followed into, member by
// member: a record or an array whose representation is tracked, every member
// accessible, within the depth tracked. Returns the reason where it is not.
std::optional<std::string> BodyLowering::untracked_aggregate(const Type& type, const std::string& written,
                                                             const std::vector<PlaceStep>& prefix) {
    const auto& components = type.representation.components;
    // `std::array<T, N>` is `N` element places exactly as `T[N]` is
    // (RFC 0020 §3, SPEC.md STDMODEL-011).
    const bool array = type.representation.kind == source::RepresentationKind::Array ||
                       type.representation.kind == source::RepresentationKind::StdArray;
    if (type.representation.kind == source::RepresentationKind::StdArray ||
        source::is_product(type.representation.kind)) {
        library_models.insert(type.representation.kind);
    }
    if (const std::string& unmodeled = type.representation.rejection; !unmodeled.empty()) {
        return "'" + written + "' has type '" + type.spelling + "', which is not modeled: " + unmodeled;
    }
    if ((!source::has_fields(type.representation.kind) && !array) || components.empty() ||
        type.projections.size() != components.size()) {
        return "'" + written + "' has type '" + type.spelling + "', which is not modeled";
    }
    if (prefix.size() >= kMaxPlaceDepth) {
        return "'" + written + "' nests deeper than this implementation tracks";
    }
    for (const auto& component : components) {
        if (!component.accessible) {
            return "'" + written + "' has type '" + type.spelling +
                   "' with an inaccessible member, whose construction this body cannot check";
        }
    }
    return std::nullopt;
}

// The members of `type`, whose C++ type is `object`, from member `from` on,
// matched by position to the elements from `next` on (C++ [dcl.init.aggr]): a
// scalar member takes the next element, and a member that is itself an
// aggregate takes it where it is a braced list, a value of the member's class or
// one that may convert to it. Any other element begins that member's own
// members, its braces left out, and they take as many of the elements as they
// are. Each member no element reaches is left
// out, value-initialized (`left_out`). Refused: braces left out of a member
// whose class declares a constructor, which would take the element instead, or
// has a base, whose own braces would be left out as well.
std::optional<std::string> BodyLowering::positional_leaves(const Type& type, CXType object,
                                                           const std::vector<CXCursor>& elements, std::size_t& next,
                                                           std::size_t from, const std::string& written,
                                                           const std::vector<PlaceStep>& prefix,
                                                           std::vector<AggregateLeaf>& leaves) {
    const auto& components = type.representation.components;
    const bool record = type.representation.kind == source::RepresentationKind::Record;
    std::size_t member = from;
    for (; member < components.size() && next < elements.size(); ++member) {
        if (leaves.size() >= kMaxTrackedLeaves) {
            return "'" + written + "' has more tracked members than the proof resource limit allows";
        }
        const Type& member_type = type.projections[member];
        const std::string member_written =
            record ? written + "." + components[member].name : written + "[" + components[member].name + "]";
        std::vector<PlaceStep> path = prefix;
        path.push_back(
            PlaceStep{record ? PlaceStep::Kind::Field : PlaceStep::Kind::Element, static_cast<std::uint32_t>(member)});
        if (member_type.kind == TypeKind::Unsupported) {
            return "member '" + member_written + "' has type '" + member_type.spelling + "', which is not modeled";
        }
        // A string literal initializes a whole array of characters, braced or
        // not (C++ [dcl.init.string]): neither the array's first element nor,
        // given to a member that is a class, that member itself.
        const bool whole =
            member_type.kind == TypeKind::Value && member_type.representation.kind == source::RepresentationKind::Array;
        if (const CXCursor element = bridge::strip_parens(elements[next]);
            (whole || (!record && member_type.kind != TypeKind::Value)) &&
            clang_getCursorKind(element) != CXCursor_InitListExpr &&
            clang_getCanonicalType(clang_getCursorType(element)).kind == CXType_ConstantArray) {
            return "'" + (whole ? member_written : written) + "' of type '" +
                   (whole ? member_type.spelling : type.spelling) +
                   "' is initialized from a string literal, and an array initialized from one is not modeled";
        }
        if (member_type.kind != TypeKind::Value) {
            leaves.push_back(AggregateLeaf{std::move(path), member_type, elements[next++], member_written, false, false,
                                           std::nullopt});
            continue;
        }
        const CXCursor element = bridge::strip_parens(elements[next]);
        const std::optional<std::vector<CXType>> members = member_types(object, components.size());
        // A pair, a tuple, an optional, a variant and an expected are no
        // aggregates: the next element initializes the one it reaches.
        if (source::is_product(member_type.representation.kind) || aggregates::held_whole(member_type) ||
            clang_getCursorKind(element) == CXCursor_InitListExpr ||
            (clang_getCanonicalType(clang_getCursorType(element)).kind == CXType_Record &&
             !(members.has_value() && begins_members(clang_getCursorType(element), (*members)[member])))) {
            if (auto refusal = collect_leaves(member_type, elements[next++], member_written, path, leaves,
                                              members ? (*members)[member] : CXType{})) {
                return refusal;
            }
            continue;
        }
        if (!members.has_value()) {
            return "'" + written + "' of type '" + type.spelling +
                   "' has members this implementation does not match to the elements initializing them";
        }
        const CXType inner = clang_getCanonicalType((*members)[member]);
        if (inner.kind == CXType_Record && (declares_constructor(inner) || !bridge::decomposed_bases(inner).empty())) {
            return "'" + member_written + "' of type '" + member_type.spelling +
                   "' is given an element without braces of its own, and its class declares a constructor, which "
                   "would take that element, or has a base, whose braces would be left out too; neither is modeled";
        }
        if (auto refusal = untracked_aggregate(member_type, member_written, path)) {
            return refusal;
        }
        if (auto refusal = positional_leaves(member_type, inner, elements, next, 0, member_written, path, leaves)) {
            return refusal;
        }
    }
    if (member >= components.size()) {
        return std::nullopt;
    }
    const std::string refused = "'" + written + "' of type '" + type.spelling + "' leaves out ";
    return left_out(object, type, written, prefix, member, false, refused, leaves);
}

// A list whose elements name the members they initialize, `.m = v` or `.m{v}`:
// each element initializes the member it names, in the order C++ requires them
// written, that of the members' declarations (C++ [dcl.init.aggr]), and each
// member no element names is left out, value-initialized as one past the last
// element of a list matched by position is. Refused: a list mixing named and
// positional elements, a designator that names an element of an array or a
// member of a member, and members named out of their declaration order, each
// a form C++ does not have (C++ [dcl.init.general]) that Clang accepts.
std::optional<std::string> BodyLowering::designated_leaves(CXCursor list, const Type& type, const std::string& written,
                                                           const std::vector<PlaceStep>& prefix,
                                                           std::vector<AggregateLeaf>& leaves) {
    const std::vector<CXCursor> elements = children_of(list);
    const std::size_t components = type.representation.components.size();
    const std::string named = "'" + written + "' of type '" + type.spelling + "' is initialized by a list ";
    if (type.representation.kind != source::RepresentationKind::Record) {
        return named + "naming elements of an array, which C++ does not have";
    }
    const std::vector<CXCursor> fields = record_fields(clang_getCanonicalType(clang_getCursorType(list)));
    if (fields.size() != components) {
        return named + "whose members this implementation does not match to the ones it names";
    }
    std::vector<CXCursor> by_member(components, clang_getNullCursor());
    std::size_t next = 0;
    for (const CXCursor element : elements) {
        if (!designated_element(element)) {
            return named + "mixing named and positional elements, which C++ does not have";
        }
        const std::vector<CXCursor> parts = children_of(element);
        if (parts.size() != 2 || clang_getCursorKind(parts[0]) != CXCursor_MemberRef) {
            return named + "with a designator that names an element or a member of a member, which C++ does not "
                           "have";
        }
        const CXCursor field = clang_getCursorReferenced(parts[0]);
        const auto found =
            std::ranges::find_if(fields, [&](CXCursor candidate) { return clang_equalCursors(candidate, field) != 0; });
        const auto member = static_cast<std::size_t>(found - fields.begin());
        if (found == fields.end() || member < next) {
            return named + "naming its members out of their declaration order, or one twice, which C++ does not "
                           "have";
        }
        by_member[member] = parts[1];
        next = member + 1;
    }
    const std::string refused = "'" + written + "' of type '" + type.spelling + "' leaves out ";
    for (std::size_t member = 0; member < components; ++member) {
        if (leaves.size() >= kMaxTrackedLeaves) {
            return "'" + written + "' has more tracked members than the proof resource limit allows";
        }
        if (clang_Cursor_isNull(by_member[member]) != 0) {
            if (auto refusal = left_out(clang_getCursorType(list), type, written, prefix, member, false, refused,
                                        leaves, member + 1)) {
                return refusal;
            }
            continue;
        }
        const Type& member_type = type.projections[member];
        const std::string member_written = written + "." + type.representation.components[member].name;
        std::vector<PlaceStep> path = prefix;
        path.push_back(PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(member)});
        if (member_type.kind == TypeKind::Value) {
            if (auto refusal = collect_leaves(member_type, by_member[member], member_written, path, leaves,
                                              clang_getCursorType(fields[member]))) {
                return refusal;
            }
            continue;
        }
        if (!scalar_type(member_type)) {
            return "member '" + member_written + "' has type '" + member_type.spelling + "', which is not modeled";
        }
        leaves.push_back(
            AggregateLeaf{std::move(path), member_type, by_member[member], member_written, false, false, std::nullopt});
    }
    return std::nullopt;
}

// The members of `type` from member `from` on, and before member `until`, each
// left out of what initializes the aggregate: value-initialized, a leaf at the
// zero of its type, or, where `indeterminate`, default-initialized, a leaf
// holding no value until a write assigns it. A member that is itself an
// aggregate is followed into its members, all left out the same way. Refused
// where C++ does something else: a default member initializer that is not a
// constant its storage holds, a class
// with a constructor of its own, or a member of a type not tracked. A bit-field
// left out starts at zero, stored into its width's storage.
std::optional<std::string> BodyLowering::left_out(CXType aggregate, const Type& type, const std::string& written,
                                                  const std::vector<PlaceStep>& prefix, std::size_t from,
                                                  bool indeterminate, const std::string& refused,
                                                  std::vector<AggregateLeaf>& leaves, std::size_t until) {
    // What is left out of a member that is itself an aggregate is followed into
    // its members, which are all left out.
    struct Pending {
        CXType type;
        const Type* model;
        std::vector<PlaceStep> path;
        std::string spelling;
        std::optional<CXCursor> field;
        bool indeterminate;
    };
    std::vector<Pending> pending;
    const auto enqueue = [&](CXType object, const Type& model, const std::vector<PlaceStep>& at,
                             const std::string& spelled, std::size_t first, std::size_t last,
                             bool unset) -> std::optional<std::string> {
        if (at.size() >= kMaxPlaceDepth) {
            return "'" + spelled + "' nests deeper than this implementation tracks";
        }
        const auto members = member_types(object, model.representation.components.size());
        if (!members.has_value() || !aggregates::structural(model)) {
            return refused + "'" + spelled + "', whose members are not ones this implementation initializes there";
        }
        const CXType canonical = clang_getCanonicalType(object);
        const bool record = model.representation.kind == source::RepresentationKind::Record;
        if (record && (!memberwise_default(canonical) || effectful_base_construction(canonical))) {
            return refused + "a member of '" + spelled + "', whose class '" + model.spelling +
                   "' has no resolved memberwise default construction";
        }
        const std::vector<CXCursor> fields = record ? record_fields(canonical) : std::vector<CXCursor>{};
        // The default constructor of a pair or a tuple value-initializes each
        // component (C++ [pairs.pair], [tuple.cnstr]).
        const bool left_unset = unset && !source::is_product(model.representation.kind);
        for (std::size_t index = std::min(last, model.representation.components.size()); index > first; --index) {
            const std::size_t at_member = index - 1;
            std::vector<PlaceStep> path = at;
            path.push_back(aggregates::component_step(model, at_member));
            pending.push_back(Pending{(*members)[at_member], &model.projections[at_member], std::move(path),
                                      aggregates::component_spelling(spelled, model, at_member),
                                      record ? std::optional<CXCursor>{fields[at_member]} : std::nullopt, left_unset});
        }
        return std::nullopt;
    };
    if (auto refusal = enqueue(aggregate, type, prefix, written, from, until, indeterminate)) {
        return refusal;
    }
    // Taken last-in first-out, so the leaves are recorded in declaration order.
    while (!pending.empty()) {
        Pending next = std::move(pending.back());
        pending.pop_back();
        // A std::optional, a std::variant or a std::expected runs its default
        // constructor, whether what holds it is default- or value-initialized.
        if (aggregates::held_whole(*next.model)) {
            AggregateLeaf leaf{next.path, *next.model, clang_getNullCursor(), next.spelling, true, false, std::nullopt};
            leaf.written = next.type;
            if (next.field.has_value() && has_default_member_initializer(*next.field)) {
                const std::optional<CXCursor> given = constant_sum_initializer(*next.field);
                if (!given.has_value()) {
                    return refused + "'" + next.spelling +
                           "', whose default member initializer names more than constants, which is not modeled";
                }
                leaf.initializer = *given;
                leaf.value_initialized = false;
            }
            if (leaves.size() >= kMaxTrackedLeaves) {
                return "'" + written + "' has more tracked members than the proof resource limit allows";
            }
            leaves.push_back(std::move(leaf));
            continue;
        }
        std::optional<std::int64_t> member_initializer;
        if (next.field.has_value() && has_default_member_initializer(*next.field)) {
            member_initializer = constant_member_initializer(*next.field, *next.model);
            if (!member_initializer.has_value()) {
                return refused + "'" + next.spelling +
                       "', whose default member initializer is not a constant of its scalar type, which is not "
                       "modeled";
            }
        }
        if (leaves.size() >= kMaxTrackedLeaves) {
            return "'" + written + "' has more tracked members than the proof resource limit allows";
        }
        if (scalar_type(*next.model)) {
            if (member_initializer.has_value()) {
                leaves.push_back(AggregateLeaf{next.path, *next.model, clang_getNullCursor(), next.spelling, false,
                                               false, member_initializer});
                continue;
            }
            leaves.push_back(AggregateLeaf{next.path, *next.model, clang_getNullCursor(), next.spelling,
                                           !next.indeterminate, next.indeterminate, std::nullopt});
            continue;
        }
        if (next.model->kind != TypeKind::Value) {
            return refused + "'" + next.spelling + "' of type '" + next.model->spelling +
                   "', whose initialization there is not modeled";
        }
        if (auto refusal = enqueue(next.type, *next.model, next.path, next.spelling, 0,
                                   std::numeric_limits<std::size_t>::max(), next.indeterminate)) {
            return refusal;
        }
    }
    return std::nullopt;
}

// A local of aggregate type declared without an initializer is
// default-initialized (C++ [dcl.init]): no constructor of its own runs, and each
// scalar member holds an indeterminate value until a write assigns it.
std::optional<std::string> BodyLowering::default_initialized(CXType declared, const Type& type,
                                                             const std::string& written,
                                                             std::vector<AggregateLeaf>& leaves) {
    if (!aggregates::structural(type)) {
        return "'" + written + "' of type '" + type.spelling +
               "' is declared without an initializer, and its "
               "members are not ones this implementation tracks";
    }
    if (type.representation.kind == source::RepresentationKind::Record &&
        !memberwise_default(clang_getCanonicalType(declared))) {
        return "'" + written + "' of type '" + type.spelling + "' has no resolved memberwise default construction";
    }
    return left_out(declared, type, written, {}, 0, true,
                    "'" + written + "' of type '" + type.spelling + "' is default-initialized, and leaves ", leaves);
}

// A value-initialized leaf starts at the zero of its type, `false` for `bool`;
// any other leaf at the value its initializer element evaluates to. The leaf is
// bound at its declared type, so a refined member left out owes its predicate
// of that zero as one given a value does.
std::optional<Expr> BodyLowering::initial_value(const AggregateLeaf& leaf, Locals& state,
                                                std::vector<std::size_t>& invalidated, CXCursor at) {
    // Unsafe code of a call among the arguments of a pair or a tuple runs in no
    // order against what its constructor reads of the others: the region goes on
    // to the last member, whose caller ends it (unsafe_calls.cpp).
    if (clang_Cursor_isNull(leaf.beside) == 0 &&
        !begin_unordered(leaf.beside, clang_getNullCursor(), state, Parts::Operands)) {
        return std::nullopt;
    }
    if (leaf.selected.empty() && aggregates::held_whole(leaf.type)) {
        return initial_sum(*this, leaf, state, at);
    }
    if (!leaf.value_initialized && !leaf.member_initializer.has_value()) {
        // An element copy-initializes its member (C++ [dcl.init.aggr]), and
        // the list Clang shows is the one written, without the integral
        // conversion it performs there: `T{0, s}` gives a `long` member an
        // `int`. That conversion is the one Clang's own tree records, the
        // conversion of SPEC.md ARITH-008 or FLOAT-003.
        std::optional<Expr> value = evaluate(leaf.initializer, state, invalidated);
        const auto converted_to_leaf = [&](std::optional<Expr> given) -> std::optional<Expr> {
            for (const Type& type : {leaf.through.value_or(leaf.type), leaf.type}) {
                std::optional<Expr> converted =
                    given ? scalar_conversion(*given, type, leaf.initializer) : std::nullopt;
                if (!converted) {
                    return reject("initializing '" + leaf.spelling + "' of type '" + leaf.type.spelling +
                                  "' is a conversion that is not modeled");
                }
                given = std::move(converted);
            }
            return given;
        };
        if (value && leaf.selected.empty() && leaf.through && !std::holds_alternative<Unsupported>(value->node)) {
            return converted_to_leaf(std::move(value));
        }
        if (value && leaf.selected.empty() && scalar_type(leaf.type)) {
            Expr given = *value;
            if (std::optional<Expr> converted = scalar_conversion(std::move(given), leaf.type, leaf.initializer)) {
                return converted;
            }
        }
        if (value && !leaf.selected.empty() && !std::holds_alternative<Unsupported>(value->node)) {
            std::optional<Expr> member = aggregates::member_at(std::move(*value), leaf.selected);
            if (!member) {
                return reject("'" + leaf.spelling +
                              "' is not a member of the value initializing it this implementation can state");
            }
            return leaf.through ? converted_to_leaf(std::move(member)) : member;
        }
        return value;
    }
    return scalar_constant(leaf.type, leaf.member_initializer.value_or(0), at);
}

// A class declaring no constructor is value-initialized by `T x = T()`, and by
// `T x{}` where it is no aggregate, as a class with a virtual base is not
// ([dcl.init.aggr]): zero-initialized, then default-initialized by the
// constructor C++ declares for it, which initializes each member that has a
// default member initializer from it and leaves the others zero
// ([dcl.init.general]). That is what leaving out every member of an aggregate
// initializer gives.
bool implicitly_value_initializes(CXCursor initializer) {
    const CXCursor construction = bridge::strip_parens(initializer);
    const CXCursor constructor = clang_getCursorReferenced(construction);
    const CXType record = clang_getCanonicalType(clang_getCursorType(construction));
    return clang_getCursorKind(construction) == CXCursor_CallExpr &&
           clang_getCursorKind(constructor) == CXCursor_Constructor &&
           clang_CXXConstructor_isDefaultConstructor(constructor) != 0 &&
           clang_Cursor_getNumArguments(construction) == 0 && record.kind == CXType_Record &&
           memberwise_default(record) && (!declares_constructor(record) || first_defaulted(constructor));
}

std::optional<std::string> BodyLowering::value_initialized(CXType declared, const Type& type,
                                                           const std::string& written,
                                                           std::vector<AggregateLeaf>& leaves) {
    if (!aggregates::structural(type) || !source::has_fields(type.representation.kind)) {
        return "'" + written + "' of type '" + type.spelling +
               "' is value-initialized, and its members are not ones this implementation tracks";
    }
    return left_out(declared, type, written, {}, 0, false,
                    "'" + written + "' of type '" + type.spelling + "' is value-initialized, and leaves ", leaves);
}

} // namespace cppl::clangbridge::detail
