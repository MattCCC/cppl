#include "signature.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "bit_fields.hpp"
#include "bound_members.hpp"
#include "collect.hpp"
#include "constructors.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "index_definitions.hpp"
#include "library_arguments.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "types.hpp"
#include "written_types.hpp"

#include <algorithm>
#include <array>
#include <cctype>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// What a verified body or a clause is lowered against (SPEC.md CLASS-008): the
// parameters Clang resolved, the implicit object of a member function and its
// scalar places, a read of that object's storage, and a member function's
// standing as a verified callable.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::record_fields;
using bridge::record_has_base;
using bridge::strip_parens;
using bridge::take;

namespace {

// A `std::array` specialization as its elements are tracked: the element type
// and how many there are, both from Clang's resolved template arguments. The
// count does not depend on which refinements are known, so a caller and the
// member function it calls see the same leaves.
struct StdArrayShape {
    CXType element;
    long long count = 0;
};

std::optional<StdArrayShape> std_array_shape(CXType written) {
    const CXType canonical = clang_getCanonicalType(written);
    if (canonical.kind != CXType_Record) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getTypeDeclaration(canonical);
    if (library_kind(declaration) != source::RepresentationKind::StdArray ||
        clang_Cursor_getTemplateArgumentKind(declaration, 1) != CXTemplateArgumentKind_Integral) {
        return std::nullopt;
    }
    const long long count = clang_Cursor_getTemplateArgumentValue(declaration, 1);
    const CXType element = clang_Type_getTemplateArgumentAsType(canonical, 0);
    if (count < 0 || count > static_cast<long long>(kMaxTrackedLeaves) || element.kind == CXType_Invalid) {
        return std::nullopt;
    }
    return StdArrayShape{element, count};
}

// The scalar leaves of the storage `path` names, of written type `written`,
// appended to `leaves` in declaration order (SPEC.md CLASS-008). A member that
// is itself a record or an array is followed into its own members and elements,
// so `this->a.b` and `this->items[2].v` are places exactly as `this->a` is. A
// member this implementation does not model is left without a leaf, and so is
// storage nested past the depth places are tracked to. `field` is the data
// member the storage belongs to, whose declaration names any refinement.
std::optional<std::string> collect_receiver_leaves(CXType written, CXCursor field, const std::vector<PlaceStep>& path,
                                                   const std::string& spelling, bool mutable_member,
                                                   const RefinementScope* known, std::vector<ReceiverLeaf>& leaves) {
    if (path.size() > kMaxPlaceDepth) {
        return std::nullopt;
    }
    // A volatile object may change by means no program statement shows, so no
    // version of it could be followed (SPEC.md CLASS-009, CLASS-015).
    if (clang_isVolatileQualifiedType(written) != 0) {
        return std::nullopt;
    }
    const CXType canonical = clang_getCanonicalType(written);
    // `std::array<T, N>` is `N` element places exactly as `T[N]` is, as a local
    // of it is (RFC 0020 §3, SPEC.md STDMODEL-011): its subscript resolves to
    // an element step on the array itself, never to its library layout. An
    // element type written as a refinement is the base type in the
    // specialization, and std::array states no such content invariant, so a
    // member of one is refused where its refinements are read (STDMODEL-020).
    if (const std::optional<StdArrayShape> shape = std_array_shape(written); shape.has_value()) {
        if (known != nullptr) {
            const auto stated = array_element_refinements(written, *known);
            if (!stated) {
                return "member '" + spelling + "' has " + stated.error().message;
            }
            if (!stated->empty()) {
                return "member '" + spelling + "' is a std::array whose element type is written as the refinement '" +
                       stated->front().name +
                       "', which std::array does not state; a built-in array of that refinement has refined elements "
                       "(SPEC.md STDMODEL-020)";
            }
        }
        for (long long position = 0; position < shape->count; ++position) {
            std::vector<PlaceStep> at = path;
            at.push_back(PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(position)});
            if (auto refused =
                    collect_receiver_leaves(shape->element, field, at, spelling + "[" + std::to_string(position) + "]",
                                            mutable_member, known, leaves)) {
                return refused;
            }
        }
        return std::nullopt;
    }
    // A pair or a tuple is its components, each a place as a member is, never
    // one of its library layout.
    if (is_product_type(canonical)) {
        if (const auto refined = known != nullptr ? refined_component(written, *known) : std::nullopt) {
            return "member '" + spelling + "' has type '" + bridge::take(clang_getTypeSpelling(canonical)) + "', and " +
                   *refined;
        }
        const bool named = library_kind(clang_getTypeDeclaration(canonical)) == source::RepresentationKind::Pair;
        const std::vector<CXType> components = component_types(canonical);
        for (std::size_t index = 0; index < components.size(); ++index) {
            std::vector<PlaceStep> at = path;
            at.push_back(PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(index)});
            const std::string component = named ? spelling + (index == 0 ? ".first" : ".second")
                                                : "std::get<" + std::to_string(index) + ">(" + spelling + ")";
            if (auto refused =
                    collect_receiver_leaves(components[index], field, at, component, mutable_member, known, leaves)) {
                return refused;
            }
        }
        return std::nullopt;
    }
    // Scalar places are pairwise disjoint: two objects that are not bit-fields
    // share storage only when one is nested in the other or one has no size
    // (C++ [intro.object]), and a scalar has a size and nests nothing. That holds
    // with `[[no_unique_address]]` too, which lets an empty member share an
    // address, never a scalar's storage. A bit-field shares a memory location
    // with the bit-fields beside it, which matters to concurrent access alone:
    // a store to one leaves every other's value as it was (C++ [intro.memory]),
    // so it is a place of its own, of its width (bit_fields.cpp). The forms
    // that do overlap are not followed into: a union, whose members share
    // storage, and a reference member, which designates storage outside the
    // object that may be any place, another member of this one included
    // (SPEC.md CLASS-010).
    // The implicit object's own class may derive from bases that hold no
    // storage, which `receiver_of` has checked (`base_storage`): its places are
    // then its own members. A member of class type with a base has none.
    if (canonical.kind == CXType_Record && !source::is_sum(library_kind(clang_getTypeDeclaration(canonical)))) {
        const CXCursor declaration = clang_getTypeDeclaration(canonical);
        const CXCursor definition = clang_getCursorDefinition(declaration);
        if (clang_Cursor_isNull(definition) != 0 || clang_getCursorKind(definition) == CXCursor_UnionDecl ||
            (record_has_base(canonical) && !path.empty() && bridge::decomposed_bases(canonical).empty()) ||
            library_kind(declaration) != source::RepresentationKind::Record) {
            return std::nullopt;
        }
        const auto fields = record_fields(canonical);
        for (std::size_t index = 0; index < fields.size(); ++index) {
            std::vector<PlaceStep> member = path;
            member.push_back(PlaceStep{PlaceStep::Kind::Field, static_cast<std::uint32_t>(index)});
            const std::string name =
                spelling + (path.empty() ? "" : ".") + bridge::field_spelling(canonical, fields, index);
            if (known != nullptr) {
                if (const auto refined =
                        refined_library_argument(fields[index], LibraryTemplates::Contents, known->aliases)) {
                    return "member '" + name + "': " + refined_template_argument_refusal(*refined);
                }
            }
            if (auto refused = collect_receiver_leaves(clang_getCursorType(fields[index]), fields[index], member, name,
                                                       mutable_member || clang_CXXField_isMutable(fields[index]) != 0,
                                                       known, leaves)) {
                return refused;
            }
        }
        return std::nullopt;
    }
    if (canonical.kind == CXType_ConstantArray) {
        const long long count = clang_getArraySize(canonical);
        if (count < 0 || count > static_cast<long long>(kMaxTrackedLeaves)) {
            return std::nullopt;
        }
        // The element type is taken from the written array type, so a
        // refinement the element type names is kept (SPEC.md 17.3).
        CXType element = written_array_element(written);
        if (element.kind == CXType_Invalid) {
            if (known != nullptr && !known->empty()) {
                return "the written array element type of '" + spelling + "' could not be resolved";
            }
            element = clang_getArrayElementType(canonical);
        }
        for (long long position = 0; position < count; ++position) {
            std::vector<PlaceStep> at = path;
            at.push_back(PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(position)});
            if (auto refused =
                    collect_receiver_leaves(element, field, at, spelling + "[" + std::to_string(position) + "]",
                                            mutable_member, known, leaves)) {
                return refused;
            }
        }
        return std::nullopt;
    }
    Type converted = convert_type(written, 0, ReferenceModel::Opaque, known);
    // A std::optional, a std::variant or a std::expected is one place, an object
    // of its own that shares its storage with no other member.
    if (path.empty() || (!scalar_type(converted) && !aggregates::held_whole(converted))) {
        return std::nullopt;
    }
    if (known != nullptr) {
        auto declared = refinements_of(field, written, *known);
        if (!declared) {
            return "member '" + spelling + "' has " + declared.error().message;
        }
        converted.refinements = std::move(*declared);
    }
    // A bit-field's leaf holds the values of its width. One not modeled has no
    // leaf, and a use of it is refused by name (`unmodeled_member`).
    if (clang_getCursorKind(field) == CXCursor_FieldDecl && clang_Cursor_isBitField(field) != 0) {
        std::expected<Type, std::string> storage = bit_field_type(field, converted);
        if (!storage) {
            return std::nullopt;
        }
        converted = std::move(*storage);
    }
    if (leaves.size() >= kMaxTrackedLeaves) {
        return "the object has more members than the proof resource limit allows";
    }
    leaves.push_back(ReceiverLeaf{path, std::move(converted), spelling, mutable_member});
    return std::nullopt;
}

// Why the base subobjects of class `record` hold storage the receiver model
// does not follow, or nothing when they hold none (SPEC.md CLASS-008,
// CLASS-015). A class holding its bases' members as its own
// (`base_decomposition`) has them as places of its own. Otherwise a base with
// no data member, as an interface class is, adds no place to the object: its
// only storage is what dispatch reads, which no statement of C++ names. A base
// with a data member the class does not hold so, and a virtual base it does
// not hold so, shared between subobjects, refuse the object.
std::optional<std::string> base_storage(CXType record, unsigned depth) {
    if (depth > kMaxPlaceDepth) {
        return "its class derives through more bases than places are tracked to";
    }
    std::vector<CXCursor> bases;
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(base);
            return CXVisit_Continue;
        },
        &bases);
    // A class holding its bases' members as its own has them as places of its
    // own, listed where `record_fields` lists them (SPEC.md CLASS-015).
    const std::expected<std::vector<CXType>, std::string> decomposed = bridge::base_decomposition(record);
    if (decomposed.has_value()) {
        return std::nullopt;
    }
    for (const CXCursor base : bases) {
        const CXType type = clang_getCanonicalType(clang_getCursorType(base));
        const std::string name = take(clang_getTypeSpelling(type));
        if (clang_isVirtualBase(base) != 0) {
            return "its class has a virtual base '" + name +
                   "', a subobject shared with every other path to it, which the receiver model does not follow";
        }
        const CXCursor declaration = clang_getTypeDeclaration(type);
        if (clang_Cursor_isNull(clang_getCursorDefinition(declaration)) != 0 ||
            clang_getCursorKind(declaration) == CXCursor_UnionDecl) {
            return "its class has a base '" + name + "' that is not a class this implementation models";
        }
        if (!record_fields(type).empty()) {
            return "its class has a base subobject '" + name +
                   "' with data members, whose storage the receiver model does not follow: " + decomposed.error();
        }
        if (auto refused = base_storage(type, depth + 1)) {
            return refused;
        }
    }
    return std::nullopt;
}

// Why an access rooted in the implicit object names no leaf of the receiver
// `signature` has, or nothing when it names one.
std::optional<std::string> receiver_gap(const ResolvedAccess& access, const Signature& signature) {
    if (std::optional<std::string> unmodeled = unmodeled_member(access.object); unmodeled.has_value()) {
        return unmodeled;
    }
    if (!signature.receiver.has_value()) {
        return "'this' names no object here: only a non-static member function has an implicit object";
    }
    if (clang_equalCursors(access.declaration, signature.receiver->record) == 0) {
        return "this member belongs to a class other than the one this member function is declared in, and a base "
               "subobject is not modeled";
    }
    if (!signature.receiver->leaf_at(access.path).has_value()) {
        return "this member of the implicit object is not tracked storage: its type is not one this implementation "
               "models";
    }
    return std::nullopt;
}

// Whether member function `method` is volatile-qualified, `f() volatile`. The C
// API reports `const` directly but not `volatile`, so it is read from the
// function type Clang prints, `R (P...) const volatile &&`: a qualifier stands
// after the parameter list closes, outside every parenthesis.
bool volatile_member_function(CXCursor method) {
    const std::string spelling = take(clang_getTypeSpelling(clang_getCursorType(method)));
    int depth = 0;
    bool parameters_closed = false;
    std::string word;
    for (const char character : spelling + " ") {
        if (std::isalnum(static_cast<unsigned char>(character)) != 0 || character == '_') {
            word.push_back(character);
            continue;
        }
        if (parameters_closed && depth == 0 && word == "volatile") {
            return true;
        }
        word.clear();
        if (character == '(') {
            ++depth;
        } else if (character == ')') {
            --depth;
            parameters_closed = parameters_closed || depth == 0;
        }
    }
    return false;
}

} // namespace

// Whether `method` is a member function with an explicit object parameter,
// `f(this C& self)` (C++23). Its object is that written parameter, passed as
// the parameter declares it, so it has no implicit object: a call `o.f()` hands
// `o` to the parameter as any argument is handed to its parameter, and the
// function is verified as a function is (SPEC.md CLASS-003, CLASS-012). The C
// API reports no such property, so it is read from the first parameter's own
// tokens, which begin with the keyword `this` only in that declaration.
bool explicit_object_member(CXCursor method) {
    if (clang_getCursorKind(method) != CXCursor_CXXMethod || clang_CXXMethod_isStatic(method) != 0 ||
        clang_Cursor_getNumArguments(method) <= 0) {
        return false;
    }
    const CXCursor first = clang_Cursor_getArgument(method, 0);
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(first);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(first), &tokens, &count);
    const bool explicit_object = count > 0 && clang_getTokenKind(tokens[0]) == CXToken_Keyword &&
                                 take(clang_getTokenSpelling(unit, tokens[0])) == "this";
    clang_disposeTokens(unit, tokens, count);
    return explicit_object;
}

// The implicit object of `method`, or why its object is not one this
// implementation models (SPEC.md CLASS-008, CLASS-015). A static member
// function has none, and is not asked.
std::expected<Receiver, std::string> receiver_of(CXCursor method, const RefinementScope* known) {
    Receiver receiver;
    receiver.record = enclosing_record(method);
    const CXCursorKind kind = clang_getCursorKind(receiver.record);
    if (kind == CXCursor_UnionDecl) {
        return std::unexpected("its class is a union, whose active member is not modeled");
    }
    if (kind != CXCursor_StructDecl && kind != CXCursor_ClassDecl) {
        return std::unexpected("it is not a member of a class this implementation models");
    }
    const CXType type = clang_getCanonicalType(clang_getCursorType(receiver.record));
    if (clang_Cursor_isNull(clang_getCursorDefinition(receiver.record)) != 0) {
        return std::unexpected("its class is incomplete");
    }
    if (auto refused = base_storage(type, 0)) {
        return std::unexpected(*refused);
    }
    receiver.constant = clang_CXXMethod_isConst(method) != 0;
    if (auto refused =
            collect_receiver_leaves(type, clang_getNullCursor(), {}, "this->", false, known, receiver.leaves)) {
        return std::unexpected(*refused);
    }
    return receiver;
}

// What the lowering of whole struct values reads of a signature: where each
// written parameter stands, and the class of the implicit object.
aggregates::Frame frame_of(const Signature& signature) {
    return aggregates::Frame{&signature.parameters, signature.leaves(),
                             signature.receiver.has_value() ? signature.receiver->record : clang_getNullCursor(),
                             &signature};
}

// Whether the member access `cursor` is made on the implicit object: `m`,
// `this->m`, or a member of an anonymous struct or union of it, which C++
// names as though it were the object's own.
bool on_implicit_object(CXCursor cursor) {
    cursor = strip_parens(cursor);
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        if (clang_getCursorKind(cursor) != CXCursor_MemberRefExpr) {
            return false;
        }
        const std::vector<CXCursor> children = children_of(cursor);
        if (children.empty()) {
            return true;
        }
        if (children.size() != 1) {
            return false;
        }
        if (original_this_record(children.front()).has_value()) {
            return true;
        }
        cursor = strip_parens(children.front());
        const CXCursor field = clang_getCursorReferenced(cursor);
        if (clang_Cursor_isAnonymousRecordDecl(clang_getTypeDeclaration(clang_getCursorType(field))) == 0) {
            return false;
        }
    }
    return false;
}

// Why the data member a member access names has no place of the receiver,
// when its declaration decides it (SPEC.md CLASS-010, CLASS-015). Each is a
// form whose storage may overlap another place or change unseen, so treating
// it as a place of its own would keep facts a write elsewhere took away.
std::optional<std::string> unmodeled_member(CXCursor cursor) {
    const CXCursor field = clang_getCursorReferenced(strip_parens(cursor));
    if (clang_getCursorKind(field) != CXCursor_FieldDecl) {
        return std::nullopt;
    }
    const std::string name = "'" + take(clang_getCursorSpelling(field)) + "'";
    const CXType type = clang_getCursorType(field);
    const CXTypeKind canonical = clang_getCanonicalType(type).kind;
    if (canonical == CXType_LValueReference || canonical == CXType_RValueReference) {
        return name + " is a reference member, which designates storage outside the object that may be any place, "
                      "another member of this object included";
    }
    // A bit-field is a place of its own, holding the values of its width,
    // where its declaration is one modeled (bit_fields.cpp).
    if (clang_Cursor_isBitField(field) != 0) {
        if (const std::expected<Type, std::string> storage = bit_field_type(field, convert_type(type)); !storage) {
            return storage.error();
        }
    }
    if (clang_isVolatileQualifiedType(type) != 0) {
        return name + " is volatile, so its value may change by means no statement of the program shows";
    }
    const CXCursor parent = clang_getCursorSemanticParent(field);
    if (clang_getCursorKind(parent) == CXCursor_UnionDecl) {
        return name + " is a member of a union, whose members share one storage";
    }
    if (clang_Cursor_isAnonymousRecordDecl(parent) != 0) {
        return name + " is a member of an anonymous struct, whose members this implementation does not follow";
    }
    return std::nullopt;
}

std::optional<Expr> bound_or_unmodeled(CXCursor cursor, const Signature& signature, const Locals& locals) {
    if (std::optional<Expr> stated = stated_bound_member(cursor, signature)) {
        return stated;
    }
    if (const std::optional<std::size_t> place = bound_place(cursor, locals, signature)) {
        return read_place(locals, *place, cursor);
    }
    if (const std::optional<std::string> unmodeled = unmodeled_member(cursor)) {
        return unsupported_expression(cursor, *unmodeled + " (SPEC.md CLASS-010, CLASS-015)");
    }
    return std::nullopt;
}

// A read of the implicit object's storage (SPEC.md CLASS-008).
//
// A body tracks every leaf of its receiver as storage from entry, so it reads
// one at the version current where the read stands, through the one read path.
// A clause states no body: in it, a leaf is the parameter it stands for, at the
// state the clause describes -- entry for a precondition, the normal-return
// post-state for a postcondition (SPEC.md CONTRACT-009).
Expr read_receiver(const ResolvedAccess& access, CXCursor cursor, const Signature& signature, const Locals& locals) {
    if (!signature.clause) {
        if (const auto entry = tracked_place(cursor, locals, signature)) {
            return read_place(locals, *entry, cursor);
        }
        // A member of the implicit object that is itself a record or an array is
        // read whole as its leaves assemble it (TRUST.md TCB-AGGREGATE-001).
        if (std::optional<Expr> whole = aggregates::receiver_value(cursor, access, locals, frame_of(signature))) {
            return std::move(*whole);
        }
        return unsupported_expression(cursor, receiver_gap(access, signature)
                                                  .value_or("this member of the implicit object is not tracked "
                                                            "storage of this body"));
    }
    if (!access.symbolic_indices.empty()) {
        return unsupported_expression(cursor, "a contract does not select an element of a member array at a term; "
                                              "the implicit object's elements are parameters of their own");
    }
    if (const auto gap = receiver_gap(access, signature)) {
        return unsupported_expression(cursor, *gap);
    }
    const std::optional<std::size_t> leaf =
        signature.receiver.has_value() ? signature.receiver->leaf_at(access.path) : std::nullopt;
    if (!leaf.has_value()) {
        return unsupported_expression(cursor, "this member of the implicit object is not tracked storage");
    }
    Expr expr;
    expr.type = convert_type(clang_getCursorType(cursor));
    // A bit-field's leaf is a parameter of its storage, which a read widens
    // (bit_fields.cpp).
    if (const Type& stored = signature.receiver->leaves[*leaf].type; stored.bit_width != 0) {
        expr.type.bit_width = stored.bit_width;
        expr.type.spelling = stored.spelling;
    }
    expr.location = presumed_location(clang_getCursorLocation(cursor));
    expr.node = ParameterRef{static_cast<std::uint32_t>(*leaf), signature.receiver->leaves[*leaf].spelling};
    return expr;
}

std::vector<CXCursor> parameters_of(CXCursor cursor) {
    std::vector<CXCursor> parameters;
    // Negative for a cursor that is not a function; there are then no arguments.
    const int count = clang_Cursor_getNumArguments(cursor);
    if (count <= 0) {
        return parameters;
    }
    parameters.reserve(static_cast<std::size_t>(count));
    for (int index = 0; index < count; ++index) {
        parameters.push_back(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index)));
    }
    return parameters;
}

// Whether `function` is a non-static member function, which is called on an
// object: whether named on it, `o.f()`, written as an operator, `o[i]` and
// `o(x)`, or run by a conversion of its object, `unsigned(o)` (SPEC.md
// CLASS-011, CONSTRUCT-056, CONSTRUCT-061, CONSTRUCT-063). One with an
// explicit object parameter has none: its object is that parameter.
bool has_implicit_object(CXCursor function) {
    const CXCursorKind kind = clang_getCursorKind(function);
    return (kind == CXCursor_CXXMethod || kind == CXCursor_ConversionFunction) &&
           clang_CXXMethod_isStatic(function) == 0 && !explicit_object_member(function);
}

// Why a conversion function is not modeled, where it is not: one converting
// to a type other than an integer, `bool` or an enumeration, whose value this
// implementation does not state as a call's result, or a virtual one, whose
// overrides no dispatch here follows (SPEC.md CONSTRUCT-063, CLASS-016).
std::optional<std::string> unmodeled_conversion(CXCursor function) {
    if (clang_getCursorKind(function) != CXCursor_ConversionFunction) {
        return std::nullopt;
    }
    const std::string name = "'" + qualified_name_of(function) + "'";
    const CXType target = clang_getCursorResultType(function);
    const CXTypeKind kind = clang_getCanonicalType(target).kind;
    if ((kind < CXType_Bool || kind > CXType_Int128) && kind != CXType_Enum) {
        return name + " converts its object to '" + take(clang_getTypeSpelling(target)) +
               "', and only a conversion to an integer, 'bool' or an enumeration type is modeled (SPEC.md "
               "CONSTRUCT-063)";
    }
    if (clang_CXXMethod_isVirtual(function) != 0) {
        return name + " is a virtual conversion function, and a call of one is not modeled: which override it runs "
                      "is the dynamic type's (SPEC.md CONSTRUCT-063, CLASS-016)";
    }
    return std::nullopt;
}

MemberStanding member_standing(CXCursor cursor, const RefinementScope& known, std::optional<CXCursor> stated) {
    MemberStanding standing;
    const bool constructor = clang_getCursorKind(cursor) == CXCursor_Constructor;
    const bool destructor = clang_getCursorKind(cursor) == CXCursor_Destructor;
    if (!constructor && !destructor && !has_implicit_object(cursor) && !explicit_object_member(cursor)) {
        return standing;
    }
    if (std::optional<std::string> refused = unmodeled_conversion(cursor)) {
        standing.rejection = std::move(*refused);
        return standing;
    }
    // A destructor runs on its object where the object's lifetime ends. A
    // virtual one is the destructor its class names wherever a complete object
    // ends, and is checked against each it overrides; a `delete` through a base,
    // which dispatches, is refused where it is written (SPEC.md CLASS-005,
    // CLASS-016, CLASS-017).
    if (destructor) {
        // Its own body and its implicit member/base destruction are one
        // checked contract. The body lowerer resolves every normal return's
        // destruction plan. Unsupported subobject storage is rejected there,
        // rather than bypassed by a body-only verification.
        if (std::optional<std::string> refused = destructor_refusal(cursor)) {
            standing.rejection = std::move(*refused);
            return standing;
        }
        const auto record = clang_getCursorType(clang_getCursorSemanticParent(cursor));
        if (record_has_base(record) && !bridge::base_decomposition(record)) {
            standing.rejection = "its base destruction has no unique modeled subobject identity (CLASS-005)";
            return standing;
        }
    }
    // Virtual receivers use the ordinary per-leaf write model. Every direct
    // override must preserve the base contract and its write footprint through
    // the injective receiver map in contracts_overrides.cpp (CONTRACT-014/015).
    // Open dispatch and unsafe writes through an override remain refused.
    if (volatile_member_function(cursor)) {
        standing.rejection = "it is volatile-qualified: its object is volatile, whose value may change by means no "
                             "statement shows, and volatile object semantics are not modeled (SPEC.md CLASS-009, "
                             "CLASS-015)";
        return standing;
    }
    // The contract of a member of a class template is a claim about each of
    // its specializations (SPEC.md TEMPLATE-001): the pattern itself is no
    // function a program runs.
    if (in_class_template(cursor)) {
        standing.rejection = "it is a member of a class template, whose contract is checked at each specialization "
                             "of the class and not for the template itself (SPEC.md TEMPLATE-001)";
        return standing;
    }
    // What overrides a virtual member, and what a destructor destroys, are read
    // from the class's declaration, which an instantiated class does not show.
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(cursor)) == 0 &&
        (destructor || clang_CXXMethod_isVirtual(cursor) != 0)) {
        standing.rejection = std::string("it is a ") + (destructor ? "destructor" : "virtual member function") +
                             " of a class template, and what " +
                             (destructor ? "a specialization of the class destroys" : "overrides it") +
                             " is not enumerated (SPEC.md CLASS-005, CLASS-015, CLASS-016)";
        return standing;
    }
    const CXCursorKind lexical = clang_getCursorKind(clang_getCursorLexicalParent(stated.value_or(cursor)));
    if (lexical != CXCursor_StructDecl && lexical != CXCursor_ClassDecl && lexical != CXCursor_UnionDecl &&
        lexical != CXCursor_ClassTemplate && lexical != CXCursor_ClassTemplatePartialSpecialization) {
        standing.rejection = "its contract is stated on a definition outside its class; a member function's contract "
                             "is stated on its declaration in the class, and the definition inherits it (SPEC.md "
                             "CONTRACT-005, CLASS-008)";
        return standing;
    }
    if (explicit_object_member(cursor)) {
        return standing;
    }
    auto receiver = receiver_of(cursor, &known);
    if (!receiver) {
        standing.rejection =
            "its implicit object is not one this implementation models: " + receiver.error() +
            (clang_getCursorKind(enclosing_record(cursor)) == CXCursor_UnionDecl ? " (SPEC.md CONSTRUCT-121, CLASS-015)"
                                                                                 : " (SPEC.md CLASS-015)");
        return standing;
    }
    // A constructor's object is its receiver too, every place of it written
    // (SPEC.md CONTRACT-011, CLASS-004); what its construction runs that is not
    // modeled is refused by name.
    if (constructor) {
        if (std::optional<std::string> refused = constructor_refusal(cursor, *receiver, known)) {
            standing.rejection = std::move(*refused);
            return standing;
        }
    }
    standing.receiver = std::move(*receiver);
    return standing;
}

namespace {

// The driver appends the resolved language mode last. Keep the earlier
// sequencing and shift obligations if the mode cannot be established.
unsigned language_year(const std::vector<std::string>& arguments) {
    std::optional<std::string> standard;
    for (const std::string& argument : arguments) {
        for (const std::string_view flag : {std::string_view("-std="), std::string_view("--std=")}) {
            if (argument.starts_with(flag)) {
                standard = argument.substr(flag.size());
            }
        }
    }
    if (!standard)
        return 0;
    static constexpr std::array<std::string_view, 7> later{"20", "2a", "23", "2b", "26", "2c", "latest"};
    for (const std::string_view prefix : {std::string_view("c++"), std::string_view("gnu++")}) {
        if (standard->starts_with(prefix)) {
            const auto version = std::string_view(*standard).substr(prefix.size());
            if (version == "17" || version == "1z")
                return 2017;
            return std::ranges::contains(later, version) ? 2020 : 0;
        }
    }
    return 0;
}

} // namespace

Signature in_language(Signature scope, const ParseRequest& request, const IndexDefinitions* definitions) {
    const unsigned year = language_year(request.arguments);
    scope.index_definitions = definitions;
    scope.distinct = definitions != nullptr ? definitions->distinct : nullptr;
    scope.pointees = definitions != nullptr ? definitions->pointees : nullptr;
    scope.cxx17_or_later = year >= 2017;
    scope.cxx20_or_later = year >= 2020;
    return scope;
}

} // namespace cppl::clangbridge::detail
