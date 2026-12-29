#include "sequences.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "expressions.hpp"
#include "implementation_entities.hpp"
#include "library_functions.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "sequence_index.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// The standard-sequence model's reading of a call (RFC 0020): which operation
// of a vector, a string, a span or a `std::array` a call is, where the elements
// a subscript selects live and what bounds its index, the library summary a
// call is lowered as, and an operation read as a value.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

// Whether an allocator argument can have no effect: a default argument, or a
// `std::allocator` value-initialized in place, possibly behind the implicit
// nodes that bind it to a reference.
bool inert_allocator(CXCursor argument, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    const CXCursorKind kind = clang_getCursorKind(argument);
    if (kind == CXCursor_CallExpr) {
        return clang_getCursorKind(clang_getCursorReferenced(argument)) == CXCursor_Constructor &&
               clang_Cursor_getNumArguments(argument) == 0 &&
               is_standard_template(clang_getCursorType(argument), "allocator");
    }
    if (kind == CXCursor_UnexposedExpr || kind == CXCursor_ParenExpr || kind == CXCursor_InitListExpr) {
        return std::ranges::all_of(children_of(argument),
                                   [depth](CXCursor child) { return inert_allocator(child, depth + 1); });
    }
    return false;
}

// The identity of a library summary: its operation and the resolved type it is
// stated at (RFC 0020 §6). It names the summary, never a declaration, and is
// derived from Clang's USR of the specialization so two element types never
// share one. The mark is analysis only: the program keeps its own call, and
// nothing about it reaches the runtime translation unit (SPEC.md STDMODEL-022).
std::string library_symbol(source::LibraryCall library, const Type& container) {
    std::string operation(source::describe(library.operation));
    // An operation of a case-analysis type is one per payload projection.
    if (source::is_sum(library.container)) {
        operation += "@" + std::to_string(library.projection);
    }
    return "cppl-library:" + std::string(source::describe_model(library.container)) + "::" + operation + "#" +
           container.representation.identity;
}

// A span of a whole tracked container, formed where a call converts the
// container to the span a parameter takes (RFC 0020 §6, §7). Its length is the
// container's; its elements are the container's, which the caller owns or
// borrows by reference, so it is live for the call.
Expr view_argument(CXCursor source, const Type& span, const Locals& locals, CXCursor at) {
    if (!span.representation.rejection.empty()) {
        return unsupported_expression(at, "'" + span.spelling + "' is not modeled: " + span.representation.rejection);
    }
    const std::optional<std::size_t> root = owning_root(source, locals);
    if (!root) {
        return unsupported_expression(at, "a span is modeled only over a whole vector or string this body tracks");
    }
    Expr container;
    container.type = locals[*root].type;
    container.location = presumed_location(clang_getCursorLocation(source));
    container.node = PlaceRef{locals[*root].version, place_of(locals, *root)};
    return library_call({source::RepresentationKind::Span, source::LibraryOperation::ViewOf}, span,
                        "std::span(" + locals[*root].spelling + ")", {std::move(container)}, span, at);
}

} // namespace

// A member of a modeled sequence as a diagnostic and the trust report name it:
// the standard name, without the inline namespace a library puts it in, so the
// same program is described alike whichever library it is compiled against.
std::string library_name(source::RepresentationKind family, const std::string& member) {
    return std::string(source::describe_model(family)) + "::" + member;
}

namespace {

std::optional<SequenceCall> decoded_call(CXCursor cursor);

// The members of a span that select an element of what it views or observe
// its length: all a span viewing a `std::array` is modeled for.
bool observes_array_view(const SequenceCall& call) {
    return !call.constructor && call.family == source::RepresentationKind::Span &&
           ((call.name == "operator[]" && call.arguments.size() == 1) ||
            (call.arguments.empty() &&
             (call.name == "front" || call.name == "back" || call.name == "size" || call.name == "empty")));
}

bool names_declaration(CXCursor expression, CXCursor declaration) {
    expression = strip_parens(expression);
    return clang_getCursorKind(expression) == CXCursor_DeclRefExpr &&
           clang_equalCursors(clang_getCursorReferenced(expression), declaration) != 0;
}

bool holds_declaration(CXCursor root, CXCursor declaration, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    return clang_equalCursors(root, declaration) != 0 || std::ranges::any_of(children_of(root), [&](CXCursor child) {
               return holds_declaration(child, declaration, depth + 1);
           });
}

// The first use of `declaration` under `root` that is not the object of an
// element selection or a length observation. `apart` holds inside a lambda
// the declaration is not in: there its name is a capture, and a capture is
// another object or another name of this one.
std::optional<CXCursor> unmodeled_view_use(CXCursor root, CXCursor declaration, bool apart, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return root;
    }
    const CXCursorKind kind = clang_getCursorKind(root);
    if (clang_isDeclaration(kind) == 0 && clang_equalCursors(clang_getCursorReferenced(root), declaration) != 0) {
        return root;
    }
    if (kind == CXCursor_LambdaExpr && !apart && !holds_declaration(root, declaration, 0)) {
        apart = true;
    }
    const auto within = [&](const std::vector<CXCursor>& parts) -> std::optional<CXCursor> {
        for (const CXCursor part : parts) {
            if (auto found = unmodeled_view_use(part, declaration, apart, depth + 1)) {
                return found;
            }
        }
        return std::nullopt;
    };
    if (const std::optional<SequenceCall> call = decoded_call(root);
        call && observes_array_view(*call) && names_declaration(call->object, declaration)) {
        return apart ? std::optional<CXCursor>{root} : within(call->arguments);
    }
    return within(children_of(root));
}

} // namespace

// SPEC: STDMODEL-014. A span local formed from a whole `std::array` that is a
// local or a by-value parameter designates that array for as long as the span
// is in scope: the array is declared before it in the same or an enclosing
// block, a span is never assigned, and neither has static storage. Any other
// initializer is none.
std::optional<CXCursor> viewed_array(CXCursor declaration) {
    using K = source::RepresentationKind;
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl ||
        clang_Cursor_hasVarDeclGlobalStorage(declaration) != 0) {
        return std::nullopt;
    }
    const CXType type = clang_getCanonicalType(clang_getCursorType(declaration));
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    if (type.kind != CXType_Record || library_kind(clang_getTypeDeclaration(type)) != K::Span ||
        clang_Cursor_isNull(initializer) != 0) {
        return std::nullopt;
    }
    const std::optional<SequenceCall> constructed = decoded_call(strip_parens(initializer));
    if (!constructed || !constructed->constructor || constructed->family != K::Span ||
        constructed->arguments.size() != 1) {
        return std::nullopt;
    }
    const CXCursor named = strip_parens(constructed->arguments.front());
    if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor array = clang_getCursorReferenced(named);
    const CXCursorKind kind = clang_getCursorKind(array);
    const CXType held = clang_getCanonicalType(clang_getCursorType(array));
    if ((kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl) || held.kind != CXType_Record ||
        library_kind(clang_getTypeDeclaration(held)) != K::StdArray ||
        (kind == CXCursor_VarDecl && clang_Cursor_hasVarDeclGlobalStorage(array) != 0)) {
        return std::nullopt;
    }
    return named;
}

// SPEC: STDMODEL-014. Every other use of the span -- a copy, a subrange, an
// argument, a capture, an iteration, its data pointer -- would name the
// array's storage in a way nothing follows, so the first one is returned.
std::optional<CXCursor> unmodeled_array_view_use(CXCursor function, CXCursor declaration) {
    if (clang_Cursor_isNull(function) != 0) {
        return declaration;
    }
    return unmodeled_view_use(function, declaration, false, 0);
}

// SPEC: STDMODEL-014. A span viewing a `std::array` has that array's elements
// and its extent, so an element selection or a length observation on it is the
// same operation of the array: every analysis then follows the one storage.
std::optional<SequenceCall> sequence_call(CXCursor cursor) {
    std::optional<SequenceCall> call = decoded_call(cursor);
    if (!call || !observes_array_view(*call)) {
        return call;
    }
    const CXCursor object = strip_parens(call->object);
    if (clang_getCursorKind(object) != CXCursor_DeclRefExpr) {
        return call;
    }
    if (const std::optional<CXCursor> array = viewed_array(clang_getCursorReferenced(object))) {
        call->family = source::RepresentationKind::StdArray;
        call->object = *array;
    }
    return call;
}

namespace {

std::optional<SequenceCall> decoded_call(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr) {
        return std::nullopt;
    }
    const CXCursor method = clang_getCursorReferenced(cursor);
    const CXCursorKind kind = clang_getCursorKind(method);
    if (kind != CXCursor_CXXMethod && kind != CXCursor_Constructor) {
        return std::nullopt;
    }
    const source::RepresentationKind family = library_kind(clang_getCursorSemanticParent(method));
    if (!source::is_sequence(family) && family != source::RepresentationKind::StdArray) {
        return std::nullopt;
    }
    SequenceCall call;
    call.method = method;
    call.family = family;
    call.name = take(clang_getCursorSpelling(method));
    call.constructor = kind == CXCursor_Constructor;
    const int count = clang_Cursor_getNumArguments(cursor);
    if (count < 0) {
        return std::nullopt;
    }
    std::size_t first = 0;
    if (!call.constructor) {
        const std::vector<CXCursor> children = children_of(cursor);
        if (children.empty()) {
            return std::nullopt;
        }
        if (clang_getCursorKind(children.front()) == CXCursor_MemberRefExpr &&
            clang_equalCursors(clang_getCursorReferenced(children.front()), method) != 0) {
            const std::vector<CXCursor> member = children_of(children.front());
            if (member.size() != 1) {
                return std::nullopt;
            }
            call.object = member.front();
        } else {
            // An operator's object is its first argument.
            if (count < 1) {
                return std::nullopt;
            }
            call.object = clang_Cursor_getArgument(cursor, 0);
            first = 1;
        }
    }
    for (auto index = static_cast<unsigned>(first); index < static_cast<unsigned>(count); ++index) {
        call.arguments.push_back(clang_Cursor_getArgument(cursor, index));
    }
    // A library may give a constructor a trailing allocator parameter with a
    // default argument, as libstdc++ does where libc++ declares a separate
    // overload. That allocator is `std::allocator`, the only one a modeled
    // sequence has (STDMODEL-010), whose instances are interchangeable: it
    // states nothing the model speaks of, so it is not an operand of the
    // operation. Only an argument that cannot have an effect is set aside --
    // the default, or `std::allocator<T>{}` written in place; any other keeps
    // its place and the constructor is refused as unmodeled.
    if (call.constructor) {
        while (!call.arguments.empty()) {
            const int position = static_cast<int>(first + call.arguments.size()) - 1;
            if (position >= clang_Cursor_getNumArguments(method)) {
                break;
            }
            const CXType formal = clang_getCanonicalType(
                clang_getCursorType(clang_Cursor_getArgument(method, static_cast<unsigned>(position))));
            const CXType held = formal.kind == CXType_LValueReference ? clang_getPointeeType(formal) : formal;
            if (!is_standard_template(held, "allocator") || !inert_allocator(call.arguments.back(), 0)) {
                break;
            }
            call.arguments.pop_back();
        }
    }
    return call;
}

} // namespace

bool shifts_character_view(CXCursor body, CXCursor parameter) {
    return clang_visitChildren(
               body,
               [](CXCursor node, CXCursor, CXClientData data) {
                   const auto call = sequence_call(node);
                   if (call && call->family == source::RepresentationKind::StringView &&
                       call->name == "remove_prefix" &&
                       clang_equalCursors(clang_getCursorReferenced(strip_parens(call->object)),
                                          *static_cast<CXCursor*>(data)))
                       return CXChildVisit_Break;
                   return CXChildVisit_Recurse;
               },
               &parameter) != 0;
}

// Observe one element of an array value at a symbolic index, with the bounds
// obligation the subscript owes (FOUNDATIONS.md 45, SPEC.md STORAGE-005).
//
// The extent is the resolved type's own component count, so it is available
// before any element has been observed. The obligation is the same
// `ElementBound` a tracked subscript owes, stated at the same index term this
// observation reads (ARCHITECTURE.md ARCH-ELEM-003, ARCH-ELEM-004).
Expr element_observation(Expr subject, CXCursor index_cursor, const Signature& signature, const Locals& locals,
                         unsigned depth, CXCursor cursor) {
    const std::size_t extent = subject.type.projections.size();
    if (extent == 0) {
        return unsupported_expression(cursor, "this subscript's array has no modeled extent");
    }
    Expr index = build_expression(index_cursor, signature, locals, depth + 1);
    if (index.type.kind != TypeKind::Int) {
        return unsupported_expression(cursor, "a symbolic array index must be an integer this implementation models");
    }
    // The extent enters the comparison at the index's own type, as it does for
    // a tracked subscript: a differing type is a conversion this implementation
    // does not model, and the obligation refuses it rather than inventing one.
    Expr count;
    count.type = index.type;
    count.location = index.location;
    count.node = IntLiteral{static_cast<std::int64_t>(extent)};

    Expr observed;
    observed.type = subject.type.projections.front();
    observed.location = presumed_location(clang_getCursorLocation(cursor));
    observed.node = Element{{std::move(subject), index}};

    Expr bound;
    bound.type = observed.type;
    bound.location = index.location;
    bound.node = ElementBound{{std::move(count)}, {std::move(index), std::move(observed)}};
    return bound;
}

std::expected<ElementRegion, std::string> element_region(CXCursor object, const Locals& locals,
                                                         const Signature& signature) {
    const std::vector<CXCursor>& parameters = signature.parameters;
    // The one value the model keeps of a vector, a string or a span is its
    // length, and its elements are storage, never part of that value, so a
    // contract, which states values, has no element to read (RFC 0020 §2).
    if (signature.clause) {
        return std::unexpected(std::string(
            "a contract does not read an element of a vector, a string or a span: the model keeps of one only its "
            "length, and its elements are storage no contract states (RFC 0020 §2, SPEC.md STDMODEL-010); a "
            "std::array or a built-in array, whose elements are its value, is read in a contract"));
    }
    object = strip_parens(object);
    if (clang_getCursorKind(object) != CXCursor_DeclRefExpr) {
        return std::unexpected(
            std::string("a subscript of a container is modeled only on a local or parameter this body names directly"));
    }
    const CXCursor declaration = clang_getCursorReferenced(object);
    const std::string spelled = take(clang_getCursorSpelling(declaration));
    if (const auto binding = find_binding(locals, declaration)) {
        if (auto stale = stale_borrow(locals, *binding)) {
            return std::unexpected(std::move(*stale));
        }
        const std::size_t storage = locals[*binding].referent.value_or(*binding);
        const Local& accessed = locals[storage];
        if (!accessed.sequence.has_value()) {
            return std::unexpected("'" + spelled + "' is not a container this body tracks");
        }
        ElementRegion region;
        region.accessed = storage;
        const std::size_t root = accessed.sequence->views.value_or(storage);
        region.root = root;
        const Local* owner_entry = root < locals.size() ? &locals[root] : nullptr;
        if (owner_entry == nullptr || !owner_entry->sequence.has_value()) {
            return std::unexpected("the storage '" + spelled + "' views is not tracked by this body");
        }
        region.declaration = owner_entry->declaration;
        region.element = owner_entry->sequence->element;
        region.external = owner_entry->sequence->external_elements;
        region.family = accessed.sequence->kind;
        if (region.family == source::RepresentationKind::StringView) {
            // A changed view carries a new version of its length and
            // retains the caller's lifetime and access requirements.
            region.parameter = signature.position_of(region.declaration);
            if (!region.parameter)
                return std::unexpected("a shifted string_view must name its parameter");
        }
        return region;
    }
    // A span parameter is not tracked: it is a value the call fixed, and its
    // elements are storage of the caller's (RFC 0020 §7).
    const auto at = std::ranges::find_if(
        parameters, [&](CXCursor candidate) { return clang_equalCursors(candidate, declaration); });
    if (at != parameters.end()) {
        const Type type = convert_type(clang_getCursorType(declaration));
        if (source::is_sequence_view(type.representation.kind) && type.representation.rejection.empty()) {
            auto element = sequence_element(declaration, clang_getCursorType(declaration), nullptr);
            if (!element) {
                return std::unexpected("span parameter '" + spelled + "': " + element.error());
            }
            ElementRegion region;
            region.declaration = declaration;
            // By its callable position, past a member function's implicit
            // object, as a capability names it (SPEC.md CLASS-008).
            region.parameter = signature.position(static_cast<std::size_t>(at - parameters.begin()));
            region.element = std::move(*element);
            region.external = true;
            region.family = type.representation.kind;
            return region;
        }
    }
    return std::unexpected("'" + spelled + "' is not a container this body tracks");
}

// The length that bounds a subscript of the object `region` was reached
// through: that object's own, read at its current version (STDMODEL-012).
Expr region_length(const ElementRegion& region, const Locals& locals, CXCursor at) {
    Expr subject;
    if (region.accessed.has_value()) {
        const std::size_t accessed = *region.accessed;
        subject.type = locals[accessed].type;
        subject.location = presumed_location(clang_getCursorLocation(at));
        subject.node = PlaceRef{locals[accessed].version, place_of(locals, accessed)};
    } else if (region.parameter.has_value()) {
        // A span parameter, by its callable position; the region is rooted in
        // its declaration.
        subject.type = convert_type(clang_getCursorType(region.declaration));
        subject.location = presumed_location(clang_getCursorLocation(at));
        subject.node = ParameterRef{*region.parameter, take(clang_getCursorSpelling(region.declaration))};
    } else {
        return unsupported_expression(at, "the storage a subscript reaches has no length");
    }
    Expr length;
    length.type = subject.type.projections.empty() ? Type{} : subject.type.projections.front();
    length.location = subject.location;
    length.node = Projection{0, {std::move(subject)}};
    return length;
}

// The index term a subscript selects, stated at the modeled length type so it
// compares with the bound. A constant is that literal; anything else is the
// term Clang resolved, which must already be of the length type.
std::optional<Expr> element_index(const ResolvedAccess& access, const Type& length, const Signature& signature,
                                  const Locals& locals) {
    if (access.path.empty()) {
        return std::nullopt;
    }
    const PlaceStep& last = access.path.back();
    if (last.kind == PlaceStep::Kind::SymbolicElement) {
        if (access.symbolic_indices.empty()) {
            return std::nullopt;
        }
        return build_expression(access.symbolic_indices.back(), signature, locals, 0);
    }
    Expr literal;
    literal.type = length;
    literal.node = IntLiteral{static_cast<std::int64_t>(last.index)};
    return literal;
}

bool selects_endpoint(const SequenceCall& call) {
    return !call.constructor && call.arguments.empty() && (call.name == "front" || call.name == "back");
}

bool selects_element_place(const SequenceCall& call) {
    return !call.constructor && source::is_sequence(call.family) &&
           ((call.name == "operator[]" && call.arguments.size() == 1) || selects_endpoint(call));
}

std::optional<std::uint32_t> array_endpoint(const SequenceCall& call) {
    if (call.family != source::RepresentationKind::StdArray || !selects_endpoint(call))
        return std::nullopt;
    const auto extent = element_count(clang_getCursorType(call.object));
    if (!extent || *extent == 0 || *extent > std::numeric_limits<std::uint32_t>::max())
        return std::nullopt;
    return call.name == "front" ? 0U : static_cast<std::uint32_t>(*extent - 1);
}

// STDMODEL-012. Formation and lookup must use exactly the same path and
// index. Even an index derived from a known length owes the ordinary bound.
std::optional<SequenceSelection> sequence_selection(const SequenceCall& call, CXCursor cursor,
                                                    const ElementRegion& region, const Expr& length,
                                                    const Signature& signature, const Locals& locals) {
    if (!selects_endpoint(call)) {
        const auto access = resolve_access(strip_parens(cursor));
        if (!access)
            return std::nullopt;
        auto index = element_index(*access, length.type, signature, locals);
        if (!index)
            return std::nullopt;
        const auto* observed = indexed_length(*index);
        if (!observed || !std::holds_alternative<Binary>(index->node) || !same_term(*observed, length))
            return SequenceSelection{access->path, std::move(*index)};
    }
    const auto literal = [&](std::uint32_t position) {
        Expr value;
        value.location = length.location;
        value.type = length.type;
        value.node = IntLiteral{position};
        return value;
    };
    const auto fixed = [&](std::uint32_t position) {
        return SequenceSelection{{PlaceStep{PlaceStep::Kind::Element, position, 0}}, literal(position)};
    };
    if (call.name == "front")
        return fixed(0);
    if (region.root) {
        const auto& owner = locals[*region.root];
        if (!owner.sequence)
            return std::nullopt;
        const auto& known = owner.sequence->length;
        if (known && known->version == owner.version && known->count != 0)
            return fixed(known->count - 1);
    }
    // Unsigned subtraction at zero produces the largest index, which
    // fails the strict element bound just as index zero does for front().
    Expr last;
    last.type = length.type;
    last.location = length.location;
    last.node = Binary{BinaryOp::Sub, {length, literal(1)}};
    return SequenceSelection{{PlaceStep{PlaceStep::Kind::SymbolicElement, 0, 0}}, std::move(last)};
}

// This is a value observation only. Writes and reference formation always
// go through resolve_sequence_element and still owe the strict bound.
bool reads_string_terminator(const SequenceCall& call, CXCursor cursor, const Signature& signature,
                             const Locals& locals) {
    if (call.family != source::RepresentationKind::String || call.name != "operator[]" || call.arguments.size() != 1)
        return false;
    const auto observation = sequence_call(strip_parens(call.arguments.front()));
    if (!observation || observation->family != call.family || !observation->arguments.empty() ||
        (observation->name != "size" && observation->name != "length"))
        return false;
    const auto region = element_region(call.object, locals, signature);
    if (!region || region->family != call.family)
        return false;
    const auto index = build_expression(call.arguments.front(), signature, locals, 0);
    return same_term(index, region_length(*region, locals, cursor));
}

// The element place of `region` a subscript at `index` names, if this path has
// already formed it at the current generation.
std::optional<std::size_t> find_element(const Locals& locals, const ElementRegion& region,
                                        const std::vector<PlaceStep>& path, const Expr& index) {
    for (std::size_t position = locals.size(); position > 0; --position) {
        const Local& candidate = locals[position - 1];
        if (!candidate.symbolic || candidate.index_value.empty() ||
            clang_equalCursors(candidate.declaration, region.declaration) == 0 || candidate.path != path ||
            !same_term(candidate.index_value.front(), index) || !generation_current(locals, candidate)) {
            continue;
        }
        if (region.root.has_value() != candidate.formed_at.has_value() ||
            (region.root.has_value() && candidate.formed_at->root != *region.root)) {
            continue;
        }
        return position - 1;
    }
    return std::nullopt;
}

Expr library_call(source::LibraryCall library, const Type& container, std::string name, std::vector<Expr> arguments,
                  Type result, CXCursor at) {
    Call call;
    call.callee_usr = library_symbol(library, container);
    call.callee_name = std::move(name);
    call.arguments = std::move(arguments);
    call.library = library;
    Expr expression;
    expression.type = std::move(result);
    expression.location = presumed_location(clang_getCursorLocation(at));
    expression.node = std::move(call);
    return expression;
}

// The argument of `std::move(x)`, when `cursor` is that call: the library's
// function `move` Clang resolved in namespace `std`, never a spelling.
std::optional<CXCursor> moved_operand_of(CXCursor cursor) {
    cursor = strip_parens(cursor);
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 1) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(cursor);
    if (clang_getCursorKind(callee) != CXCursor_FunctionDecl || take(clang_getCursorSpelling(callee)) != "move") {
        return std::nullopt;
    }
    if (!in_std(callee) || !library_entity(callee)) {
        return std::nullopt;
    }
    return clang_Cursor_getArgument(cursor, 0);
}

// The root of the tracked vector or string `object` names, directly or through
// a reference, when it names one (RFC 0020 §3). A span is not one: it owns no
// storage a view could be taken of.
std::optional<std::size_t> owning_root(CXCursor object, const Locals& locals, bool include_view) {
    object = strip_parens(object);
    if (clang_getCursorKind(object) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const auto binding = find_binding(locals, clang_getCursorReferenced(object));
    if (!binding) {
        return std::nullopt;
    }
    const std::size_t storage = locals[*binding].referent.value_or(*binding);
    const Local& root = locals[storage];
    if (!root.sequence.has_value() || root.sequence->views.has_value() || !root.path.empty() ||
        (!include_view && source::is_sequence_view(root.sequence->kind))) {
        return std::nullopt;
    }
    return storage;
}

bool is_mutator(const SequenceCall& call) {
    return call.name == "push_back" || call.name == "pop_back" || call.name == "clear" || call.name == "reserve" ||
           call.name == "append" || call.name == "operator+=" || call.name == "operator=" ||
           (call.family == source::RepresentationKind::StringView && call.name == "remove_prefix");
}

// A member call of `std::array` or of a modeled sequence, read as a value
// (RFC 0020 §6). Observations are terms over the current version; element
// access reads the element place the statement formed; mutators and data
// pointers are refused here, because their meaning depends on where they
// stand, which the statement lowering decides.
Expr sequence_expression(const SequenceCall& call, CXCursor cursor, const Signature& signature, const Locals& locals,
                         unsigned depth) {
    using K = source::RepresentationKind;
    const std::string qualified = library_name(call.family, call.name);
    const Type resolved = convert_type(clang_getCursorType(cursor));
    if (call.constructor) {
        const std::vector<CXCursor> copied = parameters_of(call.method);
        // Copying a span copies the view, not the elements: the copy is the
        // same value, and designates the same storage while it lives
        // (SPEC.md J.2).
        if (source::is_sequence_view(call.family) && call.arguments.size() == 1 && copied.size() == 1 &&
            clang_equalCursors(clang_getTypeDeclaration(clang_getCanonicalType(
                                   clang_getPointeeType(clang_getCanonicalType(clang_getCursorType(copied.front()))))),
                               clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(cursor)))) != 0) {
            return build_expression(call.arguments.front(), signature, locals, depth + 1);
        }
        if (call.family == K::StringView)
            return unsupported_expression(cursor, "a string_view requires a live caller view (STDOBL-018)");
        if (call.family == K::Span && call.arguments.size() == 1) {
            // A conversion to a read-only view keeps its source. In
            // particular, a parameter still needs its caller's capability.
            const auto source = strip_parens(call.arguments.front());
            if (clang_getCursorKind(source) == CXCursor_DeclRefExpr &&
                convert_type(clang_getCursorType(source)).representation.kind == K::Span) {
                Expr view = build_expression(source, signature, locals, depth + 1);
                if (std::holds_alternative<Unsupported>(view.node))
                    return view;
                if (!resolved.representation.rejection.empty() || !view.type.representation.rejection.empty() ||
                    view.type.representation.kind != K::Span ||
                    (!std::holds_alternative<ParameterRef>(view.node) && !std::holds_alternative<PlaceRef>(view.node)))
                    return unsupported_expression(cursor, "a converted span requires a live modeled view");
                return library_call({K::Span, source::LibraryOperation::ViewOf}, resolved, qualified, {std::move(view)},
                                    resolved, cursor);
            }
            return view_argument(call.arguments.front(), resolved, locals, cursor);
        }
        // A copy of a `std::array` is the value it copies, element for element
        // (TRUST.md TCB-AGGREGATE-001).
        if (call.family == K::StdArray) {
            if (const std::expected<CXCursor, std::string> copied_array = aggregates::copied_operand(cursor)) {
                return build_expression(*copied_array, signature, locals, depth + 1);
            }
        }
        // A copy of a tracked container, or the implicit move of a local a
        // return statement makes, is a container with the same value: the
        // length is all the abstract value holds, and both preserve it
        // (RFC 0020 §6). An explicit `std::move` is not this: it leaves its
        // operand unknown, so it is modeled only where it initializes a local.
        const std::vector<CXCursor> formals = parameters_of(call.method);
        if (source::is_sequence(call.family) && call.arguments.size() == 1 && formals.size() == 1 &&
            !moved_operand_of(call.arguments.front()).has_value()) {
            const CXType formal = clang_getCanonicalType(clang_getCursorType(formals.front()));
            const bool same_class =
                (formal.kind == CXType_LValueReference || formal.kind == CXType_RValueReference) &&
                clang_equalCursors(clang_getTypeDeclaration(clang_getCanonicalType(clang_getPointeeType(formal))),
                                   clang_getTypeDeclaration(clang_getCanonicalType(clang_getCursorType(cursor)))) != 0;
            if (same_class) {
                if (const std::optional<std::size_t> root = owning_root(call.arguments.front(), locals)) {
                    return read_place(locals, *root, cursor);
                }
            }
        }
        return unsupported_expression(cursor, "constructing '" + resolved.spelling +
                                                  "' here is not modeled; a container is constructed as the "
                                                  "initializer of a local (SPEC.md STDMODEL-013)");
    }
    const Type object = convert_type(clang_getCursorType(call.object), 0, ReferenceModel::Referent);
    if (!object.representation.rejection.empty()) {
        return unsupported_expression(cursor,
                                      "'" + object.spelling + "' is not modeled: " + object.representation.rejection);
    }
    const auto literal = [&](std::int64_t value, const Type& type) {
        Expr expression;
        expression.type = type;
        expression.location = presumed_location(clang_getCursorLocation(cursor));
        expression.node = IntLiteral{value};
        return expression;
    };
    if (call.family == K::StdArray) {
        const auto extent = static_cast<std::int64_t>(object.projections.size());
        if ((call.name == "size" || call.name == "max_size") && call.arguments.empty() &&
            resolved.kind == TypeKind::Int) {
            return literal(extent, resolved);
        }
        if (call.name == "empty" && call.arguments.empty() && resolved.kind == TypeKind::Bool) {
            return literal(extent == 0 ? 1 : 0, resolved);
        }
        if ((call.name == "operator[]" && call.arguments.size() == 1) || selects_endpoint(call)) {
            if (extent == 0)
                return unsupported_expression(cursor, "a zero-extent std::array has no element (SPEC.md STDMODEL-011)");
            if (const auto access = resolve_access(cursor); signature.clause && access && access->receiver) {
                if (access->symbolic_indices.empty())
                    return read_receiver(*access, cursor, signature, locals);
                // A receiver has one parameter per leaf. Supply these to
                // the ordinary indexed read and its bound (STDMODEL-011,
                // CLASS-008). The clause selects the entry or exit state.
                if (call.arguments.empty() || access->symbolic_indices.size() != 1 || access->path.empty() ||
                    access->path.back().kind != PlaceStep::Kind::SymbolicElement)
                    return unsupported_expression(cursor, "nested symbolic receiver array selection is not modeled");
                auto fixed = *access;
                fixed.symbolic_indices.clear();
                Aggregate elements;
                for (std::size_t i = 0; i < object.projections.size(); ++i) {
                    fixed.path.back() = PlaceStep{PlaceStep::Kind::Element, static_cast<std::uint32_t>(i)};
                    Expr leaf = read_receiver(fixed, cursor, signature, locals);
                    if (!std::holds_alternative<ParameterRef>(leaf.node) ||
                        !same_modeled_value(leaf.type, object.projections[i]))
                        return unsupported_expression(cursor, "this array member has no matching receiver leaf");
                    elements.operands.push_back(std::move(leaf));
                }
                Expr array;
                array.location = presumed_location(clang_getCursorLocation(cursor));
                array.type = object;
                array.node = std::move(elements);
                return element_observation(std::move(array), call.arguments.front(), signature, locals, depth, cursor);
            }
            // A tracked array's element is its own place; an array held as a
            // value is observed at the index (FOUNDATIONS.md 45).
            if (const auto element = tracked_place(cursor, locals, signature)) {
                return read_place(locals, *element, cursor);
            }
            if (std::optional<Expr> whole = aggregates::member_value(cursor, locals, frame_of(signature))) {
                return std::move(*whole);
            }
            // An array a reference designates is caller storage another
            // reference may write while the body runs, so a body that does not
            // follow it element by element does not read it as the value it had
            // on entry (TRUST.md TCB-MEM-005). A clause runs nothing: it reads
            // the parameter at the state it describes, as it reads a member of
            // an object a reference designates.
            if (const CXCursor named = strip_parens(call.object);
                !signature.clause && clang_getCursorKind(named) == CXCursor_DeclRefExpr &&
                source::aliases_storage(passing_of(clang_getCursorType(clang_getCursorReferenced(named))))) {
                return unsupported_expression(cursor, "an element of the std::array a reference designates is not "
                                                      "modeled; take the array by value (SPEC.md STDMODEL-011)");
            }
            Expr subject = build_expression(call.object, signature, locals, depth + 1);
            if (subject.type.representation.kind != K::StdArray) {
                return unsupported_expression(cursor, "this subscript's array is not a value or storage this body "
                                                      "models");
            }
            const auto index =
                selects_endpoint(call) ? array_endpoint(call) : constant_index_of(call.arguments.front());
            if (index) {
                if (*index >= subject.type.projections.size()) {
                    return unsupported_expression(cursor,
                                                  "proof array index must be a constant within the resolved extent");
                }
                Expr projected;
                projected.type = subject.type.projections[*index];
                projected.location = presumed_location(clang_getCursorLocation(cursor));
                projected.node = Projection{*index, {std::move(subject)}};
                return projected;
            }
            if (call.arguments.empty())
                return unsupported_expression(cursor, "the array endpoint has no resolved position (STDMODEL-011)");
            return element_observation(std::move(subject), call.arguments.front(), signature, locals, depth, cursor);
        }
        return unsupported_expression(cursor, "'" + qualified +
                                                  "' is not a modeled operation of std::array; size(), empty() and "
                                                  "operator[] are (SPEC.md STDMODEL-011)");
    }
    if (call.family == K::Span && (call.name == "first" || call.name == "subspan")) {
        const auto region = element_region(call.object, locals, signature);
        if (!region)
            return unsupported_expression(cursor, region.error());
        if (locals.revoked || !region->parameter || !std::ranges::contains(locals.valid_ranges, *region->parameter))
            return unsupported_expression(cursor,
                                          "forming a span subrange requires valid_range of this span (VERIFIED-049)");
        const bool first = call.name == "first";
        const bool implicit_count =
            !first && call.arguments.size() == 2 && clang_getCursorKind(call.arguments[1]) == CXCursor_UnexposedExpr &&
            clang_equalLocations(clang_getCursorLocation(call.arguments[1]), clang_getNullLocation()) &&
            children_of(call.arguments[1]).empty();
        if (call.arguments.size() != 1 && !implicit_count)
            return unsupported_expression(cursor, "a span subrange requires one written size argument (STDMODEL-013)");
        Expr view = build_expression(call.object, signature, locals, depth + 1);
        Expr count = build_expression(call.arguments.front(), signature, locals, depth + 1);
        if (view.type.projections.size() != 1 || !same_modeled_value(view.type, resolved) ||
            !same_modeled_value(view.type.projections.front(), count.type))
            return unsupported_expression(cursor, "the span and subrange must have matching size types (STDMODEL-013)");
        const auto operation = first ? source::LibraryOperation::PrefixView : source::LibraryOperation::SuffixView;
        return library_call({K::Span, operation}, resolved, qualified, {std::move(view), std::move(count)}, resolved,
                            cursor);
    }
    const bool length =
        call.name == "size" || ((call.family == K::String || call.family == K::StringView) && call.name == "length");
    if ((length || call.name == "empty") && call.arguments.empty()) {
        Expr subject = build_expression(call.object, signature, locals, depth + 1);
        if (std::holds_alternative<Unsupported>(subject.node)) {
            return subject;
        }
        if (subject.type.representation.kind != call.family || subject.type.projections.size() != 1) {
            return unsupported_expression(cursor, "the length of this container is not a value this body models");
        }
        const Type size = subject.type.projections.front();
        Expr observed;
        observed.type = size;
        observed.location = presumed_location(clang_getCursorLocation(cursor));
        observed.node = Projection{0, {std::move(subject)}};
        if (length) {
            // The modeled length type is what Clang says `size()` returns, or
            // the observation is refused rather than converted.
            if (!same_modeled_value(resolved, size)) {
                return unsupported_expression(cursor, "'" + qualified + "' returns '" + resolved.spelling +
                                                          "', which is not the modeled length type");
            }
            return observed;
        }
        if (resolved.kind != TypeKind::Bool) {
            return unsupported_expression(cursor, "'" + qualified + "' does not return bool");
        }
        Expr empty;
        empty.type = resolved;
        empty.location = observed.location;
        empty.node = Binary{BinaryOp::Equal, {std::move(observed), literal(0, size)}};
        return empty;
    }
    if (selects_element_place(call)) {
        if (reads_string_terminator(call, cursor, signature, locals))
            return literal(0, resolved);
        auto region = element_region(call.object, locals, signature);
        if (!region) {
            return unsupported_expression(cursor, region.error());
        }
        const auto bound = region_length(*region, locals, cursor);
        const auto selection = sequence_selection(call, cursor, *region, bound, signature, locals);
        if (!selection)
            return unsupported_expression(cursor, "this subscript's index could not be resolved");
        if (const auto element = find_element(locals, *region, selection->path, selection->index)) {
            return read_place(locals, *element, cursor);
        }
        return unsupported_expression(cursor, "this element access is not one the statement holding it formed");
    }
    if (call.name == "data") {
        return unsupported_expression(cursor, "'" + qualified +
                                                  "' is modeled only as the argument of a verified call whose "
                                                  "parameter holds a memory capability (SPEC.md STDMODEL-017)");
    }
    if (is_mutator(call)) {
        return unsupported_expression(cursor, "'" + qualified +
                                                  "' is modeled only as a statement of its own, where the storage it "
                                                  "may replace is followed (SPEC.md STDMODEL-013)");
    }
    return unsupported_expression(cursor, "'" + qualified + "' is not a modeled operation of " +
                                              std::string(source::describe_model(call.family)) +
                                              " (SPEC.md STDMODEL-019)");
}

} // namespace cppl::clangbridge::detail
