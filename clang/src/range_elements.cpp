#include "access.hpp"
#include "aggregate_values.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "types.hpp"

#include <clang-c/Index.h>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

// The arrays a range-based `for` iterates and the elements it declares its loop
// variable from (SPEC.md LOOP-004, STMT-005, STDMODEL-019). C++ states the loop
// by variables no program names: `auto&& __range = range;`, then `__begin`, the
// first element's address, and a loop variable initialized from `*__begin`
// ([stmt.ranged]). That element is the one a subscript of the array selects at
// the position, so it is named, bounded, read and bound as `range[i]` is.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

namespace {

// Whether `variable` is the one C++ declares for a range-based `for` under a
// name that starts with `name`: the name is reserved, so no variable a program
// may declare has it ([lex.name]).
bool hidden_as(CXCursor variable, std::string_view name) {
    return clang_getCursorKind(variable) == CXCursor_VarDecl &&
           take(clang_getCursorSpelling(variable)).starts_with(name);
}

// The variable `expression` names, where it is one of those.
std::optional<CXCursor> hidden_variable(CXCursor expression, std::string_view name) {
    expression = strip_parens(expression);
    if (clang_getCursorKind(expression) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor variable = clang_getCursorReferenced(expression);
    return hidden_as(variable, name) ? std::optional{variable} : std::nullopt;
}

// The element the loop variable `variable` is initialized from: what a
// reference is bound to, and what a copy copies.
std::optional<IteratedArray> initial_element(CXCursor variable) {
    const CXCursor initializer = strip_parens(clang_Cursor_getVarDeclInitializer(variable));
    if (clang_getCursorKind(initializer) == CXCursor_CallExpr &&
        clang_getCursorKind(clang_getCursorReferenced(initializer)) == CXCursor_Constructor &&
        clang_Cursor_getNumArguments(initializer) == 1) {
        return iterated_array(clang_Cursor_getArgument(initializer, 0));
    }
    return iterated_array(initializer);
}

// The type of an element of `array`, a built-in array or a `std::array`.
CXType element_of(CXType array) {
    array = clang_getCanonicalType(array);
    return array.kind == CXType_ConstantArray ? clang_getArrayElementType(array)
                                              : clang_Type_getTemplateArgumentAsType(array, 0);
}

CXType without_qualifiers(CXType type) {
    return clang_getUnqualifiedType(clang_getCanonicalType(type));
}

} // namespace

bool hidden_loop_variable(CXCursor variable) {
    return hidden_as(variable, "__range") || hidden_as(variable, "__begin") || hidden_as(variable, "__end");
}

// A built-in array decays to its first element's address, and a `std::array`
// gives it by `begin()`. A range of any other type is none of these.
std::optional<IteratedArray> iterated_array(CXCursor cursor) {
    cursor = strip_parens(cursor);
    if (clang_getCursorKind(cursor) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(cursor) != CXUnaryOperator_Deref) {
        return std::nullopt;
    }
    const std::vector<CXCursor> operand = children_of(cursor);
    const std::optional<CXCursor> iterator =
        operand.size() == 1 ? hidden_variable(operand.front(), "__begin") : std::nullopt;
    if (!iterator) {
        return std::nullopt;
    }
    CXCursor first = strip_parens(clang_Cursor_getVarDeclInitializer(*iterator));
    if (clang_getCursorKind(first) == CXCursor_CallExpr) {
        const std::vector<CXCursor> called = children_of(first);
        const CXCursor member = called.empty() ? clang_getNullCursor() : strip_parens(called.front());
        const std::vector<CXCursor> object = children_of(member);
        if (clang_getCursorKind(member) != CXCursor_MemberRefExpr || object.size() != 1 ||
            take(clang_getCursorSpelling(member)) != "begin") {
            return std::nullopt;
        }
        first = object.front();
    }
    const std::optional<CXCursor> range = hidden_variable(first, "__range");
    const CXCursor named = range ? clang_Cursor_getVarDeclInitializer(*range) : clang_getNullCursor();
    if (clang_Cursor_isNull(named) != 0) {
        return std::nullopt;
    }
    const std::optional<std::uint64_t> extent = element_count(clang_getCursorType(named));
    return extent ? std::optional{IteratedArray{*iterator, named, *extent}} : std::nullopt;
}

// The array `named` names, for `range` to iterate: a local, what a parameter
// designates, or the array a reference local is another name for, whose indices
// had their values where that reference was bound. Its extent is its type's, and
// the places this body tracks it as must give the same one. The elements a
// pointer designates are reached where each is formed, under the pointer's
// capability.
bool BodyLowering::iterate_array(CXCursor named, const Locals& locals, RangeIteration& range) {
    const auto refuse = [&](const std::string& reason) {
        reject(reason);
        return false;
    };
    const std::string unformed = "array '" + range.range + "', the range of the range-based for at " +
                                 describe_location(range.statement) +
                                 ", is not storage of this body whose elements a subscript forms places of";
    const CXType array = clang_getCursorType(named);
    const std::optional<ResolvedAccess> access = resolve_access(named);
    const std::optional<std::uint64_t> extent = element_count(array);
    if (!access || !extent) {
        return refuse(unformed);
    }
    range.terms = index_terms(*access, signature, locals);
    for (const Expr& term : range.terms) {
        if (const auto* unstated = std::get_if<Unsupported>(&term.node)) {
            return refuse(unstated->reason);
        }
    }
    range.array = access->declaration;
    range.path = access->path;
    range.path.push_back(
        PlaceStep{PlaceStep::Kind::SymbolicElement, 0, static_cast<std::uint32_t>(range.terms.size())});
    range.extent = static_cast<std::int64_t>(*extent);
    range.element = convert_type(element_of(array), 0, ReferenceModel::Opaque, refinements);
    if (access->library_array || clang_getCanonicalType(array).kind == CXType_Record) {
        library_models.insert(source::RepresentationKind::StdArray);
    }
    const bool object = aggregates::structural(range.element);
    if (!object && !scalar_type(range.element)) {
        return refuse("the elements of '" + range.range + "' are '" + range.element.spelling +
                      "', which a range-based for does not bind: an integer, floating, enumeration or Boolean "
                      "element, or a record or an array whose members are all modeled, is modeled");
    }
    range.declared = object || access->dereferenced;
    if (!access->dereferenced && tracked_extent(locals, range.array, range.path, range.path.size() - 1) != *extent) {
        return refuse(unformed);
    }
    if (!range.declared) {
        return true;
    }
    // Where the loop variable is of another type than the element, C++ converts
    // each element, by whatever that conversion runs.
    const CXType written = clang_getCursorType(range.variable);
    const CXTypeKind kind = clang_getCanonicalType(written).kind;
    const bool reference = kind == CXType_LValueReference || kind == CXType_RValueReference;
    const CXType declared = reference ? reference_value_type(written) : written;
    if (clang_equalTypes(without_qualifiers(declared), without_qualifiers(element_of(array))) == 0) {
        return refuse("initializing loop variable '" + take(clang_getCursorSpelling(range.variable)) + "' of type '" +
                      take(clang_getTypeSpelling(written)) + "' from an element of type '" + range.element.spelling +
                      "' is a conversion that is not modeled");
    }
    if (!reference) {
        if (std::optional<std::string> user = aggregates::user_provided_copy(declared)) {
            return refuse(*user);
        }
    }
    return true;
}

// The loop variable of one iteration, declared from the element as a local is:
// a reference names the element's places, an object takes a copy of them, each
// formed where it owes its bound or its capability. The hidden variable walking
// the array stands for the index the element is selected at, which is this
// iteration's position whatever the body writes.
std::optional<Expr> BodyLowering::declare_range_variable(const RangeIteration& range, const Continuation& body,
                                                         const Locals& head, unsigned depth) {
    const std::optional<IteratedArray> element = initial_element(range.variable);
    if (!element) {
        return reject("the element loop variable '" + take(clang_getCursorSpelling(range.variable)) +
                      "' is initialized from could not be resolved");
    }
    Locals state = head;
    Local walking{.declaration = element->iterator,
                  .type = boolean_type(),
                  .spelling = "the element of the range-based for at " + describe_location(range.statement)};
    walking.index_value = range.terms;
    walking.index_value.push_back(read_place(state, range.position, range.statement));
    walking.fixes_indices = true;
    walking.tracks_initialization = true;
    state.push_back(std::move(walking));
    const std::vector<CXCursor> declared{range.variable};
    return lower_declaration(declared, 0, body, state, depth);
}

} // namespace cppl::clangbridge::detail
