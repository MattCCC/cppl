#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Arrays of dynamic storage duration in the resource program (SPEC.md
// MEM-064).
//
// This is the composition of MEM-056 and MEM-057, not a mechanism of its own:
// `new T[N]` acquires one region of `N` leaves of dynamic storage, released by
// the array `delete[]` form, which the lowering follows as an object `new`
// made and whose elements it follows as a local array's runs; accesses go
// through MEM-057's offsets. `delete[]` and `delete` end every element of what
// their pointer designates and release it by their own form, whatever that
// is, so the certificate checker decides the form, the first element and
// every bound (MEM-011 to MEM-013). Only a bound that is a constant is
// admitted: `Begin` and `End` change the lifetime of a constant number of
// leaves.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kDynamic = "MEM-056";
constexpr std::string_view kDynamicArrays = "MEM-064";

// The semantic identity of `std::nothrow` ([new.syn]).
constexpr std::string_view kNothrow = "c:@N@std@nothrow";

// Larger arrays are refused rather than followed, as MEM-057 refuses them.
constexpr long long kMaxElements = 1LL << 20;

constexpr unsigned kMaxBoundDepth = 32;

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

ResourceRefusal refuse(CXCursor at, std::string message) {
    return resource_refusal(at, std::string(kDynamicArrays), std::move(message));
}

ResourceRefusal unresolved(CXCursor at, std::string_view what) {
    return resource_refusal(at, std::string(kCorrespondence), "the " + std::string(what) + " could not be resolved");
}

struct Token {
    std::string spelling;
    CXTokenKind kind = CXToken_Punctuation;
    unsigned offset = 0; // in its file
};

// Where Clang gives a new-expression no extent, as for a type spelled with a
// builtin type transformation and no initializer, the tokens from its
// location to the end of its last operand, `reconstructed`: read to name the
// form, never to admit it.
CXSourceRange extent_of(CXCursor cursor, bool& reconstructed) {
    const CXSourceRange extent = clang_getCursorExtent(cursor);
    reconstructed = clang_Range_isNull(extent) != 0;
    if (!reconstructed) {
        return extent;
    }
    const CXSourceLocation begin = clang_getCursorLocation(cursor);
    CXFile file = nullptr;
    unsigned last = 0;
    clang_getFileLocation(begin, &file, nullptr, nullptr, &last);
    CXSourceLocation end = begin;
    for (const CXCursor child : children_of(cursor)) {
        const CXSourceLocation child_end = clang_getRangeEnd(clang_getCursorExtent(child));
        CXFile child_file = nullptr;
        unsigned offset = 0;
        clang_getFileLocation(child_end, &child_file, nullptr, nullptr, &offset);
        if (child_file != nullptr && clang_File_isEqual(child_file, file) != 0 && offset > last) {
            last = offset;
            end = child_end;
        }
    }
    return clang_getRange(begin, end);
}

std::vector<Token> tokens_of(CXCursor cursor, bool& reconstructed) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, extent_of(cursor, reconstructed), &tokens, &count);
    std::vector<Token> spelled;
    spelled.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        unsigned offset = 0;
        clang_getFileLocation(clang_getTokenLocation(unit, tokens[index]), nullptr, nullptr, nullptr, &offset);
        spelled.push_back(
            Token{take(clang_getTokenSpelling(unit, tokens[index])), clang_getTokenKind(tokens[index]), offset});
    }
    if (tokens != nullptr) {
        clang_disposeTokens(unit, tokens, count);
    }
    return spelled;
}

// The token closing the bracket at `open`, counting every kind of bracket,
// or none where the tokens end first.
std::optional<std::size_t> closing(const std::vector<Token>& tokens, std::size_t open) {
    std::size_t depth = 0;
    for (std::size_t index = open; index < tokens.size(); ++index) {
        const std::string& token = tokens[index].spelling;
        if (token == "(" || token == "[" || token == "{") {
            ++depth;
        } else if (token == ")" || token == "]" || token == "}") {
            if (depth == 0) {
                return std::nullopt;
            }
            if (--depth == 0) {
                return index;
            }
        }
    }
    return std::nullopt;
}

// What an array new-expression's tokens say: a placement, a parenthesized
// type-id, how many bounds it writes and whether the first is `[]`, and its
// initializer.
enum class Initializer : std::uint8_t { None, Parentheses, Braces };

struct ArraySyntax {
    bool readable = false;
    bool placement = false;
    bool parenthesized = false;
    std::size_t bounds = 0;
    bool deduced = false;
    Initializer initializer = Initializer::None;
    bool empty = true;
    // A builtin type transformation such as `__remove_reference_t`, which
    // may name an array type with no `[` the lowering reads.
    bool transformed = false;
    // A macro the type-id names expands to one with an expression in it,
    // such as an array bound, which the tokens do not show.
    bool macro = false;
};

// The token closing the template argument list opened at `open`, where `>>`
// closes two, or none where the tokens end first.
std::optional<std::size_t> closing_angle(const std::vector<Token>& tokens, std::size_t open) {
    std::size_t depth = 0;
    for (std::size_t index = open; index < tokens.size(); ++index) {
        const std::string& token = tokens[index].spelling;
        if (token == "<") {
            ++depth;
        } else if (token == ">" || token == ">>") {
            const std::size_t closes = token == ">" ? 1 : 2;
            if (closes > depth) {
                return std::nullopt;
            }
            depth -= closes;
            if (depth == 0) {
                return index;
            }
        } else if (token == "(" || token == "[" || token == "{") {
            const std::optional<std::size_t> close = closing(tokens, index);
            if (!close.has_value()) {
                return std::nullopt;
            }
            index = *close;
        } else if (token == ")" || token == "]" || token == "}") {
            return std::nullopt;
        }
    }
    return std::nullopt;
}

// Whether an operand of `expression` is spelled in a macro and stands, once
// expanded, at one of the identifiers `names` of its type-id: that macro
// expands to a type-id with an expression in it.
bool spelled_by_macro(CXCursor expression, const std::vector<unsigned>& names) {
    CXFile file = nullptr;
    clang_getFileLocation(clang_getCursorLocation(expression), &file, nullptr, nullptr, nullptr);
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) == 0) {
            continue;
        }
        const CXSourceLocation location = clang_getCursorLocation(child);
        CXFile expanded_file = nullptr;
        CXFile spelled_file = nullptr;
        unsigned expanded = 0;
        unsigned spelled = 0;
        clang_getExpansionLocation(location, &expanded_file, nullptr, nullptr, &expanded);
        clang_getSpellingLocation(location, &spelled_file, nullptr, nullptr, &spelled);
        if (expanded_file == nullptr || file == nullptr || clang_File_isEqual(expanded_file, file) == 0) {
            continue;
        }
        const bool from_macro = expanded != spelled || clang_File_isEqual(expanded_file, spelled_file) == 0;
        if (from_macro && std::ranges::contains(names, expanded)) {
            return true;
        }
    }
    return false;
}

ArraySyntax array_syntax(CXCursor expression) {
    bool reconstructed = false;
    const std::vector<Token> tokens = tokens_of(expression, reconstructed);
    ArraySyntax syntax;
    // The identifiers of the type-id outside every bracket.
    std::vector<unsigned> names;
    const auto read = [&](bool readable) {
        syntax.readable = readable && !reconstructed;
        syntax.macro = spelled_by_macro(expression, names);
        return syntax;
    };
    std::size_t at = 0;
    if (at < tokens.size() && tokens[at].spelling == "::") {
        ++at;
    }
    if (at >= tokens.size() || tokens[at].spelling != "new") {
        return read(false);
    }
    ++at;
    for (const Token& token : tokens) {
        if (token.kind == CXToken_Keyword && token.spelling.starts_with("__")) {
            syntax.transformed = true;
        }
    }
    if (at < tokens.size() && tokens[at].spelling == "(") {
        const std::optional<std::size_t> close = closing(tokens, at);
        if (!close.has_value()) {
            return read(false);
        }
        const std::size_t next = *close + 1;
        if (next >= tokens.size() || tokens[next].spelling == "(" || tokens[next].spelling == "{") {
            syntax.parenthesized = true;
            for (std::size_t index = at; index < *close; ++index) {
                syntax.bounds += tokens[index].spelling == "[" ? 1U : 0U;
            }
            return read(true);
        }
        syntax.placement = true;
        at = next;
    }
    for (std::size_t index = at; index < tokens.size(); ++index) {
        const std::string& token = tokens[index].spelling;
        if (token == "[") {
            const std::optional<std::size_t> close = closing(tokens, index);
            if (!close.has_value()) {
                return read(false);
            }
            if (syntax.bounds == 0) {
                syntax.deduced = *close == index + 1;
            }
            ++syntax.bounds;
            index = *close;
            continue;
        }
        // A template argument list, and a builtin type transformation's
        // operand, are part of the type they name: a `[` there is no bound
        // of the `new`, and a `(` no initializer.
        if (token == "<") {
            const std::optional<std::size_t> close = closing_angle(tokens, index);
            if (!close.has_value()) {
                return read(false);
            }
            index = *close;
            continue;
        }
        if (tokens[index].kind == CXToken_Keyword && token.starts_with("__") && index + 1 < tokens.size() &&
            tokens[index + 1].spelling == "(") {
            const std::optional<std::size_t> close = closing(tokens, index + 1);
            if (!close.has_value()) {
                return read(false);
            }
            index = *close;
            continue;
        }
        if (token == "(" || token == "{") {
            const std::optional<std::size_t> close = closing(tokens, index);
            if (!close.has_value() || *close + 1 != tokens.size()) {
                return read(false);
            }
            syntax.initializer = token == "(" ? Initializer::Parentheses : Initializer::Braces;
            syntax.empty = *close == index + 1;
            break;
        }
        if (tokens[index].kind == CXToken_Identifier) {
            names.push_back(tokens[index].offset);
        }
    }
    return read(true);
}

// Whether `bound` is written with an integer, character or boolean literal,
// an enumerator, `sizeof` or `alignof`, through parentheses and conversions:
// an integral constant expression that reads no object and has no operation
// whose definedness it would owe.
bool constant_bound(CXCursor bound, unsigned depth) {
    if (depth > kMaxBoundDepth) {
        return false;
    }
    switch (clang_getCursorKind(bound)) {
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_UnaryExpr: // `sizeof` and `alignof`, whose operand is not evaluated
            return true;
        case CXCursor_DeclRefExpr:
            return clang_getCursorKind(clang_getCursorReferenced(bound)) == CXCursor_EnumConstantDecl;
        case CXCursor_ParenExpr:
        case CXCursor_UnexposedExpr: {
            const std::optional<CXCursor> operand = bridge::enclosed_operand(bound);
            return operand.has_value() && constant_bound(*operand, depth + 1);
        }
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXFunctionalCastExpr: {
            const std::optional<CXCursor> operand = bridge::cast_operand(bound);
            return operand.has_value() && constant_bound(*operand, depth + 1);
        }
        default:
            return false;
    }
}

// The value of a constant bound, converted to `std::size_t` as Clang
// converted it, or none where it does not evaluate to an integer.
std::optional<unsigned long long> bound_value(CXCursor bound) {
    CXEvalResult evaluated = clang_Cursor_Evaluate(bound);
    if (evaluated == nullptr) {
        return std::nullopt;
    }
    std::optional<unsigned long long> value;
    if (clang_EvalResult_getKind(evaluated) == CXEval_Int) {
        if (clang_EvalResult_isUnsignedInt(evaluated) != 0) {
            value = clang_EvalResult_getAsUnsigned(evaluated);
        } else if (const long long signed_value = clang_EvalResult_getAsLongLong(evaluated); signed_value >= 0) {
            value = static_cast<unsigned long long>(signed_value);
        }
    }
    clang_EvalResult_dispose(evaluated);
    return value;
}

// The parts of an admitted array new-expression: whether it is
// `std::nothrow`'s, its bound, the elements its initializer names in order,
// and the state it begins its objects in.
struct ArrayForm {
    bool nothrow = false;
    std::uint32_t elements = 0;
    std::vector<CXCursor> values;
    resource::ObjectState established = resource::ObjectState::Indeterminate;
};

std::expected<ArrayForm, ResourceRefusal> array_form(CXCursor expression) {
    const ArraySyntax syntax = array_syntax(expression);
    // What the type is spelled with is named first, read or not.
    if (syntax.transformed) {
        return std::unexpected(refuse(expression, "a 'new' whose type is spelled with a builtin type "
                                                  "transformation is not modeled by the resource program"));
    }
    if (syntax.macro) {
        return std::unexpected(refuse(expression, "a 'new' whose type is spelled by a macro that expands to an "
                                                  "array bound or another expression is not modeled by the resource "
                                                  "program"));
    }
    if (!syntax.readable) {
        return std::unexpected(unresolved(expression, "tokens of this 'new[]'"));
    }
    if (syntax.parenthesized) {
        return std::unexpected(refuse(expression, "a 'new[]' of a parenthesized type-id is not modeled by the "
                                                  "resource program"));
    }
    if (syntax.bounds == 0) {
        return std::unexpected(refuse(expression, "a 'new' of a type named by an alias of an array type or by a "
                                                  "template specialization, with no '[', is not modeled by the "
                                                  "resource program"));
    }
    if (syntax.bounds > 1) {
        return std::unexpected(refuse(expression, "a 'new[]' of an array of more than one dimension is not "
                                                  "modeled by the resource program"));
    }
    std::vector<CXCursor> parts = operands_of(expression);
    ArrayForm form;
    if (syntax.placement) {
        const CXCursor named = parts.empty() ? clang_getNullCursor() : parts.front();
        const CXCursor referenced = clang_getCursorReferenced(named);
        form.nothrow = !parts.empty() && clang_getCursorKind(named) == CXCursor_DeclRefExpr &&
                       take(clang_getCursorUSR(referenced)) == kNothrow &&
                       clang_Location_isInSystemHeader(clang_getCursorLocation(referenced)) != 0;
        if (!form.nothrow) {
            return std::unexpected(refuse(expression, "a placement 'new[]' other than 'new (std::nothrow)' is not "
                                                      "modeled by the resource program"));
        }
        parts.erase(parts.begin());
    }
    // The bound comes first, written or, for `[]`, the count Clang deduced
    // from the initializer (C++ [expr.new]).
    if (parts.empty()) {
        return std::unexpected(unresolved(expression, "bound of this 'new[]'"));
    }
    const CXCursor bound = parts.front();
    parts.erase(parts.begin());
    const std::optional<unsigned long long> value =
        constant_bound(bound, 0) ? bound_value(bound) : std::optional<unsigned long long>{};
    if (!value.has_value()) {
        return std::unexpected(refuse(bound, "a 'new[]' whose bound is not a literal, an enumerator, 'sizeof' or "
                                             "'alignof' is not modeled by the resource program: the number of "
                                             "objects it makes would be a term, whose lifetimes the program does "
                                             "not begin"));
    }
    if (*value == 0) {
        return std::unexpected(refuse(bound, "a 'new[]' of zero elements, which makes no object, is not modeled "
                                             "by the resource program"));
    }
    if (*value > static_cast<unsigned long long>(kMaxElements)) {
        return std::unexpected(
            refuse(bound, "a 'new[]' of more elements than the lowering follows is not modeled by the resource "
                          "program"));
    }
    form.elements = static_cast<std::uint32_t>(*value);
    switch (syntax.initializer) {
        case Initializer::None:
            form.established = resource::ObjectState::Indeterminate;
            if (!parts.empty()) {
                return std::unexpected(unresolved(expression, "initializer of this 'new[]'"));
            }
            return form;
        case Initializer::Parentheses:
        case Initializer::Braces: {
            // `()` and `{}` value-initialize every element; a list names the
            // first elements, and the rest are value-initialized (C++
            // [dcl.init], [dcl.init.aggr]).
            form.established = resource::ObjectState::Initialized;
            if (syntax.empty && syntax.initializer == Initializer::Parentheses) {
                // Clang may state the value-initialization by an operation
                // of no operand, which evaluates nothing.
                if (parts.size() > 1 ||
                    (parts.size() == 1 && (clang_getCursorKind(parts.front()) != CXCursor_UnexposedExpr ||
                                           !operands_of(parts.front()).empty()))) {
                    return std::unexpected(unresolved(expression, "initializer of this 'new[]'"));
                }
                return form;
            }
            const CXCursorKind list =
                syntax.initializer == Initializer::Braces ? CXCursor_InitListExpr : CXCursor_CXXParenListInitExpr;
            if (parts.size() != 1 || clang_getCursorKind(parts.front()) != list) {
                return std::unexpected(unresolved(expression, "initializer of this 'new[]'"));
            }
            form.values = operands_of(parts.front());
            if (form.values.size() > form.elements) {
                return std::unexpected(refuse(expression, "a 'new[]' with more initializers than elements is not "
                                                          "modeled by the resource program"));
            }
            for (const CXCursor element : form.values) {
                const CXCursorKind kind = clang_getCursorKind(element);
                if (kind == CXCursor_InitListExpr) {
                    return std::unexpected(refuse(element, "a 'new[]' whose element is initialized by a braced list "
                                                           "is not modeled by the resource program"));
                }
                if (kind == CXCursor_UnexposedExpr && !bridge::implicit_operand(element).has_value()) {
                    return std::unexpected(refuse(element, "a 'new[]' initialized by a designated or otherwise "
                                                           "unresolved element is not modeled by the resource "
                                                           "program"));
                }
            }
            return form;
        }
    }
    return std::unexpected(unresolved(expression, "initializer of this 'new[]'"));
}

// The scalar element type an array new-expression allocates, where MEM-064
// admits it.
std::expected<kernel::IntType, ResourceRefusal> element_type(CXCursor expression) {
    const CXType type = clang_getCursorType(expression);
    if (clang_getCanonicalType(type).kind != CXType_Pointer) {
        return std::unexpected(unresolved(expression, "type this 'new[]' allocates"));
    }
    const CXType element = clang_getPointeeType(clang_getCanonicalType(type));
    const std::string spelling = take(clang_getTypeSpelling(element));
    if (clang_isConstQualifiedType(element) != 0 || clang_isVolatileQualifiedType(element) != 0) {
        return std::unexpected(refuse(expression, "a 'new[]' of the cv-qualified type '" + spelling +
                                                      "' is not modeled by the resource program"));
    }
    const CXTypeKind kind = element.kind;
    if (kind == CXType_ConstantArray || kind == CXType_IncompleteArray || kind == CXType_VariableArray ||
        kind == CXType_DependentSizedArray) {
        return std::unexpected(refuse(expression, "a 'new[]' of an array of more than one dimension is not "
                                                  "modeled by the resource program"));
    }
    const auto scalar = resource_scalar(element);
    if (!scalar) {
        return std::unexpected(refuse(expression, "a 'new[]' of elements of " + scalar.error() +
                                                      " is not modeled by the resource program"));
    }
    // The type as written: an alignment a typedef states is not its
    // canonical type's.
    const CXType written = clang_getPointeeType(type);
    if (clang_Type_getAlignOf(written) != clang_Type_getAlignOf(clang_getCanonicalType(written))) {
        return std::unexpected(refuse(expression, "a 'new[]' of the over-aligned type '" +
                                                      take(clang_getTypeSpelling(written)) +
                                                      "' is not modeled by the resource program"));
    }
    return *scalar;
}

} // namespace

bool resource_new_array(CXCursor expression) {
    if (clang_getCursorKind(expression) != CXCursor_CXXNewExpr) {
        return false;
    }
    const ArraySyntax syntax = array_syntax(expression);
    if (syntax.bounds > 0 || syntax.transformed || syntax.macro) {
        return true;
    }
    // An array type named with no `[`: through an alias, or a template
    // specialization, which may be one (C++ [expr.new]).
    for (const CXCursor child : children_of(expression)) {
        const CXCursorKind kind = clang_getCursorKind(child);
        if (kind == CXCursor_TemplateRef) {
            return true;
        }
        if (kind == CXCursor_TypeRef) {
            const CXTypeKind named = clang_getCanonicalType(clang_getCursorType(child)).kind;
            if (named == CXType_ConstantArray || named == CXType_IncompleteArray || named == CXType_VariableArray ||
                named == CXType_DependentSizedArray) {
                return true;
            }
        }
    }
    return false;
}

// `new T[N]...` into the local pointer `into`, of `type`: the storage of `N`
// leaves is acquired, the initializer's elements evaluated in order and the
// `N` objects begun together, and `into` then designates the first; the
// region is the result. `declared` is whether the unit declares an
// allocation or deallocation function of its own (MEM-056, MEM-064).
ResourceLowering::Lowered<resource::RegionVar> ResourceLowering::lower_new_array(CXCursor expression,
                                                                                 resource::PointerVar into,
                                                                                 const kernel::IntType& type,
                                                                                 CXCursor at, bool declared) {
    auto form = array_form(expression);
    if (!form) {
        return std::unexpected(std::move(form.error()));
    }
    const auto element = element_type(expression);
    if (!element) {
        return std::unexpected(element.error());
    }
    if (!(*element == type)) {
        return std::unexpected(resource_refusal(at, std::string(kCorrespondence),
                                                "the array 'new[]' makes here is not of the type the pointer "
                                                "points to"));
    }
    if (declared) {
        return std::unexpected(resource_refusal(expression, std::string(kDynamic),
                                                "a 'new' in a unit that declares an allocation or deallocation "
                                                "function of its own is not modeled by the resource program"));
    }
    const std::uint32_t leaves = form->elements;
    const resource::RegionVar region{program_.regions++};
    Live made;
    made.declaration = expression;
    made.type = *element;
    made.storage = resource::StorageKind::Dynamic;
    made.object.name = "new " + take(clang_getTypeSpelling(clang_getPointeeType(clang_getCursorType(expression)))) +
                       "[" + std::to_string(leaves) + "]";
    made.object.region = region;
    made.object.leaves = leaves;
    const auto evaluate = [&]() -> Done {
        for (const CXCursor value : form->values) {
            auto computed = value_of(value, 0);
            if (!computed) {
                return std::unexpected(computed.error());
            }
            if (!(computed->type == *element)) {
                return std::unexpected(resource_refusal(value, std::string(kCorrespondence),
                                                        "an initializer of this 'new[]' is not of its element type"));
            }
        }
        return {};
    };
    const auto absent = [&](resource::PointerVar storage) {
        made.object.storage = storage;
        made.object.pointer = storage;
        made.object.version = fresh_version();
        made.object.state = resource::ObjectState::Absent;
        made.object.runs = {LiveRun{0, leaves, resource::ObjectState::Absent, made.object.version}};
    };

    if (form->nothrow) {
        // MEM-056's non-throwing form: guarded by the pointer it sets, and
        // begun where a test of that pointer opens it.
        forget_guarded(into);
        emit(resource::Acquire{into,
                               region,
                               resource::StorageKind::Dynamic,
                               resource::ReleaseForm::DeleteArray,
                               {},
                               resource::integer(leaves),
                               1,
                               true},
             expression);
        const std::size_t before = program_.nodes.size();
        if (Done evaluated = evaluate(); !evaluated) {
            return std::unexpected(evaluated.error());
        }
        if (program_.nodes.size() != before) {
            return std::unexpected(refuse(expression, "the initializer of a non-throwing 'new[]' that reads an "
                                                      "object is not modeled by the resource program: whether it "
                                                      "is evaluated where the allocation fails is not pinned down"));
        }
        absent(into);
        made.guard = into;
        made.begins = form->established;
        state_.unscoped.push_back(std::move(made));
        return region;
    }

    const resource::PointerVar storage{program_.pointers++};
    const std::uint32_t acquired = emit(resource::Acquire{storage,
                                                          region,
                                                          resource::StorageKind::Dynamic,
                                                          resource::ReleaseForm::DeleteArray,
                                                          {},
                                                          resource::integer(leaves),
                                                          1,
                                                          false},
                                        expression);
    // `std::bad_alloc` from the allocation function ([new.delete.array]):
    // nothing is acquired. A constant bound is never erroneous.
    if (Done exited = exit_by_exception({OpenEnd{acquired, resource::EdgeKind::Exceptional}}, expression); !exited) {
        return std::unexpected(exited.error());
    }
    absent(storage);
    state_.unscoped.push_back(std::move(made));
    if (Done evaluated = evaluate(); !evaluated) {
        return std::unexpected(evaluated.error());
    }
    const resource::PointerVar begun{program_.pointers++};
    const resource::Version contents = fresh_version();
    emit(resource::Begin{begun, storage, leaves, 1, form->established, contents}, expression);
    if (Live* object = find_dynamic(region); object != nullptr) {
        object->object.pointer = begun;
        object->object.state = form->established;
        object->object.version = contents;
        object->object.runs = {LiveRun{0, leaves, form->established, contents}};
    }
    forget_guarded(into);
    emit(resource::Copy{into, storage}, at);
    return region;
}

// `delete p` and `delete[] p` where `p` designates something: the lifetime of
// every element of the object the lowering knows `p` designates ends through
// `p`, one leaf where it knows none, and its storage is released through `p`
// by `form`. Whether `p` is at that object's first element, and whether the
// form is the one its storage was acquired by, is the checker's to decide
// (MEM-011, MEM-012, MEM-064).
void ResourceLowering::release_dynamic(resource::PointerVar pointer, resource::RegionVar region,
                                       const kernel::IntType& type, resource::ReleaseForm form, CXCursor at) {
    const Place place = place_through(pointer, region, type);
    LiveObject* object =
        place.object != nullptr && place.object->naming == Naming::Object ? &place.object->object : nullptr;
    std::uint32_t leaves = 1;
    if (object != nullptr) {
        collapse_runs(*object, false);
        leaves = object->leaves;
    }
    const resource::Version ended = fresh_version();
    emit(resource::End{pointer, leaves, ended}, at);
    // `emit` does not move what is live, so `object` still names it.
    if (object != nullptr) {
        object->state = resource::ObjectState::Absent;
        object->version = ended;
        if (!object->runs.empty()) {
            object->runs = {LiveRun{0, leaves, resource::ObjectState::Absent, ended}};
        }
    }
    emit(resource::Release{pointer, form, {}}, at);
    std::erase_if(state_.unscoped, [&](const Live& released) { return released.object.region == region; });
}

// Where routes meet, the runs of the dynamic array at `index` of the objects
// no scope ends: cut wherever a run of any route ends, each piece keeping its
// state and version where every route gives it the same ones, and otherwise
// in the least state and at a join version, as a local array's (MEM-057).
void ResourceLowering::join_dynamic_runs(std::vector<Route>& routes, std::size_t index) {
    std::vector<const LiveObject*> arrivals;
    arrivals.reserve(routes.size());
    for (const Route& route : routes) {
        arrivals.push_back(&route.state.unscoped[index].object);
    }
    std::vector<std::uint32_t> cuts;
    for (const LiveObject* arriving : arrivals) {
        for (const LiveRun& run : arriving->runs) {
            cuts.push_back(run.lo);
            cuts.push_back(run.hi);
        }
    }
    std::ranges::sort(cuts);
    const auto [first, last] = std::ranges::unique(cuts);
    cuts.erase(first, last);
    const auto holding = [](const LiveObject& object, std::uint32_t leaf) -> const LiveRun& {
        for (const LiveRun& run : object.runs) {
            if (leaf < run.hi) {
                return run;
            }
        }
        return object.runs.back();
    };
    struct Piece {
        LiveRun run;
        std::vector<resource::Version> versions;
    };
    std::vector<Piece> pieces;
    for (std::size_t cut = 0; cut + 1 < cuts.size(); ++cut) {
        Piece piece{LiveRun{cuts[cut], cuts[cut + 1], resource::ObjectState::Initialized, {}}, {}};
        for (const LiveObject* arriving : arrivals) {
            const LiveRun& run = holding(*arriving, cuts[cut]);
            piece.run.state = std::min(piece.run.state, run.state);
            piece.versions.push_back(run.version);
        }
        if (!pieces.empty() && pieces.back().run.state == piece.run.state && pieces.back().versions == piece.versions) {
            pieces.back().run.hi = piece.run.hi;
        } else {
            pieces.push_back(std::move(piece));
        }
    }
    std::vector<LiveRun> runs;
    for (Piece& piece : pieces) {
        const bool agree = std::ranges::all_of(
            piece.versions, [&](const resource::Version& version) { return version == piece.versions.front(); });
        piece.run.version = agree ? piece.versions.front() : fresh_version();
        runs.push_back(piece.run);
    }
    LiveObject& joined = routes.front().state.unscoped[index].object;
    joined.runs = std::move(runs);
    joined.state = resource::ObjectState::Initialized;
    for (const LiveRun& run : joined.runs) {
        joined.state = std::min(joined.state, run.state);
    }
    joined.version = joined.runs.front().version;
}

} // namespace cppl::clangbridge::detail
