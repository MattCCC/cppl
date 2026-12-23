#include "expectations.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/source/location.hpp"
#include "default_arguments.hpp"
#include "floating.hpp"
#include "library_functions.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "symbols.hpp"

#include <algorithm>
#include <clang-c/CXDiagnostic.h>
#include <clang-c/CXErrorCode.h>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <map>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

// SPEC: ARITH-019. `__builtin_expect(e, c)` is the value of `e`, and `c` is
// evaluated beside it. An integer constant expression is evaluated without an
// effect and without undefined behavior; any other `c` could have either.
//
// libclang computes a value for an expression and does not say whether it is a
// constant expression: it folds `2147483647 + 1`, `1 << 40` and a `const
// double` into a value too. So Clang is asked as C++ asks it. The unit is read
// a second time with each expectation in a template argument at its own place,
// where the names it uses mean what they mean in the call, and Clang accepts a
// template argument exactly where it is a constant expression. That reading is
// a question alone: nothing else of it is used. What follows a question keeps
// its line and column, which a program can read.
//
// Clang then evaluates `c` as a constant, and the program evaluates it where it
// runs. The two agree where they do the same operations on the same values in
// one order, which holds of the constructs named below. An expectation is
// followed through these, into the functions it calls, and one that holds any
// other is not read.
namespace cppl::clangbridge {

namespace detail {
namespace {

using bridge::children_of;
using bridge::presumed_location;
using bridge::qualified_name_of;
using bridge::strip_parens;
using bridge::take;

constexpr std::string_view kNotConstant =
    "the second argument of '__builtin_expect' is not an integer constant expression, so evaluating it could have an "
    "effect or undefined behavior (SPEC.md ARITH-019)";

// What is said of an expectation that is not followed, around the reason.
constexpr std::string_view kNotShown =
    "the second argument of '__builtin_expect' is not shown to do in the call what it does in a constant expression: ";
constexpr std::string_view kNameIt = ". Name a 'constexpr' variable that holds its value (SPEC.md ARITH-019)";

// The template argument an expectation is asked in, before and after its text.
// `__type_pack_element` is Clang's own, so the unit needs no declaration for it.
constexpr std::string_view kAskedOpen = "(__type_pack_element<((";
constexpr std::string_view kAskedClose = ") ? 0 : 0), long>)0";

// The most constructs one expectation and the functions it calls may hold.
constexpr std::size_t kMaxConstructs = 4096;

// The expectations of one unit that Clang is yet to be asked about, which the
// parse on this thread notes for as long as this lives.
class Noted {
  public:
    struct Expectation {
        std::size_t length = 0;
        source::SourceLocation location;
        // Of the parenthesis that closes the call.
        source::SourceLocation closing;
    };

    Noted() : previous_(std::exchange(current(), this)) {}
    ~Noted() {
        current() = previous_;
    }
    Noted(const Noted&) = delete;
    Noted& operator=(const Noted&) = delete;
    Noted(Noted&&) = delete;
    Noted& operator=(Noted&&) = delete;

    static Noted*& current() {
        thread_local Noted* noted = nullptr;
        return noted;
    }

    // The unit's own text, and each expectation by the offset it has there.
    // None stands in another: one that calls the builtin is not noted.
    std::string text;
    std::map<std::size_t, Expectation> written;

  private:
    Noted* previous_;
};

// Whether `callee` is the builtin itself, which Clang lets no program define or
// declare with another type. A function of its name with other parameters is a
// function of the program and returns what its body says.
bool is_builtin_expect(CXCursor callee) {
    return symbol_of(callee) == "c:@F@__builtin_expect";
}

// Whether `callee` returns one value in a constant expression and may return
// another where the program runs it.
bool asks_where_it_is_evaluated(CXCursor callee) {
    const std::string name = take(clang_getCursorSpelling(callee));
    return (name == "is_constant_evaluated" && in_std(callee)) || name == "__builtin_is_constant_evaluated" ||
           name == "__builtin_constant_p";
}

// Whether a construct of kind `kind` evaluates nothing beneath it.
bool evaluates_nothing(CXCursorKind kind) {
    switch (kind) {
        case CXCursor_IntegerLiteral:
        case CXCursor_FloatingLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_StringLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_CXXNullPtrLiteralExpr:
        case CXCursor_CXXThisExpr:
        case CXCursor_DeclRefExpr:
        case CXCursor_UnaryExpr:
        case CXCursor_SizeOfPackExpr:
        case CXCursor_ConceptSpecializationExpr:
        case CXCursor_RequiresExpr:
        case CXCursor_TypeRef:
        case CXCursor_TemplateRef:
        case CXCursor_NamespaceRef:
        case CXCursor_TypeAliasDecl:
        case CXCursor_TypedefDecl:
        case CXCursor_StaticAssert:
        case CXCursor_WarnUnusedResultAttr:
        case CXCursor_NullStmt:
        case CXCursor_BreakStmt:
        case CXCursor_ContinueStmt:
            return true;
        default:
            return false;
    }
}

// Says that an object of the class type `type`, or an array of such, is made,
// and nothing of any other type.
std::optional<std::string> object_made(CXType type) {
    CXType made = clang_getCanonicalType(type);
    while (made.kind == CXType_ConstantArray) {
        made = clang_getCanonicalType(clang_getArrayElementType(made));
    }
    if (made.kind != CXType_Record) {
        return std::nullopt;
    }
    return "it makes an object of class type '" + take(clang_getTypeSpelling(clang_getUnqualifiedType(made))) + "'";
}

// Why the construct `cursor` may evaluate something else than the `parts` it
// shows, or does not evaluate them alike, and nothing where it does. What a
// call runs is `called_definition`'s to say.
std::optional<std::string> shown_apart(CXCursor cursor, const std::vector<CXCursor>& parts) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    switch (kind) {
        case CXCursor_IfStmt:
            // `if consteval` shows no condition: its first part is a branch.
            if (parts.empty() || clang_getCursorKind(parts.front()) == CXCursor_CompoundStmt) {
                return "'if consteval' asks where it is evaluated";
            }
            return std::nullopt;
        case CXCursor_InitListExpr:
            // The initializers its members have of their own are not shown.
            return object_made(clang_getCursorType(cursor));
        case CXCursor_CXXNewExpr:
            return "'new' allocates, which may fail there";
        case CXCursor_UnexposedExpr:
            // Of the nodes Clang does not name, one adds nothing to what stands
            // within it.
            if (is_wrapper(cursor, parts)) {
                return std::nullopt;
            }
            break;
        case CXCursor_MemberRefExpr:
            // A property names no member: reading it calls a function.
            if (clang_Cursor_isNull(clang_getCursorReferenced(cursor)) == 0) {
                return std::nullopt;
            }
            break;
        case CXCursor_CallExpr:
        case CXCursor_ParenExpr:
        case CXCursor_UnaryOperator:
        case CXCursor_BinaryOperator:
        case CXCursor_CompoundAssignOperator:
        case CXCursor_ConditionalOperator:
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_ArraySubscriptExpr:
        case CXCursor_CompoundStmt:
        case CXCursor_DeclStmt:
        case CXCursor_ReturnStmt:
        case CXCursor_SwitchStmt:
        case CXCursor_CaseStmt:
        case CXCursor_DefaultStmt:
        case CXCursor_WhileStmt:
        case CXCursor_DoStmt:
        case CXCursor_ForStmt:
        case CXCursor_VarDecl:
        case CXCursor_ParmDecl:
            return std::nullopt;
        default:
            break;
    }
    return "it holds a construct that is not followed, '" + take(clang_getCursorKindSpelling(kind)) + "'";
}

// Whether a value of type `type` may be rounded, by itself or in a vector.
bool may_be_rounded(CXType type) {
    const CXTypeKind kind = clang_getCanonicalType(type).kind;
    return floating_type(type) || kind == CXType_Complex || kind == CXType_Vector || kind == CXType_ExtVector;
}

// Whether `target` names a variable that holds its own value: what is written
// to it nobody else sees. A reference, a pointer, an element or a member may
// belong to the function that calls.
bool names_a_value(CXCursor target) {
    const CXCursor named = strip_parens(target);
    const CXType type = clang_getCursorType(clang_getCursorReferenced(named));
    return clang_getCursorKind(named) == CXCursor_DeclRefExpr &&
           clang_equalTypes(type, clang_getNonReferenceType(type)) != 0;
}

// Why the expression `cursor` may compute another value from its `parts` in the
// call, and nothing where it does not. C++ leaves open how a floating-point
// operation rounds, and in what order the operands of most operators are
// evaluated. A function that writes its own variables alone, each write by
// itself, returns one value in any order; `in_order` says that `cursor` is
// evaluated by itself.
std::optional<std::string> computed_apart(CXCursor cursor, const std::vector<CXCursor>& parts, bool in_order) {
    if (std::ranges::any_of(parts, [](CXCursor part) { return may_be_rounded(clang_getCursorType(part)); })) {
        return "it computes in floating point, which may round otherwise there";
    }
    if (effect_of(cursor) != Effect::None && (!in_order || parts.empty() || !names_a_value(parts.front()))) {
        return "it writes otherwise than by a statement that gives a local variable its value";
    }
    return std::nullopt;
}

// Whether what `cursor` evaluates is evaluated by itself where `cursor` is.
bool keeps_order(CXCursor cursor, const std::vector<CXCursor>& parts) {
    return clang_getCursorKind(cursor) == CXCursor_ParenExpr || is_comma(cursor) || is_wrapper(cursor, parts);
}

CXType value_type(CXType type) {
    return clang_getUnqualifiedType(clang_getNonReferenceType(clang_getCanonicalType(type)));
}

// The definition the call `cursor` runs, where this unit shows it and all the
// call evaluates, and otherwise what is not shown.
std::expected<CXCursor, std::string> called_definition(CXCursor cursor) {
    const CXCursor callee = clang_getCursorReferenced(cursor);
    const CXCursorKind kind = clang_getCursorKind(callee);
    if (kind == CXCursor_Constructor) {
        return std::unexpected(object_made(clang_getCursorType(cursor)).value_or("it makes an object"));
    }
    // `pick(0)(1)` names `pick` and runs the function that one returns.
    if ((kind != CXCursor_FunctionDecl && kind != CXCursor_CXXMethod) ||
        clang_equalTypes(value_type(clang_getCursorResultType(callee)), value_type(clang_getCursorType(cursor))) == 0) {
        return std::unexpected("it calls a function through a pointer or a conversion");
    }
    if (asks_where_it_is_evaluated(callee)) {
        return std::unexpected("it calls '" + take(clang_getCursorSpelling(callee)) +
                               "', which asks where it is evaluated");
    }
    const std::string calls = "it calls '" + qualified_name_of(callee) + "'";
    if (clang_CXXMethod_isVirtual(callee) != 0) {
        return std::unexpected(calls + ", which is virtual, so another function may run");
    }
    for (int index = 0; index < clang_Cursor_getNumArguments(cursor); ++index) {
        // A declaration of the function writes it, which need not be the one
        // that defines it.
        if (is_default_argument(clang_Cursor_getArgument(cursor, static_cast<unsigned>(index)))) {
            return std::unexpected(calls + " with a default argument, which the call does not show");
        }
    }
    const CXCursor definition = clang_getCursorDefinition(callee);
    if (clang_Cursor_isNull(definition) != 0) {
        return std::unexpected(calls + ", which this translation unit does not define");
    }
    return definition;
}

// Why evaluating `expression` where it stands is not shown to do what
// evaluating it as a constant does, and nothing where each construct it holds,
// and each of the functions it calls, is one named above.
std::optional<std::string> evaluated_apart(CXCursor expression) {
    struct Construct {
        CXCursor cursor;
        bool in_order;
    };
    std::vector<Construct> pending{{expression, true}};
    std::vector<CXCursor> entered;
    // The last is taken first, so the reason is the first the text gives.
    const auto follow = [&](const std::vector<CXCursor>& cursors, bool in_order) {
        for (const CXCursor cursor : std::views::reverse(cursors)) {
            pending.push_back({cursor, in_order});
        }
    };
    for (std::size_t met = 0; !pending.empty(); ++met) {
        const auto [cursor, in_order] = pending.back();
        pending.pop_back();
        if (met >= kMaxConstructs) {
            return "it evaluates more constructs than are followed";
        }
        const CXCursorKind kind = clang_getCursorKind(cursor);
        if (evaluates_nothing(kind)) {
            continue;
        }
        const std::vector<CXCursor> parts = children_of(cursor);
        if (std::optional<std::string> reason = shown_apart(cursor, parts)) {
            return reason;
        }
        if (clang_isExpression(kind) == 0) {
            follow(parts, true);
            continue;
        }
        if (std::optional<std::string> reason = computed_apart(cursor, parts, in_order)) {
            return reason;
        }
        if (kind == CXCursor_CallExpr) {
            const std::expected<CXCursor, std::string> definition = called_definition(cursor);
            if (!definition) {
                return definition.error();
            }
            if (std::ranges::none_of(entered,
                                     [&](CXCursor known) { return clang_equalCursors(known, *definition) != 0; })) {
                entered.push_back(*definition);
                follow(children_of(*definition), true);
            }
        }
        follow(parts, in_order && keeps_order(cursor, parts));
    }
    return std::nullopt;
}

// Notes the second argument of `call` by the place it has in the unit's own
// text, from its first token to the parenthesis that closes the call, and
// returns whether it has one there: a macro that writes either token, or
// another file, gives it none.
bool note(CXCursor call) {
    Noted* const noted = Noted::current();
    const CXSourceLocation first = clang_getRangeStart(clang_getCursorExtent(clang_Cursor_getArgument(call, 1)));
    const CXSourceLocation past = clang_getRangeEnd(clang_getCursorExtent(call));
    if (noted == nullptr || clang_Location_isFromMainFile(first) == 0 || clang_Location_isFromMainFile(past) == 0) {
        return false;
    }
    CXFile file = nullptr;
    unsigned begin = 0;
    unsigned end = 0;
    clang_getFileLocation(first, &file, nullptr, nullptr, &begin);
    clang_getFileLocation(past, nullptr, nullptr, nullptr, &end);
    std::size_t size = 0;
    const char* const bytes = clang_getFileContents(clang_Cursor_getTranslationUnit(call), file, &size);
    if (bytes == nullptr || begin >= end || end > size || bytes[end - 1] != ')') {
        return false;
    }
    if (noted->text.empty()) {
        noted->text.assign(bytes, size);
    }
    source::SourceLocation closing = presumed_location(past);
    --closing.column;
    noted->written.insert_or_assign(begin,
                                    Noted::Expectation{end - 1 - begin, presumed_location(first), std::move(closing)});
    return true;
}

// Where in `text` each error stands that Clang reports of the unit `request`
// describes when `text` is its own, an error of another file at no offset of
// it; nothing where Clang could not read the unit.
std::optional<std::vector<std::size_t>> errors_in(const ParseRequest& request, const std::string& text) {
    const std::unique_ptr<void, decltype(&clang_disposeIndex)> index(clang_createIndex(0, 0), clang_disposeIndex);
    std::vector<const char*> arguments;
    arguments.reserve(request.arguments.size() + 1);
    for (const std::string& argument : request.arguments) {
        arguments.push_back(argument.c_str());
    }
    // A warning about the question is none about the program, and `-Werror`
    // would make it an answer.
    arguments.push_back("-w");
    CXUnsavedFile unsaved{request.path.c_str(), text.data(), static_cast<unsigned long>(text.size())};
    CXTranslationUnit read = nullptr;
    if (index == nullptr ||
        clang_parseTranslationUnit2(index.get(), request.path.c_str(), arguments.data(),
                                    static_cast<int>(arguments.size()), &unsaved, 1, CXTranslationUnit_None,
                                    &read) != CXError_Success ||
        read == nullptr) {
        return std::nullopt;
    }
    const std::unique_ptr<std::remove_pointer_t<CXTranslationUnit>, decltype(&clang_disposeTranslationUnit)> unit(
        read, clang_disposeTranslationUnit);
    std::vector<std::size_t> errors;
    for (unsigned at = 0; at < clang_getNumDiagnostics(unit.get()); ++at) {
        CXDiagnostic diagnostic = clang_getDiagnostic(unit.get(), at);
        const CXDiagnosticSeverity severity = clang_getDiagnosticSeverity(diagnostic);
        if (severity == CXDiagnostic_Error || severity == CXDiagnostic_Fatal) {
            const CXSourceLocation location = clang_getDiagnosticLocation(diagnostic);
            unsigned offset = 0;
            clang_getFileLocation(location, nullptr, nullptr, nullptr, &offset);
            errors.push_back(clang_Location_isFromMainFile(location) != 0 ? offset : text.size());
        }
        clang_disposeDiagnostic(diagnostic);
    }
    return errors;
}

// Puts what follows it on the line and at the column of `location`.
std::string resumed_at(const source::SourceLocation& location) {
    return "\n#line " + std::to_string(location.line) + "\n" +
           std::string(std::max<std::size_t>(location.column, 1) - 1, ' ');
}

// Refuses, in `result`, each expectation `noted` holds that is not an integer
// constant expression where it is written. An error that stands in none of them
// answers for none, so it refuses all.
void ask(const ParseRequest& request, const Noted& noted, TranslationUnit& result) {
    struct Asked {
        std::size_t begin = 0;
        std::size_t end = 0;
        const source::SourceLocation* location = nullptr;
    };
    std::vector<Asked> asked;
    std::string text;
    std::size_t copied = 0;
    for (const auto& [offset, expectation] : noted.written) {
        text.append(noted.text, copied, offset - copied);
        const std::size_t begin = text.size();
        text += kAskedOpen;
        text.append(noted.text, offset, expectation.length);
        text += kAskedClose;
        text += resumed_at(expectation.closing);
        asked.push_back({begin, text.size(), &expectation.location});
        copied = offset + expectation.length;
    }
    text.append(noted.text, copied);
    const std::optional<std::vector<std::size_t>> errors = errors_in(request, text);
    const auto stands_in = [](std::size_t error, const Asked& one) {
        return one.begin <= error && error < one.end;
    };
    const bool unanswered = !errors || std::ranges::any_of(*errors, [&](std::size_t error) {
        return std::ranges::none_of(asked, [&](const Asked& one) { return stands_in(error, one); });
    });
    for (const Asked& one : asked) {
        if (unanswered || std::ranges::any_of(*errors, [&](std::size_t error) { return stands_in(error, one); })) {
            result.has_errors = true;
            result.diagnostics.push_back(
                {Severity::Error, Category::UnsupportedSemantics, std::string(kNotConstant), *one.location});
        }
    }
}

} // namespace

std::optional<std::expected<CXCursor, std::string>> expected_value(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_CallExpr || clang_Cursor_getNumArguments(cursor) != 2 ||
        !is_builtin_expect(clang_getCursorReferenced(cursor))) {
        return std::nullopt;
    }
    const CXCursor expectation = clang_Cursor_getArgument(cursor, 1);
    const CXCursorKind kind = clang_getCursorKind(strip_parens(expectation));
    if (kind != CXCursor_IntegerLiteral && kind != CXCursor_CXXBoolLiteralExpr) {
        if (const std::optional<std::string> reason = evaluated_apart(expectation)) {
            return std::unexpected(std::string(kNotShown) + *reason + std::string(kNameIt));
        }
        if (!note(cursor)) {
            return std::unexpected(std::string(kNotConstant));
        }
    }
    return clang_Cursor_getArgument(cursor, 0);
}

} // namespace detail

std::expected<TranslationUnit, std::string> parse(const ParseRequest& request) {
    detail::Noted noted;
    std::expected<TranslationUnit, std::string> unit = detail::parse_unit(request);
    if (unit.has_value() && !unit->has_errors && !noted.written.empty()) {
        detail::ask(request, noted, *unit);
    }
    return unit;
}

} // namespace cppl::clangbridge
