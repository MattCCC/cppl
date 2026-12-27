#include "cppl/source/location.hpp"
#include "places.hpp"

#include <algorithm>
#include <array>
#include <clang-c/CXFile.h>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// What libclang reports of a cursor, a type and a location, read the one way
// every unit of the Clang bridge reads it (places.hpp).
namespace cppl::clangbridge::detail::bridge {

namespace {

class ScopedString {
  public:
    explicit ScopedString(CXString value) : value_(value) {}
    ~ScopedString() {
        clang_disposeString(value_);
    }

    ScopedString(const ScopedString&) = delete;
    ScopedString& operator=(const ScopedString&) = delete;
    ScopedString(ScopedString&&) = delete;
    ScopedString& operator=(ScopedString&&) = delete;

    [[nodiscard]] std::string str() const {
        const char* text = clang_getCString(value_);
        return text != nullptr ? std::string(text) : std::string();
    }

  private:
    CXString value_;
};

} // namespace

std::string take(CXString value) {
    return ScopedString(value).str();
}

source::SourceLocation presumed_location(CXSourceLocation location) {
    CXString file{};
    unsigned line = 0;
    unsigned column = 0;
    clang_getPresumedLocation(location, &file, &line, &column);

    source::SourceLocation result;
    result.file = take(file);
    result.line = line;
    result.column = column;
    return result;
}

std::optional<std::size_t> main_file_offset(CXSourceLocation location) {
    if (clang_Location_isFromMainFile(location) == 0) {
        return std::nullopt;
    }
    unsigned offset = 0;
    clang_getFileLocation(location, nullptr, nullptr, nullptr, &offset);
    return static_cast<std::size_t>(offset);
}

std::vector<CXCursor> written_children_of(CXCursor cursor) {
    std::vector<CXCursor> children;
    clang_visitChildren(
        cursor,
        [](CXCursor child, CXCursor, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(child);
            return CXChildVisit_Continue;
        },
        &children);
    return children;
}

namespace {

bool is_expression(CXCursor cursor) {
    return clang_isExpression(clang_getCursorKind(cursor)) != 0;
}

bool begins_with(CXCursor cursor, CXCursor first) {
    return clang_equalLocations(clang_getRangeStart(clang_getCursorExtent(cursor)),
                                clang_getRangeStart(clang_getCursorExtent(first))) != 0;
}

bool ends_with(CXCursor cursor, CXCursor last) {
    return clang_equalLocations(clang_getRangeEnd(clang_getCursorExtent(cursor)),
                                clang_getRangeEnd(clang_getCursorExtent(last))) != 0;
}

// Whether naming `type` evaluates an expression: the bound of an array of
// variable length is evaluated wherever in the type it stands.
bool variably_modified(CXType type, unsigned depth = 0) {
    const CXType canonical = clang_getCanonicalType(type);
    switch (canonical.kind) {
        case CXType_VariableArray:
            return true;
        case CXType_ConstantArray:
        case CXType_IncompleteArray:
            return depth > kMaxExpressionDepth || variably_modified(clang_getArrayElementType(canonical), depth + 1);
        case CXType_Pointer:
        case CXType_LValueReference:
        case CXType_RValueReference:
        case CXType_MemberPointer:
            return depth > kMaxExpressionDepth || variably_modified(clang_getPointeeType(canonical), depth + 1);
        default:
            return false;
    }
}

// The run of `expressions`, the children of `cursor` that are expressions, that
// are its operands, as the first of them and how many there are.
struct Operands {
    std::size_t first = 0;
    std::size_t count = 0;
};

Operands operands_among(CXCursor cursor, const std::vector<CXCursor>& expressions) {
    const std::size_t shown = expressions.size();
    const auto last = [shown](std::size_t count) {
        return count < shown ? Operands{shown - count, count} : Operands{0, shown};
    };
    switch (clang_getCursorKind(cursor)) {
        // The type stands before the operand, `(T)e` and `T{e}` included.
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXConstCastExpr:
        case CXCursor_CXXDynamicCastExpr:
        case CXCursor_CXXReinterpretCastExpr:
        case CXCursor_CXXAddrspaceCastExpr:
        case CXCursor_BuiltinBitCastExpr:
        case CXCursor_CompoundLiteralExpr:
            return last(1);
        // A name has no operand: what stands in its qualifier or among its
        // template arguments is part of the name. A template parameter Clang
        // has replaced refers to nothing, and shows the argument it stands for.
        case CXCursor_DeclRefExpr:
            return clang_isDeclaration(clang_getCursorKind(clang_getCursorReferenced(cursor))) != 0
                       ? Operands{}
                       : Operands{0, shown};
        case CXCursor_VarDecl:
        case CXCursor_ParmDecl:
            return last(clang_Cursor_isNull(clang_Cursor_getVarDeclInitializer(cursor)) != 0 ? 0 : 1);
        // `T(a, b)`, whose type may be written with expressions of its own.
        case CXCursor_CallExpr: {
            const int arguments = clang_Cursor_getNumArguments(cursor);
            return arguments >= 0 && clang_getCursorKind(clang_getCursorReferenced(cursor)) == CXCursor_Constructor
                       ? last(static_cast<std::size_t>(arguments))
                       : Operands{0, shown};
        }
        default:
            return Operands{0, shown};
    }
}

} // namespace

// SPEC: EXPR-031. libclang lists the expressions of a type a construct writes,
// of a qualifier and of template arguments like its operands, before them where
// the type stands before them. C++ evaluates none of them there, so none is an
// operand; only the bounds of an array of variable length are evaluated, and a
// construct naming such a type keeps every child.
std::vector<CXCursor> children_of(CXCursor cursor) {
    std::vector<CXCursor> children = written_children_of(cursor);
    // The object a member is named on stands first, where one is written, and
    // what its qualifier names after it. Clang shows no object for a member of
    // the implicit one, save `this` itself for a member of an anonymous union or
    // structure.
    if (clang_getCursorKind(cursor) == CXCursor_MemberRefExpr) {
        const bool object =
            !children.empty() && is_expression(children.front()) &&
            (clang_getCursorKind(children.front()) == CXCursor_CXXThisExpr || begins_with(cursor, children.front()));
        children.erase(children.begin() + (object ? 1 : 0), children.end());
        return children;
    }
    std::vector<CXCursor> expressions;
    std::ranges::copy_if(children, std::back_inserter(expressions), is_expression);
    if (expressions.empty()) {
        return children;
    }
    const Operands operands = operands_among(cursor, expressions);
    if (operands.count == expressions.size() || variably_modified(clang_getCursorType(cursor))) {
        return children;
    }
    std::size_t index = 0;
    std::erase_if(children, [&](CXCursor child) {
        if (!is_expression(child)) {
            return false;
        }
        const std::size_t at = index++;
        return at < operands.first || at >= operands.first + operands.count;
    });
    return children;
}

namespace {

// The two operands `form` compares: those of a built-in comparison, or of a call
// of a comparison operator's function, the object of a member first.
std::optional<std::pair<CXCursor, CXCursor>> compared_operands(CXCursor form) {
    if (clang_getCursorKind(form) == CXCursor_BinaryOperator) {
        const std::vector<CXCursor> operands = written_children_of(form);
        switch (clang_getCursorBinaryOperatorKind(form)) {
            case CXBinaryOperator_Cmp:
            case CXBinaryOperator_LT:
            case CXBinaryOperator_GT:
            case CXBinaryOperator_LE:
            case CXBinaryOperator_GE:
            case CXBinaryOperator_EQ:
            case CXBinaryOperator_NE:
                return operands.size() == 2 ? std::optional{std::pair{operands[0], operands[1]}} : std::nullopt;
            default:
                return std::nullopt;
        }
    }
    if (clang_getCursorKind(form) != CXCursor_CallExpr || clang_Cursor_getNumArguments(form) != 2) {
        return std::nullopt;
    }
    static constexpr std::array<std::string_view, 6> kComparisons{"operator==", "operator<=>", "operator<",
                                                                  "operator>",  "operator<=",  "operator>="};
    const std::string name = take(clang_getCursorSpelling(clang_getCursorReferenced(form)));
    if (std::ranges::find(kComparisons, name) == kComparisons.end()) {
        return std::nullopt;
    }
    return std::pair{clang_Cursor_getArgument(form, 0), clang_Cursor_getArgument(form, 1)};
}

// Whether `form` is what C++20 rewrites the comparison `node` writes as: with its
// operands exchanged, as the negation of `==`, or as the comparison of `<=>` with
// zero ([over.match.oper]). Clang shows the rewritten form beneath a node that
// spans the operator as it is written, and gives the form an extent of its own,
// which may end before it begins; the two operands compared are the node's, one
// beginning where it begins and the other ending where it ends.
bool rewrites_comparison(CXCursor node, CXCursor form) {
    for (unsigned depth = 0; depth < 4; ++depth) {
        if (clang_getCursorKind(form) == CXCursor_UnaryOperator &&
            clang_getCursorUnaryOperatorKind(form) == CXUnaryOperator_LNot) {
            const std::vector<CXCursor> negated = written_children_of(form);
            if (depth != 0 || negated.size() != 1) {
                return false;
            }
            form = negated.front();
            continue;
        }
        const auto operands = compared_operands(form);
        if (!operands.has_value()) {
            return false;
        }
        const auto& [left, right] = *operands;
        if ((begins_with(node, left) && ends_with(node, right)) ||
            (begins_with(node, right) && ends_with(node, left))) {
            return true;
        }
        form = compared_operands(strip_parens(left)).has_value() ? strip_parens(left) : strip_parens(right);
    }
    return false;
}

} // namespace

std::optional<CXCursor> implicit_operand(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_UnexposedExpr) {
        return std::nullopt;
    }
    const std::vector<CXCursor> inner = written_children_of(cursor);
    if (inner.size() != 1 || !is_expression(inner.front()) ||
        (clang_equalRanges(clang_getCursorExtent(cursor), clang_getCursorExtent(inner.front())) == 0 &&
         !rewrites_comparison(cursor, inner.front()))) {
        return std::nullopt;
    }
    return inner.front();
}

std::optional<CXCursor> enclosed_operand(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_ParenExpr) {
        return implicit_operand(cursor);
    }
    const std::vector<CXCursor> inner = written_children_of(cursor);
    return inner.size() == 1 ? std::optional{inner.front()} : std::nullopt;
}

CXCursor strip_parens(CXCursor cursor) {
    while (const std::optional<CXCursor> inner = enclosed_operand(cursor)) {
        cursor = *inner;
    }
    return cursor;
}

std::optional<CXCursor> cast_operand(CXCursor cast) {
    const std::vector<CXCursor> children = written_children_of(cast);
    const auto operand = std::ranges::find_if(children.rbegin(), children.rend(), is_expression);
    return operand != children.rend() ? std::optional{*operand} : std::nullopt;
}

bool written_here(CXSourceLocation location) {
    CXFile expanded_in = nullptr;
    CXFile spelled_in = nullptr;
    unsigned expanded = 0;
    unsigned spelled = 0;
    clang_getExpansionLocation(location, &expanded_in, nullptr, nullptr, &expanded);
    clang_getSpellingLocation(location, &spelled_in, nullptr, nullptr, &spelled);
    return expanded_in != nullptr && spelled_in != nullptr && clang_File_isEqual(expanded_in, spelled_in) != 0 &&
           expanded == spelled;
}

namespace {

struct Token {
    CXTokenKind kind = CXToken_Punctuation;
    std::string spelling;
};

// The tokens `cursor` is written with, none where a macro writes a part of it.
std::vector<Token> written_tokens(CXCursor cursor) {
    const CXSourceRange extent = clang_getCursorExtent(cursor);
    std::vector<Token> written;
    if (!written_here(clang_getRangeStart(extent)) || !written_here(clang_getRangeEnd(extent))) {
        return written;
    }
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, extent, &tokens, &count);
    written.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        written.push_back({clang_getTokenKind(tokens[index]), take(clang_getTokenSpelling(unit, tokens[index]))});
    }
    clang_disposeTokens(unit, tokens, count);
    return written;
}

// The position after the token that closes the bracket at `open`, if one does.
// Within `<...>` the first `>` outside every other bracket closes it, and `>>`
// closes two ([temp.names]).
std::optional<std::size_t> past_bracket(const std::vector<Token>& tokens, std::size_t open) {
    std::string awaited;
    for (std::size_t at = open; at < tokens.size(); ++at) {
        const std::string& token = tokens[at].spelling;
        if (token == "(") {
            awaited += ')';
        } else if (token == "[") {
            awaited += ']';
        } else if (token == "{") {
            awaited += '}';
        } else if (token == "<" && (awaited.empty() || awaited.back() == '>')) {
            awaited += '>';
        } else if (token == ">>" && awaited.ends_with(">>")) {
            awaited.resize(awaited.size() - 2);
        } else if (!awaited.empty() && token == awaited.substr(awaited.size() - 1)) {
            awaited.pop_back();
        }
        if (awaited.empty()) {
            return at + 1;
        }
    }
    return std::nullopt;
}

// Whether `tokens` are a name followed by `()`: a keyword or an identifier, each
// part of a qualified one with the template arguments it is given, or a
// `decltype`. As an expression libclang does not expose, that is `T()`.
bool names_then_parentheses(const std::vector<Token>& tokens) {
    std::size_t at = 0;
    const auto skip = [&](std::string_view token) {
        const bool stands = at < tokens.size() && tokens[at].spelling == token;
        at += stands ? 1 : 0;
        return stands;
    };
    const auto skip_brackets = [&](std::string_view open) {
        if (at < tokens.size() && tokens[at].spelling == open) {
            const std::optional<std::size_t> after = past_bracket(tokens, at);
            at = after.value_or(tokens.size());
            return after.has_value();
        }
        return false;
    };
    skip("typename");
    skip("::");
    do {
        if (skip("decltype")) {
            if (!skip_brackets("(")) {
                return false;
            }
            continue;
        }
        skip("template");
        if (at >= tokens.size() || (tokens[at].kind != CXToken_Identifier && tokens[at].kind != CXToken_Keyword)) {
            return false;
        }
        ++at;
        if (at < tokens.size() && tokens[at].spelling == "<" && !skip_brackets("<")) {
            return false;
        }
    } while (skip("::"));
    return skip("(") && skip(")") && at == tokens.size();
}

} // namespace

bool value_initialization(CXCursor cursor) {
    if (clang_getCursorKind(cursor) != CXCursor_UnexposedExpr || implicit_operand(cursor).has_value() ||
        !names_then_parentheses(written_tokens(cursor))) {
        return false;
    }
    CXEvalResult evaluated = clang_Cursor_Evaluate(cursor);
    if (evaluated == nullptr) {
        return false;
    }
    bool zero = false;
    switch (clang_EvalResult_getKind(evaluated)) {
        case CXEval_Int:
            zero = clang_EvalResult_getAsUnsigned(evaluated) == 0;
            break;
        case CXEval_Float:
            zero = clang_EvalResult_getAsDouble(evaluated) == 0;
            break;
        default:
            break;
    }
    clang_EvalResult_dispose(evaluated);
    return zero;
}

namespace {

// Whether the text of `cursor` ends with the brace that closes a class's body.
bool ends_its_body(CXCursor cursor) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(cursor), &tokens, &count);
    const bool closed = count != 0 && take(clang_getTokenSpelling(unit, tokens[count - 1])) == "}";
    clang_disposeTokens(unit, tokens, count);
    return closed;
}

// Whether the class `definition` was instantiated from `pattern`, implicitly or
// by `template struct S<T>;`, and not written out as a specialization of its own.
// An implicit instantiation stands where its pattern does. An explicit one stands
// where it was requested, and no body of its own is written there; a macro that
// writes one out is taken to instantiate its pattern too, which only adds members.
bool instantiated_from(CXCursor definition, CXCursor pattern) {
    return clang_equalLocations(clang_getCursorLocation(definition), clang_getCursorLocation(pattern)) != 0 ||
           !ends_its_body(definition);
}

} // namespace

// A specialization of a class template instantiated from a pattern shows no member
// as a child, so its members are read from that pattern, which declares each of
// them; a specialization written out shows its own.
std::vector<CXCursor> class_members(CXCursor definition) {
    const CXCursor pattern = clang_getSpecializedCursorTemplate(definition);
    if (clang_Cursor_isNull(pattern) != 0 || !instantiated_from(definition, pattern)) {
        return children_of(definition);
    }
    std::vector<CXCursor> members = children_of(definition);
    const CXCursor written = clang_getCursorDefinition(pattern);
    for (const CXCursor member : children_of(clang_Cursor_isNull(written) != 0 ? pattern : written)) {
        members.push_back(member);
    }
    return members;
}

std::vector<CXCursor> record_methods(CXType record) {
    std::vector<CXCursor> methods;
    clang_visitCXXMethods(
        clang_getCanonicalType(record),
        [](CXCursor method, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(method);
            return CXVisit_Continue;
        },
        &methods);
    return methods;
}

// A linkage specification declares what it holds into the scope that
// encloses it (C++ [dcl.link]): `namespace std` written inside an
// `extern "C++"` block, as a library header may first declare a class
// template, is the one namespace `std` of the translation unit.
CXCursor enclosing_scope(CXCursor cursor) {
    CXCursor parent = clang_getCursorSemanticParent(cursor);
    while (clang_getCursorKind(parent) == CXCursor_LinkageSpec) {
        parent = clang_getCursorSemanticParent(parent);
    }
    return parent;
}

std::string parameter_spelling(CXCursor parameter) {
    std::string spelling = take(clang_getCursorSpelling(parameter));
    const CXCursor function = clang_getCursorSemanticParent(parameter);
    const int count = clang_Cursor_getNumArguments(function);
    if (spelling.empty() || count < 2) {
        return spelling;
    }
    std::size_t shared = 0;
    std::optional<std::size_t> position;
    for (int index = 0; index < count; ++index) {
        const CXCursor sibling = clang_Cursor_getArgument(function, static_cast<unsigned>(index));
        if (take(clang_getCursorSpelling(sibling)) != spelling) {
            continue;
        }
        if (clang_equalCursors(sibling, parameter) != 0) {
            position = shared;
        }
        ++shared;
    }
    if (shared < 2 || !position.has_value()) {
        return spelling;
    }
    return spelling + "...[" + std::to_string(*position) + "]";
}

} // namespace cppl::clangbridge::detail::bridge
