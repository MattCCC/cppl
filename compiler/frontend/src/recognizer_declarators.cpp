// Reading declarators: qualified names, template arguments, return types,
// parameters, and what a specifier introduces.

#include "cppl/frontend/token.hpp"
#include "cppl/frontend/words.hpp"
#include "recognizer_state.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::frontend {

using detail::recognizer::conversion_function;
using detail::recognizer::is_one_of;
using detail::recognizer::is_type_keyword;
using detail::recognizer::kSpecifiersAfterType;

namespace detail::recognizer {

// Whether the word at `index` is followed by `::`. Such a word is the first
// component of a C++ nested-name-specifier, `pure::inner`, whatever C++L gives
// the word elsewhere: a namespace or a class of that name is all it can denote
// there (SPEC.md 3.1, WORD-008).
bool names_a_scope(const std::vector<Token>& tokens, std::size_t index) {
    return index + 1 < tokens.size() && tokens[index + 1].is_punctuator("::");
}

// Whether the token at `index` is the C++L specifier `word`, rather than the
// first component of a qualified name spelled with it.
bool is_specifier(const std::vector<Token>& tokens, std::size_t index, std::string_view word) {
    return index < tokens.size() && tokens[index].is_identifier(word) && !names_a_scope(tokens, index);
}

// Whether `token` is a C++ keyword, which names nothing. The mode a unit is
// read in is not known here, so the keywords are those of every mode since
// C++11.
bool is_keyword(const Token& token) {
    constexpr std::uint32_t unknown_mode = 0;
    return token.kind == TokenKind::Identifier && is_cpp_keyword(token.text, unknown_mode);
}

} // namespace detail::recognizer

namespace {

// How many tokens back the arguments of a template a name is qualified by are
// looked for.
constexpr std::size_t kMaxArgumentTokens = 4096;

// The alternative spellings of operators (`and` for `&&`). They lex as
// identifiers, but `verified and ready;` is an expression, not a declaration.
constexpr auto kAlternativeOperators = std::to_array<std::string_view>(
    {"and", "and_eq", "bitand", "bitor", "compl", "not", "not_eq", "or", "or_eq", "xor", "xor_eq"});

// C++ keywords whose `(` opens their operand and no parameter list:
// `for (...) decreases (m) {i};` after a `;` is a loop, not a function `for`,
// and `explicit (c) S(int);` declares the constructor `S`.
constexpr auto kOperandKeywords = std::to_array<std::string_view>(
    {"alignas", "alignof", "catch", "co_await", "co_return", "co_yield", "delete", "explicit", "for", "if", "new",
     "noexcept", "requires", "return", "sizeof", "static_assert", "switch", "throw", "typeid", "while",
     // A GNU or Microsoft attribute before a declaration (RFC 0032 CLI-029).
     "__attribute__", "__declspec"});

} // namespace

namespace detail::recognizer {

bool is_one_of(const Token& token, std::span<const std::string_view> words) {
    return token.kind == TokenKind::Identifier && std::ranges::find(words, token.text) != words.end();
}

// The first token at or after `first` that is no part of an attribute:
// `[[...]]`, `__attribute__((...))`, `__declspec(...)` and `alignas(...)`, in
// any number and order. Attributes keep their C++ placement and meaning
// (GRAMMAR.md 40), so neither their words nor their parentheses are read as
// the declaration's.
std::size_t past_attributes(const std::vector<Token>& tokens, std::size_t first) {
    constexpr auto words = std::to_array<std::string_view>({"__attribute__", "__declspec", "alignas"});
    std::size_t at = first;
    while (at + 1 < tokens.size()) {
        const bool listed = tokens[at].is_punctuator("[") && tokens[at + 1].is_punctuator("[");
        if (!listed && (!is_one_of(tokens[at], words) || !tokens[at + 1].is_punctuator("("))) {
            break;
        }
        const std::optional<std::size_t> end = templates::bracket_end(tokens, listed ? at : at + 1);
        if (!end.has_value() || (listed && !tokens[*end - 2].is_punctuator("]"))) {
            break;
        }
        at = *end;
    }
    return at;
}

} // namespace detail::recognizer

namespace {

// Whether `token` may be the name a declarator declares.
bool may_name_a_function(const Token& token) {
    return token.kind == TokenKind::Identifier && !is_type_keyword(token);
}

// The token past the word at `index` and past the operand it takes in
// parentheses, `decltype(x)` or `explicit (c)`. What an operand holds names
// nothing the declaration declares.
std::size_t past_word(const std::vector<Token>& tokens, std::size_t index) {
    const std::size_t next = index + 1;
    const bool operand = tokens[index].is_identifier("decltype") || is_one_of(tokens[index], kOperandKeywords);
    return operand && next < tokens.size() && tokens[next].is_punctuator("(")
               ? detail::templates::bracket_end(tokens, next).value_or(next)
               : next;
}

} // namespace

namespace detail::recognizer {

// The token past the name declared at `name`: the identifier, or an operator
// function's whole operator-function-id. `operator()` and `operator[]` hold
// brackets of their own, which are part of the name and never the parameter
// list; a conversion function's name is the type it converts to, up to the `(`
// that no template argument and no `decltype` holds.
std::size_t declarator_name_end(const std::vector<Token>& tokens, std::size_t name) {
    if (!tokens[name].is_identifier("operator")) {
        return name + 1;
    }
    const std::size_t at = name + 1;
    if (at + 1 < tokens.size() && ((tokens[at].is_punctuator("(") && tokens[at + 1].is_punctuator(")")) ||
                                   (tokens[at].is_punctuator("[") && tokens[at + 1].is_punctuator("]")))) {
        return at + 2;
    }
    if (at < tokens.size() && (tokens[at].is_identifier("new") || tokens[at].is_identifier("delete"))) {
        return at + 2 < tokens.size() && tokens[at + 1].is_punctuator("[") && tokens[at + 2].is_punctuator("]")
                   ? at + 3
                   : at + 1;
    }
    if (at < tokens.size() && tokens[at].kind == TokenKind::Punctuator && !tokens[at].is_punctuator("(")) {
        return at + 1;
    }
    std::size_t open = at;
    while (open < tokens.size() && tokens[open].kind != TokenKind::EndOfFile && !tokens[open].is_punctuator("(")) {
        open = templates::list_end(tokens, open).value_or(past_word(tokens, open));
    }
    return open;
}

// The token past the name declared at `name` and the arguments of an explicit
// specialization or instantiation, `f<(2)>`. Which specialization they name is
// Clang's to resolve, never this scan's (SPEC.md TEMPLATE-001).
std::size_t declarator_id_end(const std::vector<Token>& tokens, std::size_t name) {
    const std::size_t end = declarator_name_end(tokens, name);
    return templates::list_end(tokens, end).value_or(end);
}

} // namespace detail::recognizer

namespace {

// The name in the parentheses at `open` where they hold a declarator-id alone,
// `(f)`, `((f))`, `(C<int>::f)` or `(f<2>)`, and a parameter list follows them
// (C++ [dcl.meaning]). No function returns a function, so parentheses that a `(`
// follows are never a parameter list themselves.
std::optional<std::size_t> enclosed_name(const std::vector<Token>& tokens, std::size_t open) {
    if (open >= tokens.size() || !tokens[open].is_punctuator("(")) {
        return std::nullopt;
    }
    const std::optional<std::size_t> end = detail::templates::bracket_end(tokens, open);
    if (!end.has_value() || *end >= tokens.size() || !tokens[*end].is_punctuator("(")) {
        return std::nullopt;
    }
    std::size_t name = open;
    while (tokens[name].is_punctuator("(") || tokens[name].is_punctuator("::")) {
        ++name;
    }
    while (may_name_a_function(tokens[name])) {
        const std::size_t past = detail::recognizer::declarator_id_end(tokens, name);
        if (!tokens[past].is_punctuator("::")) {
            return detail::recognizer::declarator_parameters(tokens, name) == *end ? std::optional{name} : std::nullopt;
        }
        name = tokens[past + 1].is_identifier("template") ? past + 2 : past + 1;
    }
    return std::nullopt;
}

// The token just past the possibly qualified name beginning at `index`: `T`,
// `ns::T`, `::ns::T`, `C<int>::T` or `C<T>::template X<int>`. Nothing when the
// tokens there are not such a name. An operator-function-id, `operator*` or
// `C::operator&`, names a function and never a type, so it is not one either.
std::optional<std::size_t> past_qualified_name(const std::vector<Token>& tokens, std::size_t index) {
    std::size_t cursor = index;
    if (cursor < tokens.size() && tokens[cursor].is_punctuator("::")) {
        ++cursor;
    }
    while (true) {
        if (cursor < tokens.size() && tokens[cursor].is_identifier("template")) {
            ++cursor;
        }
        if (cursor >= tokens.size() || tokens[cursor].kind != TokenKind::Identifier ||
            tokens[cursor].is_identifier("operator") || is_one_of(tokens[cursor], kAlternativeOperators)) {
            return std::nullopt;
        }
        ++cursor;
        if (cursor < tokens.size() && tokens[cursor].is_punctuator("<")) {
            const std::optional<std::size_t> past = detail::templates::list_end(tokens, cursor);
            if (!past.has_value()) {
                return std::nullopt;
            }
            cursor = *past;
        }
        if (cursor >= tokens.size() || !tokens[cursor].is_punctuator("::")) {
            return cursor;
        }
        ++cursor;
    }
}

// Whether the tokens from `cursor` state a return type and then go on into a
// declarator. A name followed by an identifier or a pointer or reference
// operator is a type: were it the declarator's own name, as it is in `T x;`,
// `T(x)` or `ns::f()`, nothing but `(`, `[`, `=`, `{`, `,` or `;` could follow it.
//
// The specifiers C++ admits after a type name are passed over first, because
// they say nothing yet: `verified const int f()` returns `const int`, while
// `verified const c{};` declares `c` of type `verified const`. What follows
// them decides, as it does with none. `explicit` alone decides at once: it
// stands only on a constructor or a conversion function, which has no return
// type, so the word before it cannot be one.
bool begins_return_type(const std::vector<Token>& tokens, std::size_t cursor) {
    while (cursor < tokens.size() &&
           (is_one_of(tokens[cursor], kSpecifiersAfterType) || tokens[cursor].is_identifier("explicit"))) {
        if (tokens[cursor].is_identifier("explicit")) {
            return true;
        }
        ++cursor;
    }
    if (cursor >= tokens.size()) {
        return false;
    }
    // A conversion function, `operator unsigned()`, has no return type either:
    // C++ gives the word before its `operator` no meaning as a type.
    if (is_type_keyword(tokens[cursor]) ||
        (tokens[cursor].is_identifier("operator") && conversion_function(tokens, cursor))) {
        return true;
    }
    const std::optional<std::size_t> past = past_qualified_name(tokens, cursor);
    if (!past.has_value() || *past >= tokens.size()) {
        return false;
    }
    // SPEC: WORD-015, CXX-001. A suffix on the declarator in
    // `verified item __attribute__((used)) = 1;` is no second name.
    // Look past attributes, since a function may still follow an
    // attributed return type. An asm label already names its entity.
    cursor = *past;
    constexpr auto attributes = std::to_array<std::string_view>({"__attribute__", "__attribute", "__declspec"});
    while (cursor + 1 < tokens.size() && is_one_of(tokens[cursor], attributes) &&
           tokens[cursor + 1].is_punctuator("(")) {
        const auto close = detail::recognizer::matching_parenthesis(tokens, cursor + 1);
        if (close >= tokens.size())
            return false;
        cursor = close + 1;
    }
    if (cursor >= tokens.size())
        return false;
    const Token& after = tokens[cursor];
    if (after.is_identifier("asm") || after.is_identifier("__asm") || after.is_identifier("__asm__"))
        return false;
    // `T (f)(int x)` declares `f`: read as the declarator `T(f)(int x)`, it
    // would declare a function that returns a function.
    return after.kind == TokenKind::Identifier || after.is_punctuator("*") || after.is_punctuator("&") ||
           after.is_punctuator("&&") || enclosed_name(tokens, cursor).has_value();
}

} // namespace

namespace detail::recognizer {

// `pure`, `verified` and `unsafe` are declaration specifiers only where the
// following tokens cannot begin an ordinary declaration whose type carries that
// name: where a return type follows the word, and a declarator follows that
// (GRAMMAR.md 7). `verified pure` is both specifiers where a return type
// follows the second.
//
// A word followed by `::` is never a specifier. `pure::inner g();` declares a
// function returning a type of namespace `pure`, and reading the word as a
// specifier there would give the function a different return type, `::inner`,
// with no diagnostic at all.
bool specifier_introduces_declaration(const std::vector<Token>& tokens, std::size_t index) {
    const std::size_t next = index + 1;
    if (next >= tokens.size() || names_a_scope(tokens, index)) {
        return false;
    }
    if (!tokens[index].is_identifier("pure") && is_specifier(tokens, next, "pure") &&
        begins_return_type(tokens, next + 1)) {
        return true;
    }
    return begins_return_type(tokens, next);
}

} // namespace detail::recognizer

namespace detail::recognizer {

// The first token of the declarator named at `name`, whose name may stand in
// parentheses of its own, `(f)(int x)`.
std::size_t declarator_start(const std::vector<Token>& tokens, std::size_t name) {
    while (name > 0 && tokens[name - 1].is_punctuator("(")) {
        --name;
    }
    return name;
}

// Where the parameter list of the function declarator named at `name` opens:
// past the name and its arguments, the parentheses that hold them, `(f)(int x)`,
// and the attributes of the function, `f [[nodiscard]] (int x)`.
std::size_t declarator_parameters(const std::vector<Token>& tokens, std::size_t name) {
    std::size_t at = past_attributes(tokens, declarator_id_end(tokens, name));
    std::size_t start = qualified_name_start(tokens, name);
    while (at < tokens.size() && tokens[at].is_punctuator(")") && start > 0 && tokens[start - 1].is_punctuator("(")) {
        at = past_attributes(tokens, at + 1);
        --start;
    }
    return at;
}

// Whether the operator-function-id at `name` names a conversion function: a
// type follows `operator`, rather than an operator symbol, `new`, `delete`,
// `co_await` or a literal operator's `""`.
bool conversion_function(const std::vector<Token>& tokens, std::size_t name) {
    if (name + 1 >= tokens.size()) {
        return false;
    }
    const Token& next = tokens[name + 1];
    return next.kind != TokenKind::Punctuator && next.kind != TokenKind::StringLiteral && !next.is_identifier("new") &&
           !next.is_identifier("delete") && !next.is_identifier("co_await");
}

// The name a declarator at `name` declares, as diagnostics spell it: the
// identifier, or an operator function's whole operator-function-id,
// `operator()`, `operator[]`, `operator+`.
std::string declarator_name_text(const std::vector<Token>& tokens, std::size_t name) {
    std::string text(tokens[name].text);
    const std::size_t end = std::min(declarator_name_end(tokens, name), tokens.size());
    for (std::size_t at = name + 1; at < end; ++at) {
        if (tokens[at].kind != TokenKind::Punctuator) {
            text += ' ';
        }
        text += tokens[at].text;
    }
    return text;
}

// The name declared after `index`: the identifier a parameter list follows, past
// the arguments of an explicit specialization and the attributes between them.
// What brackets hold names nothing here, neither the arguments of a template,
// `Is<two()>::type f(int x)`, nor an attribute's, `[[nodiscard("why")]] int f()`.
std::optional<std::size_t> find_declarator_name(const std::vector<Token>& tokens, std::size_t index) {
    std::optional<std::size_t> candidate;
    std::size_t cursor = past_attributes(tokens, index + 1);
    while (cursor < tokens.size()) {
        const Token& token = tokens[cursor];
        if (token.kind == TokenKind::EndOfFile || token.is_punctuator(")") || token.is_punctuator(";") ||
            token.is_punctuator("{")) {
            break;
        }
        // An operator function is named by `operator` and the symbol after it,
        // whatever brackets that symbol holds.
        if (token.is_identifier("operator")) {
            return cursor;
        }
        std::size_t next = cursor + 1;
        if (token.kind == TokenKind::Identifier) {
            candidate = may_name_a_function(token) ? std::optional{cursor} : std::nullopt;
            next = past_word(tokens, cursor);
        } else if (const std::optional<std::size_t> arguments = templates::list_end(tokens, cursor);
                   candidate.has_value() && arguments.has_value()) {
            next = *arguments;
        } else if (token.is_punctuator("(") || token.is_punctuator("[")) {
            if (const std::optional<std::size_t> enclosed = enclosed_name(tokens, cursor); enclosed.has_value()) {
                return enclosed;
            }
            if (candidate.has_value() && token.is_punctuator("(")) {
                return candidate;
            }
            const std::optional<std::size_t> end = templates::bracket_end(tokens, cursor);
            if (!end.has_value()) {
                break;
            }
            candidate.reset();
            next = *end;
        } else {
            candidate.reset();
        }
        cursor = past_attributes(tokens, next);
    }
    return std::nullopt;
}

// The first token of the qualified-id whose last component is `name`, so
// `C<int>::f` is taken whole rather than as its last component, and `::n::f`
// from the `::` of the global scope. A reference to the specialization has to
// name it the way the author did.
std::size_t qualified_name_start(const std::vector<Token>& tokens, std::size_t name) {
    std::size_t start = name;
    while (start > 0) {
        // `C<int>::template f<int>` states that `f` is a template.
        const std::size_t scope = start > 1 && tokens[start - 1].is_identifier("template") ? start - 2 : start - 1;
        if (!tokens[scope].is_punctuator("::")) {
            break;
        }
        start = scope;
        if (scope == 0) {
            break;
        }
        std::size_t previous = scope - 1;
        if (tokens[previous].is_punctuator(">") || tokens[previous].is_punctuator(">>")) {
            const std::optional<std::size_t> open = templates::list_start(tokens, previous, kMaxArgumentTokens);
            if (!open.has_value() || *open == 0) {
                break;
            }
            previous = *open - 1;
        }
        // The `int` in `int ::n::f(int)` is no scope, nor any other keyword.
        if (tokens[previous].kind != TokenKind::Identifier || is_keyword(tokens[previous])) {
            break;
        }
        start = previous;
    }
    return start;
}

// The ordinary declarator - cv-qualifiers, ref-qualifiers, `noexcept`
// (optionally with a parenthesized operand), a trailing return type, and
// member markers such as `override`/`final` - stands between the parameter
// list and the first C++L clause (GRAMMAR.md 42-45: "Ordinary declarator,
// then C++L clauses, then body or semicolon"; C++L never splits it apart).
// This walks past exactly that stretch without needing to parse its grammar:
// it stops at the first token that begins a specification clause (a clause
// keyword immediately followed by '(') or at the body/semicolon that ends
// the declaration, keeping balanced parentheses (for `noexcept(expr)` and a
// trailing function-type return) skipped over rather than misread as a
// clause boundary.
//
// It also stops at a `,` that ends the declarator. What follows such a comma
// declares another name, so nothing after it is a clause of this one: in
// `int a(1), ensures(2);` the second declarator is an ordinary variable, and
// reading it as a clause would reinterpret valid C++ (SPEC.md WORD-008). A
// trailing return type's template arguments and an attribute list hold commas
// of their own, so their brackets are tracked; a `<` there is never a
// comparison, which could only stand inside parentheses.
//
// A `:` ends it too. It begins a constructor's mem-initializers, which belong to
// the body: in `explicit S(int a) : expects(a) {}` the member `expects` is
// initialized, and no clause is written. A trailing return type names its type
// before anything else, so a clause word there before any type, as in
// `auto f() -> ensures (&)[3]`, is that type. So is one that a `::` qualifies.
std::size_t skip_ordinary_declarator_suffix(const std::vector<Token>& tokens, std::size_t cursor) {
    std::size_t nesting = 0;
    bool awaiting_return_type = false;
    while (cursor < tokens.size()) {
        const Token& token = tokens[cursor];
        if (token.kind == TokenKind::EndOfFile || token.is_punctuator("{") || token.is_punctuator(";") ||
            token.is_identifier("try")) {
            break;
        }
        if (nesting == 0 && token.is_punctuator(",")) {
            break;
        }
        if (nesting == 0 && token.is_punctuator(":")) {
            break;
        }
        // A trailing requires-clause ends where its constraint does, whatever
        // braces its requirements are written in.
        if (nesting == 0 && !awaiting_return_type && token.is_identifier("requires")) {
            if (const std::optional<std::size_t> end = templates::constraint_end(tokens, cursor)) {
                cursor = *end;
                continue;
            }
        }
        // No ordinary declarator suffix holds a clause word outside a trailing
        // return type, so one stops the suffix with or without its `(`; the
        // clause reader refuses a clause written without one (GRAMMAR.md 50).
        if (nesting == 0 && !awaiting_return_type && !tokens[cursor - 1].is_punctuator("::") &&
            is_specification_clause(token)) {
            break;
        }
        if (token.is_punctuator("->")) {
            awaiting_return_type = true;
        } else if (token.kind == TokenKind::Identifier &&
                   !is_one_of(token, std::to_array<std::string_view>(
                                         {"const", "volatile", "typename", "struct", "class", "enum", "union"}))) {
            awaiting_return_type = false;
        }
        if (token.is_punctuator("(")) {
            // A parenthesis that is never closed runs to the end of the file,
            // and so does the suffix: the result stays a token of the file.
            const std::size_t close = matching_parenthesis(tokens, cursor);
            if (close >= tokens.size()) {
                return tokens.size() - 1;
            }
            cursor = close + 1;
            continue;
        }
        if (token.is_punctuator("<") || token.is_punctuator("[")) {
            ++nesting;
        } else if ((token.is_punctuator(">") || token.is_punctuator("]")) && nesting > 0) {
            --nesting;
        } else if (token.is_punctuator(">>")) {
            nesting = nesting > 2 ? nesting - 2 : 0;
        }
        ++cursor;
    }
    return cursor;
}

} // namespace detail::recognizer

} // namespace cppl::frontend
