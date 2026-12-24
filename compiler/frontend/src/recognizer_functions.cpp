// Recognizing verified functions and their clauses, and explicit
// instantiations.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "recognizer_state.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

namespace {

using detail::recognizer::past_attributes;

// The tokens from `from` to `to` without the attributes among them, each
// followed by a space.
std::string spelled_without_attributes(const std::vector<Token>& tokens, std::size_t from, std::size_t to) {
    std::string text;
    for (std::size_t at = past_attributes(tokens, from); at < to; at = past_attributes(tokens, at + 1)) {
        text += std::string(tokens[at].text) + ' ';
    }
    return text;
}

} // namespace

namespace detail::recognizer {

// `template T f<args>(params);` at namespace scope: an explicit instantiation
// definition of a function template (SPEC.md TEMPLATE-001).
//
// Recognizing this is textual and deliberately narrow. `template <` introduces
// a template rather than instantiating one; `extern template` instantiates
// nothing here; and a class instantiation, `template struct C<int>;`, has no
// parameter list, so no declarator name is found. Whether the name resolves,
// and to which specialization, stays Clang's decision.
bool try_explicit_instantiation(const TokenStream& stream, const std::vector<Token>& tokens, std::size_t index,
                                ExplicitInstantiation& instantiation, std::size_t& next_index) {
    if (!tokens[index].is_identifier("template") || index + 1 >= tokens.size() ||
        tokens[index + 1].is_punctuator("<")) {
        return false;
    }
    if (index > 0 && tokens[index - 1].is_identifier("extern")) {
        return false;
    }
    const std::optional<std::size_t> name = find_declarator_name(tokens, index);
    if (!name.has_value()) {
        return false;
    }
    const std::size_t parameters = declarator_parameters(tokens, *name);
    if (parameters >= tokens.size() || !tokens[parameters].is_punctuator("(")) {
        return false;
    }
    // The declaration ends at the first `;` outside any bracket. A definition
    // would have a body instead, which is not an explicit instantiation.
    std::size_t depth = 0;
    std::size_t end = tokens.size();
    for (std::size_t cursor = parameters; cursor < tokens.size(); ++cursor) {
        const Token& token = tokens[cursor];
        if (token.is_punctuator("(") || token.is_punctuator("[")) {
            ++depth;
        } else if (token.is_punctuator(")") || token.is_punctuator("]")) {
            if (depth == 0) {
                return false;
            }
            --depth;
        } else if (depth == 0 && token.is_punctuator("{")) {
            return false;
        } else if (depth == 0 && token.is_punctuator(";")) {
            end = cursor;
            break;
        }
    }
    if (end == tokens.size()) {
        return false;
    }
    const std::size_t start = qualified_name_start(tokens, *name);
    const std::size_t arguments = declarator_name_end(tokens, *name);
    const std::size_t past = declarator_id_end(tokens, *name);
    instantiation.function_name = declarator_name_text(tokens, *name);
    instantiation.location = stream.location_of(tokens[*name]);
    instantiation.id_expression =
        source::ByteSpan{tokens[start].span.offset, tokens[past - 1].span.end() - tokens[start].span.offset};
    instantiation.states_arguments = past > arguments && !tokens[arguments + 1].is_punctuator(">");
    if (start == *name) {
        instantiation.before_name = spelled_without_attributes(tokens, index + 1, *name);
        instantiation.after_name = spelled_without_attributes(tokens, past, end);
    }
    instantiation.insertion_offset = tokens[end].span.end();
    instantiation.insertion_line = tokens[end].line;
    next_index = end + 1;
    return true;
}

// Specification clauses on a function declarator are part of the language
// (GRAMMAR.md 6) but are not verified by this implementation. They are
// diagnosed rather than erased, because silently dropping a contract would
// turn a specification into nothing at all.
//
// A clause stands only where the declarator's ordinary suffix ends, so only
// that one position is examined.
bool has_specification_clause(const std::vector<Token>& tokens, std::size_t name_index, std::size_t& clause_index) {
    const std::size_t open = declarator_parameters(tokens, name_index);
    if (open >= tokens.size() || !tokens[open].is_punctuator("(")) {
        return false;
    }
    const std::size_t close = matching_parenthesis(tokens, open);
    if (close >= tokens.size()) {
        return false;
    }

    const std::size_t cursor = skip_ordinary_declarator_suffix(tokens, close + 1);
    if (cursor + 1 < tokens.size() && is_specification_clause(tokens[cursor]) &&
        tokens[cursor + 1].is_punctuator("(")) {
        clause_index = cursor;
        return true;
    }
    return false;
}

// Reads the function clauses starting at `cursor` into
// `clauses`, exactly as GRAMMAR.md 6 orders them, stopping at the first token
// that is not a recognized clause keyword. Shared between `try_verified` and
// the Edit-mode-only formatter layout path below for a `pure` function with
// clauses this implementation does not check (`has_specification_clause`):
// both need the identical clause grammar, just gated by a different
// acceptance rule afterward.
std::optional<std::size_t> scan_function_clauses(const TokenStream& stream, std::size_t cursor,
                                                 diagnostics::Engine& engine, std::vector<Clause>& clauses) {
    const std::vector<Token>& tokens = stream.tokens();
    while (cursor < tokens.size()) {
        const auto kind =
            tokens[cursor].is_identifier("invariant") ? ClauseKind::Invariant : clause_kind(tokens[cursor]);
        if (!kind.has_value()) {
            break;
        }
        if (cursor + 1 >= tokens.size() || !tokens[cursor + 1].is_punctuator("(")) {
            report(engine, stream, tokens[cursor], diagnostics::Category::CpplSyntax,
                   "'" + std::string(tokens[cursor].text) +
                       "' must be followed by a parenthesized specification expression");
            return std::nullopt;
        }
        const std::size_t clause_close = matching_parenthesis(tokens, cursor + 1);
        if (clause_close >= tokens.size()) {
            report(engine, stream, tokens[cursor + 1], diagnostics::Category::CpplSyntax,
                   "unterminated specification expression");
            return std::nullopt;
        }

        Clause clause;
        clause.kind = *kind;
        clause.keyword = tokens[cursor].span;
        clause.location = stream.location_of(tokens[cursor]);
        clause.expression = source::ByteSpan{tokens[cursor + 1].span.end(),
                                             tokens[clause_close].span.offset - tokens[cursor + 1].span.end()};
        if (clause_close == cursor + 2) {
            report(engine, stream, tokens[cursor], diagnostics::Category::CpplSyntax,
                   "'" + std::string(tokens[cursor].text) + "' requires an expression");
            return std::nullopt;
        }
        clauses.push_back(clause);
        // A lexicographic list is one measure per component (SPEC.md
        // TERMINATION-004); each component must be an expression.
        if (*kind == ClauseKind::Decreases &&
            std::ranges::any_of(measure_components(stream, clause),
                                [](const MeasureComponent& component) { return component.expression.length == 0; })) {
            report(engine, stream, tokens[cursor], diagnostics::Category::CpplSyntax,
                   "each component of a 'decreases' list is an expression",
                   "a lexicographic measure separates its components with ','");
            return std::nullopt;
        }
        if (*kind == ClauseKind::Proves) {
            report(engine, stream, tokens[cursor], diagnostics::Category::CpplSyntax,
                   "a runtime function postcondition uses 'ensures', never 'proves'");
            return std::nullopt;
        }
        cursor = clause_close + 1;
    }
    return cursor;
}

// Whether a C++L declaration keyword stands between the declaration's first
// token and its declarator name. Each of those has its own branch above that
// reads the declaration properly, so the layout-only fallback must leave them
// alone rather than file a second, overlapping region for the same text.
// A `law`/`proof`/`trusted` declaration reaches the fallback whenever its own
// branch declined it -- a non-exhaustive `cases`, say -- and its `proves`
// clause is a proposition, not a function postcondition. Reporting on one
// would replace that branch's real diagnostic with a misleading "a runtime
// function postcondition uses 'ensures', never 'proves'".
bool has_cppl_keyword(const std::vector<Token>& tokens, std::size_t index, std::size_t name_index) {
    for (std::size_t cursor = index; cursor < name_index && cursor < tokens.size(); ++cursor) {
        if (is_specifier(tokens, cursor, "verified") || is_specifier(tokens, cursor, "pure") ||
            is_specifier(tokens, cursor, "law") || is_specifier(tokens, cursor, "proof") ||
            is_specifier(tokens, cursor, "trusted")) {
            return true;
        }
    }
    return false;
}

// Records a clause-bearing function declaration for layout alone, where the
// declaration is not one this implementation checks: a `pure` function, or a
// function led by any other specifier (`inline`, `static`, `constexpr`, or a
// macro that expands to one). See `Syntax::unchecked_clauses`.
//
// `keyword_index` is the declaration's own first token, which is what the
// formatter indents the clause block against; `name_index` is the declarator
// name. Returns false when no clause survives the scan, leaving the caller to
// treat the declaration as ordinary C++.
bool record_unchecked_clauses(const TokenStream& stream, std::size_t keyword_index, std::size_t name_index,
                              diagnostics::Engine& engine, Syntax& syntax) {
    const std::vector<Token>& tokens = stream.tokens();
    const std::size_t open = declarator_parameters(tokens, name_index);
    const std::size_t close = matching_parenthesis(tokens, open);
    if (close >= tokens.size()) {
        return false;
    }
    const std::size_t first_clause = skip_ordinary_declarator_suffix(tokens, close + 1);
    VerifiedFunction layout;
    const std::optional<std::size_t> scanned = scan_function_clauses(stream, first_clause, engine, layout.clauses);
    if (!scanned.has_value() || layout.clauses.empty()) {
        return false;
    }
    layout.keyword = tokens[keyword_index].span;
    layout.keyword_location = stream.location_of(tokens[keyword_index]);
    layout.function_name = std::string(tokens[name_index].text);
    layout.function_location = stream.location_of(tokens[name_index]);
    layout.function_offset = tokens[name_index].span.offset;
    layout.parameters = source::ByteSpan{tokens[open].span.end(), tokens[close].span.offset - tokens[open].span.end()};
    layout.clause_region = source::ByteSpan{tokens[first_clause].span.offset,
                                            tokens[*scanned].span.offset - tokens[first_clause].span.offset};
    syntax.unchecked_clauses.push_back(std::move(layout));
    return true;
}

// Whether a token between `from` and `to` is the word `word`.
bool written_between(const std::vector<Token>& tokens, std::size_t from, std::size_t to, std::string_view word) {
    for (std::size_t cursor = from; cursor < to && cursor < tokens.size(); ++cursor) {
        if (tokens[cursor].is_identifier(word)) {
            return true;
        }
    }
    return false;
}

// Each mem-initializer is a name, possibly qualified or a template-id,
// followed by a parenthesized or braced initializer and, for a pack, `...`;
// they are separated by commas, and the body's `{` follows the last.
std::size_t mem_initializers_end(const std::vector<Token>& tokens, std::size_t from) {
    std::size_t cursor = from;
    while (cursor < tokens.size()) {
        while (cursor < tokens.size() && !tokens[cursor].is_punctuator("(") && !tokens[cursor].is_punctuator("{")) {
            cursor = tokens[cursor].is_punctuator("<") ? templates::list_end(tokens, cursor).value_or(tokens.size())
                                                       : cursor + 1;
        }
        if (cursor >= tokens.size()) {
            return tokens.size();
        }
        cursor =
            tokens[cursor].is_punctuator("(") ? matching_parenthesis(tokens, cursor) : matching_brace(tokens, cursor);
        if (cursor >= tokens.size()) {
            return tokens.size();
        }
        ++cursor;
        if (cursor < tokens.size() && tokens[cursor].is_punctuator("...")) {
            ++cursor;
        }
        if (cursor < tokens.size() && tokens[cursor].is_punctuator("{")) {
            return cursor;
        }
        if (cursor >= tokens.size() || !tokens[cursor].is_punctuator(",")) {
            return tokens.size();
        }
        ++cursor;
    }
    return tokens.size();
}

std::size_t handlers_end(const std::vector<Token>& tokens, std::size_t keyword) {
    const auto block_end = [&](std::size_t open) {
        return open < tokens.size() && tokens[open].is_punctuator("{") ? matching_brace(tokens, open) : tokens.size();
    };
    // A constructor's mem-initializers stand between the `try` and its block.
    const bool initializes = keyword + 1 < tokens.size() && tokens[keyword + 1].is_punctuator(":");
    std::size_t close = block_end(initializes ? mem_initializers_end(tokens, keyword + 2) : keyword + 1);
    if (close + 1 >= tokens.size() || !tokens[close + 1].is_identifier("catch")) {
        return tokens.size();
    }
    while (close + 2 < tokens.size() && tokens[close + 1].is_identifier("catch") &&
           tokens[close + 2].is_punctuator("(")) {
        close = block_end(matching_parenthesis(tokens, close + 2) + 1);
    }
    return close;
}

// The ordinary decl-specifiers written between the C++L modifiers and the
// declarator name: `verified static unsigned f()`, or `verified unsigned static
// f()`. C++ admits them in any order among the type specifiers, so they do not
// decide whether the word before them is a specifier (SPEC.md WORD-015), and
// they belong to the declaration rather than to its return type: `result` is an
// `unsigned` either way. `const` and `volatile` qualify the type and stay in it.
//
// A C++L modifier after one of them is out of place. `verified pure` states
// both together, the one directly after the other (GRAMMAR.md 6, 7), and an
// unsafe function is never verified (SPEC.md UNSAFE-002). Nothing is returned
// when such a modifier has been reported.
std::optional<std::vector<source::ByteSpan>> declaration_specifiers_among(const TokenStream& stream, std::size_t from,
                                                                          std::size_t name,
                                                                          diagnostics::Engine& engine) {
    static constexpr auto kDeclarationSpecifiers =
        std::to_array<std::string_view>({"static", "extern", "inline", "constexpr", "consteval", "constinit", "virtual",
                                         "friend", "mutable", "thread_local", "typedef", "register"});
    const std::vector<Token>& tokens = stream.tokens();
    std::vector<source::ByteSpan> found;
    std::size_t nesting = 0;
    for (std::size_t cursor = from; cursor < name && cursor < tokens.size(); ++cursor) {
        const Token& token = tokens[cursor];
        if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("<")) {
            ++nesting;
            continue;
        }
        if (token.is_punctuator(")") || token.is_punctuator("]") || token.is_punctuator(">")) {
            nesting = nesting > 0 ? nesting - 1 : 0;
            continue;
        }
        if (token.is_punctuator(">>")) {
            nesting = nesting > 2 ? nesting - 2 : 0;
            continue;
        }
        if (nesting != 0) {
            continue;
        }
        if (is_specifier(tokens, cursor, "pure") && specifier_introduces_declaration(tokens, cursor)) {
            report(engine, stream, token, diagnostics::Category::CpplSyntax, "'pure' must follow 'verified' directly",
                   "a verified pure function is written 'verified pure' after the ordinary prefix specifiers and "
                   "before the return type, as in 'static verified pure unsigned f(...)' (GRAMMAR.md 6, 7)");
            return std::nullopt;
        }
        if (is_specifier(tokens, cursor, "unsafe") && specifier_introduces_declaration(tokens, cursor)) {
            report(engine, stream, token, diagnostics::Category::CpplSyntax,
                   "'unsafe' cannot be combined with 'verified'",
                   "an unsafe function is not verified: it marks a boundary whose safety is not established, so it "
                   "cannot also claim what 'verified' asks to be checked (SPEC.md UNSAFE-002)");
            return std::nullopt;
        }
        if (is_one_of(token, kDeclarationSpecifiers)) {
            found.push_back(token.span);
        }
    }
    return found;
}

// The parameters written between `from` and `to` whose types hold a
// placeholder, `auto x` or `const C auto&... xs`, each of which makes the
// function a template with a type parameter of its own (C++ [dcl.fct]). The
// word stands among the parameter's decl-specifiers: one inside brackets or a
// default argument belongs to something else, and one introducing a trailing
// return type, `auto (*f)(int) -> int`, is no placeholder (C++
// [dcl.spec.auto]).
//
// The analysis text names the type parameter, and its type-constraint with it,
// before the parameter list. A constraint that names a parameter written before
// it would mean something else there, so it is marked as one to state after the
// list, where every parameter is declared.
std::vector<PlaceholderType> placeholder_types(const std::vector<Token>& tokens, std::size_t from, std::size_t to) {
    const auto qualifies = [&](std::size_t index) {
        return tokens[index].is_identifier("const") || tokens[index].is_identifier("volatile");
    };
    std::vector<PlaceholderType> found;
    // Whatever stands where a parameter's name ends, earlier in the list.
    std::vector<std::string_view> named;
    std::size_t begin = from;
    std::optional<std::size_t> placeholder;
    const auto finish = [&](std::size_t end) {
        if (placeholder.has_value()) {
            PlaceholderType type;
            std::size_t constraint = begin;
            while (constraint < *placeholder && (qualifies(constraint) || tokens[constraint].is_identifier("this") ||
                                                 tokens[constraint].is_punctuator("["))) {
                constraint = tokens[constraint].is_punctuator("[")
                                 ? templates::bracket_end(tokens, constraint).value_or(*placeholder)
                                 : constraint + 1;
            }
            for (std::size_t index = constraint; index < *placeholder; ++index) {
                type.names_parameter =
                    type.names_parameter || (tokens[index].kind == TokenKind::Identifier &&
                                             std::ranges::find(named, tokens[index].text) != named.end() &&
                                             !tokens[index - 1].is_punctuator("::"));
            }
            type.span = source::ByteSpan{tokens[constraint].span.offset,
                                         tokens[*placeholder].span.end() - tokens[constraint].span.offset};
            if (constraint < *placeholder) {
                type.constraint = source::ByteSpan{tokens[constraint].span.offset, tokens[*placeholder - 1].span.end() -
                                                                                       tokens[constraint].span.offset};
            }
            for (std::size_t index = *placeholder + 1;
                 index < end && (tokens[index].kind != TokenKind::Identifier || qualifies(index)); ++index) {
                type.pack = type.pack || tokens[index].is_punctuator("...");
            }
            found.push_back(type);
        }
        for (std::size_t index = begin; index < end; ++index) {
            if (tokens[index].kind == TokenKind::Identifier && !is_type_keyword(tokens[index]) &&
                (tokens[index + 1].is_punctuator(",") || tokens[index + 1].is_punctuator(")") ||
                 tokens[index + 1].is_punctuator("=") || tokens[index + 1].is_punctuator("["))) {
                named.push_back(tokens[index].text);
            }
        }
        begin = end + 1;
        placeholder.reset();
    };
    std::size_t angles = 0;
    bool specifiers = true; // whether a placeholder may still stand here
    for (std::size_t index = from; index < to; ++index) {
        const Token& token = tokens[index];
        if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{")) {
            index = templates::bracket_end(tokens, index).value_or(to) - 1;
        } else if (token.is_punctuator("<")) {
            ++angles;
        } else if (token.is_punctuator(">")) {
            angles = angles > 0 ? angles - 1 : 0;
        } else if (token.is_punctuator(">>")) {
            angles = angles > 2 ? angles - 2 : 0;
        } else if (angles != 0) {
            continue;
        } else if (token.is_punctuator(",")) {
            finish(index);
            specifiers = true;
        } else if (token.is_punctuator("=")) {
            specifiers = false;
        } else if (token.is_punctuator("->")) {
            specifiers = false;
            placeholder.reset();
        } else if (specifiers && token.is_identifier("auto")) {
            placeholder = index;
        }
    }
    finish(to);
    return found;
}

// The trailing return type written after the `->` that follows the parameter
// list and its qualifiers, `auto f() const -> unsigned`, among the tokens from
// `from` to `end`, where the declarator's suffix ends; nothing when none is
// written. A `->` inside parentheses, as of `noexcept(...)`, is not it, and a
// virt-specifier after the type, `override` or `final`, is no part of it.
std::optional<source::ByteSpan> trailing_return_type(const std::vector<Token>& tokens, std::size_t from,
                                                     std::size_t end) {
    std::size_t arrow = end;
    for (std::size_t cursor = from; cursor < end && cursor < tokens.size(); ++cursor) {
        if (tokens[cursor].is_punctuator("(")) {
            cursor = matching_parenthesis(tokens, cursor);
        } else if (tokens[cursor].is_identifier("requires") && templates::constraint_end(tokens, cursor)) {
            // SPEC: TEMPLATE-002. In a compound requirement the arrow
            // constrains an expression inside the trailing requires-clause.
            return std::nullopt;
        } else if (tokens[cursor].is_punctuator("->")) {
            arrow = cursor;
            break;
        }
    }
    std::size_t last = end;
    // A trailing requires-clause follows the type, and is no part of it either.
    for (std::size_t cursor = arrow + 1; cursor < end && cursor < tokens.size(); ++cursor) {
        if (tokens[cursor].is_punctuator("(")) {
            cursor = matching_parenthesis(tokens, cursor);
        } else if (tokens[cursor].is_identifier("requires") && templates::constraint_end(tokens, cursor).has_value()) {
            last = cursor;
            break;
        }
    }
    while (last > arrow + 1 &&
           (tokens[last - 1].is_identifier("override") || tokens[last - 1].is_identifier("final"))) {
        --last;
    }
    if (arrow >= end || last <= arrow + 1) {
        return std::nullopt;
    }
    return source::ByteSpan{tokens[arrow + 1].span.offset, tokens[last - 1].span.end() - tokens[arrow + 1].span.offset};
}

} // namespace detail::recognizer

} // namespace cppl::frontend
