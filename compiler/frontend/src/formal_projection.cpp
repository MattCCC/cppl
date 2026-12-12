#include "formal_projection.hpp"

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend::detail {

std::string quote_path(std::string_view path) {
    std::string quoted = "\"";
    for (char character : path) {
        if (character == '\\' || character == '"') {
            quoted.push_back('\\');
        }
        quoted.push_back(character);
    }
    quoted.push_back('"');
    return quoted;
}

// Inserted text changes physical line numbering, so each insertion states the
// line it stands for and restores the numbering after itself. Diagnostics from
// inside a specification function then point at the law that produced it.
std::string line_directive(std::uint32_t line, std::string_view file) {
    if (file.empty() || line == 0) {
        return {};
    }
    return "#line " + std::to_string(line) + " " + quote_path(file) + "\n";
}

struct EqualitySyntax {
    source::ByteSpan type;
    source::ByteSpan arguments;
    source::SourceLocation arguments_location;
};

// Delimit only the formal wrapper. In particular the arguments are copied as
// one C++ argument list: templates, commas, lookup and conversions belong to
// Clang. Ordinary expressions that are not this complete form are untouched.
std::optional<EqualitySyntax> equality_syntax(const TokenStream& stream, source::ByteSpan expression) {
    const auto& tokens = stream.tokens();
    std::size_t begin = static_cast<std::size_t>(
        std::lower_bound(tokens.begin(), tokens.end(), expression.offset,
                         [](const Token& token, std::size_t offset) { return token.span.offset < offset; }) -
        tokens.begin());
    std::size_t end = begin;
    while (end < tokens.size() && tokens[end].span.end() <= expression.end() &&
           tokens[end].kind != TokenKind::EndOfFile)
        ++end;
    const auto matching = [&](std::size_t from, std::string_view open, std::string_view close) {
        unsigned depth = 0;
        for (std::size_t i = from; i < end; ++i) {
            if (tokens[i].text == open)
                ++depth;
            if (tokens[i].text == close && --depth == 0)
                return i;
        }
        return end;
    };
    while (begin < end && tokens[begin].text == "(" && matching(begin, "(", ")") == end - 1) {
        ++begin;
        --end;
    }
    if (end - begin < 6 || tokens[begin].text != "Eq" || tokens[begin + 1].text != "<")
        return std::nullopt;
    unsigned angles = 1;
    std::size_t close = begin + 2;
    for (; close < end; ++close) {
        const auto token = tokens[close].text;
        if (token == "(" || token == "[") {
            close = matching(close, token, token == "(" ? ")" : "]");
            if (close == end)
                return std::nullopt;
        } else if (token == "<") {
            ++angles;
        } else if (token == ">" || token == ">>") {
            const unsigned count = token == ">>" ? 2 : 1;
            if (count > angles)
                return std::nullopt;
            if (angles <= count)
                break;
            angles -= count;
        }
    }
    if (close + 1 >= end || tokens[close + 1].text != "(" || matching(close + 1, "(", ")") != end - 1)
        return std::nullopt;
    // The final '>' can be the second character of a C++ '>>' token.
    const std::size_t type_end = tokens[close].span.offset + (tokens[close].text == ">>" && angles == 2 ? 1 : 0);
    auto location = stream.location_of(tokens[close + 1]);
    ++location.column;
    return EqualitySyntax{{tokens[begin + 2].span.offset, type_end - tokens[begin + 2].span.offset},
                          {tokens[close + 1].span.end(), tokens[end - 1].span.offset - tokens[close + 1].span.end()},
                          std::move(location)};
}

bool contains_formal_equality(const TokenStream& stream, source::ByteSpan expression) {
    const auto& tokens = stream.tokens();
    const auto start =
        std::lower_bound(tokens.begin(), tokens.end(), expression.offset,
                         [](const Token& token, std::size_t offset) { return token.span.offset < offset; });
    for (std::size_t index = static_cast<std::size_t>(start - tokens.begin());
         index + 1 < tokens.size() && tokens[index].span.offset < expression.end(); ++index) {
        if (tokens[index + 1].span.end() <= expression.end() && tokens[index].text == "Eq" &&
            tokens[index + 1].text == "<")
            return true;
    }
    return false;
}

namespace {

using Kind = source::ProjectionKind;

std::pair<std::size_t, std::size_t> token_range(const TokenStream& stream, source::ByteSpan expression) {
    const auto& tokens = stream.tokens();
    auto first = std::lower_bound(tokens.begin(), tokens.end(), expression.offset,
                                  [](const Token& token, std::size_t offset) { return token.span.offset < offset; });
    auto last = first;
    while (last != tokens.end() && last->kind != TokenKind::EndOfFile && last->span.end() <= expression.end())
        ++last;
    return {static_cast<std::size_t>(first - tokens.begin()), static_cast<std::size_t>(last - tokens.begin())};
}

std::size_t matching(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    const auto open = tokens[begin].text;
    using namespace std::string_view_literals;
    const std::string_view close = open == "(" ? ")"sv : open == "{" ? "}"sv : "]"sv;
    unsigned depth = 0;
    for (std::size_t index = begin; index < end; ++index) {
        if (tokens[index].text == open)
            ++depth;
        if (tokens[index].text == close && --depth == 0)
            return index;
    }
    return end;
}

// A quantifier word is formal only in the complete form the grammar states:
// `forall (parameters) { proposition }` (GRAMMAR.md 28). Anything else spelled
// `forall` or `exists` is an ordinary C++ identifier and stays Clang's, so a
// program that already uses those names keeps its own meaning (SPEC.md 3.1).
// Returns the index one past the closing brace, or `begin` for any other
// tokens, which a complete form can never occupy.
std::size_t quantifier_form(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    if (begin >= end || !(tokens[begin].is_identifier("forall") || tokens[begin].is_identifier("exists")))
        return begin;
    if (begin + 1 >= end || tokens[begin + 1].text != "(")
        return begin;
    const std::size_t parameters = matching(tokens, begin + 1, end);
    if (parameters + 1 >= end || tokens[parameters + 1].text != "{")
        return begin;
    const std::size_t body = matching(tokens, parameters + 1, end);
    return body == end ? begin : body + 1;
}

// A memory capability word is a built-in specification proposition only in the
// complete call form `readable(p)` / `readable(p, n)` (SPEC.md 12.10). Anything
// else spelled `readable` or `writable` is an ordinary C++ identifier and stays
// Clang's, so a program that already uses those names keeps its meaning
// (SPEC.md 3.1). Returns the index one past the closing parenthesis, or `begin`
// for any other tokens.
std::size_t capability_form(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    if (begin >= end || !(tokens[begin].is_identifier("readable") || tokens[begin].is_identifier("writable")))
        return begin;
    if (begin + 1 >= end || tokens[begin + 1].text != "(")
        return begin;
    const std::size_t arguments = matching(tokens, begin + 1, end);
    return arguments == end ? begin : arguments + 1;
}

// The one comma separating a sized capability's operands, if any. Nested
// brackets stay opaque: `readable(a, f(x, y))` states one extent.
std::size_t capability_comma(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    for (std::size_t index = begin; index < end; ++index) {
        const auto token = tokens[index].text;
        if (token == "(" || token == "{" || token == "[") {
            index = matching(tokens, index, end);
            if (index == end)
                return end;
        } else if (token == ",") {
            return index;
        }
    }
    return end;
}

source::ByteSpan span_of(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    if (begin == end)
        return {tokens[begin].span.offset, 0};
    return {tokens[begin].span.offset, tokens[end - 1].span.end() - tokens[begin].span.offset};
}

std::string copied(const TokenStream& stream, source::ByteSpan expression) {
    const auto [begin, end] = token_range(stream, expression);
    if (begin == end)
        return {};
    const auto location = stream.location_of(stream.tokens()[begin]);
    return "\n" + line_directive(location.line, location.file) + std::string(location.column - 1, ' ') +
           std::string(stream.spelling(span_of(stream.tokens(), begin, end))) + "\n";
}

// Parentheses that wrap the whole proposition say nothing about its form.
void strip_parentheses(const std::vector<Token>& tokens, std::size_t& begin, std::size_t& end) {
    while (begin < end && tokens[begin].text == "(" && matching(tokens, begin, end) == end - 1) {
        ++begin;
        --end;
    }
}

// The pointer `p` of a null test written `p == nullptr` (`equal`) or
// `p != nullptr`, with `nullptr` on either side.
std::optional<std::string_view> null_tested(const std::vector<Token>& tokens, std::size_t begin, std::size_t end,
                                            bool equal) {
    strip_parentheses(tokens, begin, end);
    if (end - begin != 3 || tokens[begin + 1].text != (equal ? "==" : "!=")) {
        return std::nullopt;
    }
    const Token& first = tokens[begin];
    const Token& last = tokens[begin + 2];
    if (first.is(TokenKind::Identifier) && first.text != "nullptr" && last.text == "nullptr") {
        return first.text;
    }
    if (last.is(TokenKind::Identifier) && last.text != "nullptr" && first.text == "nullptr") {
        return last.text;
    }
    return std::nullopt;
}

// The pointer a one-object capability names, `writable(p)`.
std::optional<std::string_view> capability_pointer(const std::vector<Token>& tokens, std::size_t begin,
                                                   std::size_t end) {
    strip_parentheses(tokens, begin, end);
    if (end - begin != 4 || capability_form(tokens, begin, end) != end ||
        !tokens[begin + 2].is(TokenKind::Identifier)) {
        return std::nullopt;
    }
    return tokens[begin + 2].text;
}

// Whether the tokens are one C++ pointer member access and nothing else: an
// operand, its postfix operators, at least one of them `->` naming a member,
// and only prefix operators before it (`p->m`, `!p->ready`, `p->f(x)[i]`). A
// specification parenthesizes member access exactly this way to keep its C++
// meaning (GRAMMAR.md 29, SPEC.md FORALL-002); any other parenthesized
// proposition is read by the specification grammar, its top-level `->` an
// implication, since `&&` binds tighter than `->` and a conjunction of
// implications is written with them parenthesized (GRAMMAR.md 33).
bool member_access(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    std::size_t at = begin;
    while (at < end &&
           (tokens[at].is_punctuator("!") || tokens[at].is_punctuator("*") || tokens[at].is_punctuator("&") ||
            tokens[at].is_punctuator("-") || tokens[at].is_punctuator("+") || tokens[at].is_punctuator("~") ||
            tokens[at].is_punctuator("++") || tokens[at].is_punctuator("--"))) {
        ++at;
    }
    // The operand: a name, possibly qualified, `this`, or a parenthesized one.
    if (at < end && tokens[at].text == "(") {
        at = matching(tokens, at, end);
        if (at == end) {
            return false;
        }
        ++at;
    } else if (at < end && tokens[at].is(TokenKind::Identifier)) {
        ++at;
        while (at + 1 < end && tokens[at].is_punctuator("::") && tokens[at + 1].is(TokenKind::Identifier)) {
            at += 2;
        }
    } else {
        return false;
    }
    bool arrow = false;
    while (at < end) {
        const Token& token = tokens[at];
        if (token.is_punctuator("->") || token.is_punctuator(".")) {
            std::size_t member = at + 1;
            if (member < end && (tokens[member].is_identifier("template") || tokens[member].is_punctuator("~"))) {
                ++member;
            }
            if (member >= end || !tokens[member].is(TokenKind::Identifier)) {
                return false;
            }
            arrow = arrow || token.is_punctuator("->");
            at = member + 1;
        } else if (token.text == "(" || token.text == "[") {
            at = matching(tokens, at, end);
            if (at == end) {
                return false;
            }
            ++at;
        } else if (token.is_punctuator("++") || token.is_punctuator("--")) {
            ++at;
        } else {
            return false;
        }
    }
    return arrow;
}

// A parenthesized pointer member access, which keeps its C++ meaning wherever a
// proposition stands (GRAMMAR.md 29).
bool parenthesized_member_access(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    std::size_t inner_begin = begin;
    std::size_t inner_end = end;
    strip_parentheses(tokens, inner_begin, inner_end);
    return inner_begin != begin && member_access(tokens, inner_begin, inner_end);
}

// Implication is looser than every ordinary C++ operator (GRAMMAR.md 33), so
// only an `->` outside all brackets is one. Parenthesized C++ expressions,
// argument lists and quantifier bodies stay opaque here; Clang alone parses
// the C++ leaves, and a member access written inside them keeps its C++
// meaning. Returns `end` when the proposition states no implication, or
// `unbalanced` when the delimiters do not nest.
constexpr std::size_t kUnbalanced = static_cast<std::size_t>(-1);

// `<->` is logical equivalence (GRAMMAR.md 30). C++ has no such punctuator, so
// it reaches here as a `<` the `->` follows with nothing in between.
bool is_equivalence(const std::vector<Token>& tokens, std::size_t begin, std::size_t index) {
    return index > begin && tokens[index - 1].text == "<" && tokens[index - 1].span.end() == tokens[index].span.offset;
}

std::size_t implication_operator(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    for (std::size_t index = begin; index < end; ++index) {
        const auto token = tokens[index].text;
        if (token == "(" || token == "{" || token == "[") {
            index = matching(tokens, index, end);
            if (index == end)
                return kUnbalanced;
        } else if (token == "->") {
            return index;
        }
    }
    return end;
}

// Equivalence associates to the left; implication associates to the right.
// Bracketed C++ expressions remain opaque and are always resolved by Clang.
std::size_t connective_operator(const std::vector<Token>& tokens, std::size_t begin, std::size_t end, Kind kind) {
    std::size_t found = end;
    for (std::size_t index = begin; index < end; ++index) {
        const auto token = tokens[index].text;
        if (token == "(" || token == "{" || token == "[") {
            index = matching(tokens, index, end);
            if (index == end)
                return kUnbalanced;
        } else if ((kind == Kind::Equivalence && token == "->" && is_equivalence(tokens, begin, index)) ||
                   (kind == Kind::Disjunction && token == "||") || (kind == Kind::Conjunction && token == "&&")) {
            found = index;
        }
    }
    return found;
}

FormulaProjection formula(const TokenStream& stream, source::ByteSpan expression, unsigned depth) {
    if (depth > 128)
        return {{}, {}, "proposition nesting exceeds the supported limit"};
    const auto& tokens = stream.tokens();
    auto [begin, end] = token_range(stream, expression);
    if (parenthesized_member_access(tokens, begin, end))
        return {{Kind::Expression, {}}, copied(stream, expression), {}};
    strip_parentheses(tokens, begin, end);
    if (begin == end)
        return {{}, {}, "a proposition cannot be empty"};
    expression = span_of(tokens, begin, end);

    const auto is_capability = [](Kind kind) {
        return kind == Kind::Readable || kind == Kind::Writable || kind == Kind::Capabilities ||
               kind == Kind::NullableCapability;
    };
    const auto paired = [&](Kind kind, std::size_t before, std::size_t after) {
        auto left = formula(stream, span_of(tokens, begin, before), depth + 1);
        auto right = formula(stream, span_of(tokens, after, end), depth + 1);
        if (left.failure)
            return left;
        if (right.failure)
            return right;
        // `p == nullptr || writable(p)` and `p != nullptr -> writable(p)`
        // state one object's capability of `p` wherever `p` is not null,
        // the same name on both sides (SPEC.md VERIFIED-046). Only the
        // capability is projected: the null test is read here.
        if ((kind == Kind::Disjunction || kind == Kind::Implication) && left.shape.kind == Kind::Expression &&
            (right.shape.kind == Kind::Readable || right.shape.kind == Kind::Writable)) {
            const auto tested = null_tested(tokens, begin, before, kind == Kind::Disjunction);
            const auto named = capability_pointer(tokens, after, end);
            if (tested && named && *tested == *named) {
                return FormulaProjection{{Kind::NullableCapability, {right.shape}}, right.expression, {}};
            }
        }
        // A conjunction of capabilities is itself a capability statement, not a
        // proposition: a contract states one `expects` clause, so several
        // capabilities necessarily arrive joined by `&&`. Mixing a capability
        // with an ordinary predicate is refused, because the two belong to
        // different channels and only one of them reaches the kernel.
        if (is_capability(left.shape.kind) || is_capability(right.shape.kind)) {
            if (kind != Kind::Conjunction) {
                return FormulaProjection{{}, {}, "a memory capability combines only with '&&'"};
            }
            // A capability conjoined with an ordinary predicate is an ordinary
            // conjunction whose capability operands the contract reads apart:
            // the capabilities leave on their own channel and the predicates
            // stay preconditions (SPEC.md STDMODEL-016). Anywhere else a
            // capability is refused where the proposition is read.
            if (!is_capability(left.shape.kind) || !is_capability(right.shape.kind)) {
                return FormulaProjection{{Kind::Conjunction, {left.shape, right.shape}},
                                         "[=]() { (" + left.expression + "); (" + right.expression + "); }",
                                         {}};
            }
            return FormulaProjection{{Kind::Capabilities, {left.shape, right.shape}},
                                     "[=]() { (" + left.expression + "); (" + right.expression + "); }",
                                     {}};
        }
        return FormulaProjection{
            {kind, {left.shape, right.shape}}, "[=]() { (" + left.expression + "); (" + right.expression + "); }", {}};
    };

    const std::size_t equivalence = connective_operator(tokens, begin, end, Kind::Equivalence);
    if (equivalence == kUnbalanced)
        return {{}, {}, "unbalanced proposition delimiters"};
    if (equivalence != end)
        return paired(Kind::Equivalence, equivalence - 1, equivalence + 1);

    // Implication is right associative, so the first operator carries the rest.
    const std::size_t arrow = implication_operator(tokens, begin, end);
    if (arrow == kUnbalanced)
        return {{}, {}, "unbalanced proposition delimiters"};
    if (arrow != end)
        return paired(Kind::Implication, arrow, arrow + 1);

    if (quantifier_form(tokens, begin, end) == end) {
        const bool existential = tokens[begin].is_identifier("exists");
        const auto close = matching(tokens, begin + 1, end);
        if (close == begin + 2)
            return {
                {}, {}, existential ? "exists requires at least one binder" : "forall requires at least one binder"};
        auto body = formula(stream, span_of(tokens, close + 2, end - 1), depth + 1);
        if (body.failure)
            return body;
        return {{existential ? Kind::Existential : Kind::Universal, {body.shape}},
                "[=](" + copied(stream, span_of(tokens, begin + 2, close)) + ") { return (" + body.expression + "); }",
                {}};
    }

    // A capability states storage permission, not a value, so it is recognized
    // before the ordinary C++ leaf case: `readable(p)` has no meaning as a C++
    // call and must never be projected as one.
    if (capability_form(tokens, begin, end) == end) {
        const Kind kind = tokens[begin].is_identifier("readable") ? Kind::Readable : Kind::Writable;
        const std::size_t close = end - 1;
        const std::size_t first = begin + 2;
        if (first == close)
            return {{}, {}, "a memory capability requires a pointer operand"};
        const std::size_t comma = capability_comma(tokens, first, close);
        // This implementation names the capability's place by the pointer that
        // designates it, `readable(p)`, while RFC 0014 §12 writes the same
        // capability as `readable(*p)`. The two spellings are otherwise
        // identical, so a `*` here is refused by name: left alone it projects
        // as a dereference, and the later failure reports that a capability
        // spelled exactly as the author intended established nothing.
        if (tokens[first].text == "*") {
            return {
                {},
                {},
                "a memory capability names the pointer whose storage it describes, not a dereference of it: write '" +
                    std::string(tokens[begin].text) + "(" +
                    std::string(stream.spelling(span_of(tokens, first + 1, comma == close ? close : comma))) + ")'"};
        }
        // The operands are copied into a lambda that is declared and never
        // called, so Clang resolves the pointer and the extent exactly as
        // written while nothing reaches the runtime. `p` is passed, never `*p`:
        // the capability is what makes the dereference legal, so projecting it
        // as a dereference would presuppose what it establishes.
        const std::string pointer = copied(stream, span_of(tokens, first, comma == close ? close : comma));
        std::string operands = "auto&& cppl_place" + std::string(comma == close ? "" : ", auto&& cppl_extent");
        std::string arguments = pointer;
        if (comma != close)
            arguments += ", " + copied(stream, span_of(tokens, comma + 1, close));
        return {{kind, {}}, "([](" + operands + ") {})(" + arguments + ")", {}};
    }

    if (const auto eq = equality_syntax(stream, expression); eq && !contains_formal_equality(stream, eq->arguments)) {
        const auto type = std::string(stream.spelling(eq->type));
        return {{Kind::Equality, {}},
                "([](" + type + " const&, " + type + " const&) {})(" + copied(stream, eq->arguments) + ")",
                {}};
    }
    if (contains_formal_syntax(stream, expression)) {
        // `||` is looser than `&&` (GRAMMAR.md 33), so when both stand at this
        // level the disjunction is the outer one.
        for (const Kind kind : {Kind::Disjunction, Kind::Conjunction}) {
            const std::size_t at = connective_operator(tokens, begin, end, kind);
            if (at != end && at != kUnbalanced)
                return paired(kind, at, at + 1);
        }
        return {{}, {}, "nested or malformed formal syntax is not supported in this proposition"};
    }
    return {{Kind::Expression, {}}, copied(stream, expression), {}};
}

} // namespace

// Whether the expression states anything C++ alone cannot: a complete
// quantifier form, the formal equality form, or an implication at the
// proposition's own level. Everything else is C++ and is left to Clang, so a
// program that spells an ordinary function `forall` or dereferences through
// `->` inside an expression keeps its own meaning (SPEC.md 3.1).
namespace {

bool formal_at(const TokenStream& stream, source::ByteSpan expression, unsigned depth) {
    // Nested past the depth a proposition is read to, the form is taken to be
    // formal, so the reading refuses it rather than leaving it to Clang unread.
    if (depth > 128)
        return true;
    const auto& tokens = stream.tokens();
    auto [begin, end] = token_range(stream, expression);
    strip_parentheses(tokens, begin, end);
    if (implication_operator(tokens, begin, end) < end)
        return true;
    for (std::size_t index = begin; index < end; ++index) {
        if (quantifier_form(tokens, index, end) != index)
            return true;
        if (capability_form(tokens, index, end) != index)
            return true;
        if (tokens[index].is_identifier("Eq") && index + 1 < end && tokens[index + 1].text == "<")
            return true;
    }
    // An operand of the proposition's own `&&` or `||` that is a parenthesized
    // proposition states formal syntax where its contents do: `(a -> b) && (c
    // -> d)` is a conjunction of implications (GRAMMAR.md 33). Reading the form
    // keeps a parenthesized member access the C++ it is (GRAMMAR.md 29).
    std::size_t operand = begin;
    for (std::size_t index = begin; index <= end; ++index) {
        const bool last = index == end;
        if (!last && (tokens[index].text == "(" || tokens[index].text == "{" || tokens[index].text == "[")) {
            index = matching(tokens, index, end);
            if (index == end)
                return false;
            continue;
        }
        if (!last && tokens[index].text != "&&" && tokens[index].text != "||")
            continue;
        if (operand < index && tokens[operand].text == "(" && matching(tokens, operand, index) == index - 1 &&
            (operand != begin || index != end) && formal_at(stream, span_of(tokens, operand, index), depth + 1))
            return true;
        operand = index + 1;
    }
    return false;
}

} // namespace

bool contains_formal_syntax(const TokenStream& stream, source::ByteSpan expression) {
    return formal_at(stream, expression, 0);
}

FormulaProjection project_formula(const TokenStream& stream, source::ByteSpan expression) {
    return formula(stream, expression, 0);
}

} // namespace cppl::frontend::detail
