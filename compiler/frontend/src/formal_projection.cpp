#include "formal_projection.hpp"

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"

#include <algorithm>
#include <array>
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

// The resource specification intrinsics of the memory safety profile and their
// arities (SPEC.md MEM-024, MEM-025).
struct Intrinsic {
    std::string_view name;
    std::size_t arity;
    Kind kind;
};

constexpr std::array<Intrinsic, 5> kIntrinsics{{{"owns", 1, Kind::Owns},
                                                {"alive", 1, Kind::Alive},
                                                {"aliases", 2, Kind::Aliases},
                                                {"disjoint", 4, Kind::Disjoint},
                                                {"borrows", 2, Kind::Borrows}}};

bool is_intrinsic(Kind kind) {
    return std::ranges::any_of(kIntrinsics, [&](const Intrinsic& intrinsic) { return intrinsic.kind == kind; });
}

std::string_view intrinsic_name(Kind kind) {
    const auto* found =
        std::ranges::find_if(kIntrinsics, [&](const Intrinsic& intrinsic) { return intrinsic.kind == kind; });
    return found == kIntrinsics.end() ? std::string_view{} : found->name;
}

// Whether a projected shape states an intrinsic anywhere in it.
bool states_intrinsic(const source::ProjectionShape& shape, unsigned depth = 0) {
    if (is_intrinsic(shape.kind) || depth > 128) {
        return true;
    }
    return std::ranges::any_of(
        shape.children, [&](const source::ProjectionShape& child) { return states_intrinsic(child, depth + 1); });
}

// The first intrinsic a shape states, for a diagnostic.
std::string_view first_intrinsic(const source::ProjectionShape& shape, unsigned depth = 0) {
    if (is_intrinsic(shape.kind)) {
        return intrinsic_name(shape.kind);
    }
    for (const source::ProjectionShape& child : shape.children) {
        if (depth < 128) {
            if (const std::string_view name = first_intrinsic(child, depth + 1); !name.empty()) {
                return name;
            }
        }
    }
    return {};
}

// The operands of the argument list whose parentheses stand at `open` and
// `close`, each a run of tokens between commas outside every bracket, or nothing
// when the brackets do not nest.
std::optional<std::vector<std::pair<std::size_t, std::size_t>>> operands_of(const std::vector<Token>& tokens,
                                                                            std::size_t open, std::size_t close) {
    std::vector<std::pair<std::size_t, std::size_t>> operands;
    if (open + 1 == close) {
        return operands;
    }
    std::size_t start = open + 1;
    for (std::size_t index = open + 1; index < close; ++index) {
        const auto token = tokens[index].text;
        if (token == "(" || token == "{" || token == "[") {
            index = matching(tokens, index, close);
            if (index == close) {
                return std::nullopt;
            }
        } else if (token == ",") {
            operands.emplace_back(start, index);
            start = index + 1;
        }
    }
    operands.emplace_back(start, close);
    return operands;
}

struct IntrinsicCall {
    const Intrinsic* intrinsic = nullptr;
    std::size_t close = 0; // the index of its closing parenthesis
    std::vector<std::pair<std::size_t, std::size_t>> operands;
};

// A candidate intrinsic at `at` (SPEC.md MEM-025): the bare name, neither
// qualified nor a member nor a template-id, called with the intrinsic's arity,
// its argument list closing before `end`. Every other use of the name is
// ordinary C++. The proposition being read begins at `begin`: what stands
// before it, such as the `->` of an implication, is not part of the call.
std::optional<IntrinsicCall> intrinsic_at(const std::vector<Token>& tokens, std::size_t begin, std::size_t at,
                                          std::size_t end) {
    if (at + 1 >= end || !tokens[at].is(TokenKind::Identifier) || tokens[at + 1].text != "(") {
        return std::nullopt;
    }
    const auto* found = std::ranges::find_if(
        kIntrinsics, [&](const Intrinsic& intrinsic) { return tokens[at].text == intrinsic.name; });
    if (found == kIntrinsics.end()) {
        return std::nullopt;
    }
    if (at > begin && (tokens[at - 1].is_punctuator("::") || tokens[at - 1].is_punctuator(".") ||
                       tokens[at - 1].is_punctuator("->") || tokens[at - 1].is_punctuator(".*") ||
                       tokens[at - 1].is_punctuator("->*"))) {
        return std::nullopt;
    }
    const std::size_t close = matching(tokens, at + 1, end);
    if (close == end) {
        return std::nullopt;
    }
    const auto operands = operands_of(tokens, at + 1, close);
    if (!operands.has_value() || operands->size() != found->arity) {
        return std::nullopt;
    }
    return IntrinsicCall{found, close, *operands};
}

// The first candidate intrinsic in [begin, end), at any depth, or `end`.
std::size_t nested_intrinsic(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    for (std::size_t index = begin; index < end; ++index) {
        if (intrinsic_at(tokens, begin, index, end).has_value()) {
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

FormulaProjection formula(const TokenStream& stream, source::ByteSpan expression, unsigned depth,
                          FormulaContext context) {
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

    // A resource intrinsic travels with the capabilities: it states resources,
    // not a value, and combines with them only by a top-level `&&` (SPEC.md
    // MEM-028).
    const auto is_capability = [](Kind kind) {
        return kind == Kind::Readable || kind == Kind::Writable || kind == Kind::Capabilities ||
               kind == Kind::NullableCapability || is_intrinsic(kind);
    };
    const auto connective_word = [](Kind kind) -> std::string {
        return kind == Kind::Disjunction ? "'||'" : kind == Kind::Implication ? "'->'" : "'<->'";
    };
    const auto paired = [&](Kind kind, std::size_t before, std::size_t after) {
        auto left = formula(stream, span_of(tokens, begin, before), depth + 1, context);
        auto right = formula(stream, span_of(tokens, after, end), depth + 1, context);
        if (left.failure)
            return left;
        if (right.failure)
            return right;
        // Inside the profile a resource clause stands only as a top-level
        // conjunct, except the guarded nullable capability (SPEC.md MEM-028,
        // MEM-031). Each refusal names the rule it applies.
        if (context.intrinsics && kind != Kind::Conjunction) {
            const auto tested =
                (kind == Kind::Disjunction || kind == Kind::Implication) && left.shape.kind == Kind::Expression
                    ? null_tested(tokens, begin, before, kind == Kind::Disjunction)
                    : std::nullopt;
            if (tested && is_intrinsic(right.shape.kind)) {
                return FormulaProjection{
                    {},
                    {},
                    "'" + std::string(intrinsic_name(right.shape.kind)) +
                        "' under a null test is refused: a guarded capability states only 'readable(p)' or "
                        "'writable(p)' of one object, until a rule of its own is specified (SPEC.md MEM-031)"};
            }
            if (tested && (right.shape.kind == Kind::Readable || right.shape.kind == Kind::Writable)) {
                const auto named = capability_pointer(tokens, after, end);
                if (!(named && *named == *tested)) {
                    return FormulaProjection{{},
                                             {},
                                             "a guarded capability states 'readable(p)' or 'writable(p)' of one "
                                             "object of the pointer its null test tests; a sized range or another "
                                             "pointer is refused until a rule of its own is specified (SPEC.md "
                                             "MEM-031)"};
                }
            }
            if (states_intrinsic(left.shape) || states_intrinsic(right.shape)) {
                const std::string_view name =
                    states_intrinsic(left.shape) ? first_intrinsic(left.shape) : first_intrinsic(right.shape);
                return FormulaProjection{{},
                                         {},
                                         "'" + std::string(name) +
                                             "' states resources, so it stands only as a top-level conjunct of "
                                             "the clause, never under " +
                                             connective_word(kind) + " (SPEC.md MEM-028)"};
            }
        }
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
                return FormulaProjection{{},
                                         {},
                                         context.intrinsics
                                             ? "a memory capability stands only as a top-level conjunct of the "
                                               "clause or in a guarded capability, never under " +
                                                   connective_word(kind) + " (SPEC.md MEM-028, MEM-031)"
                                             : "a memory capability combines only with '&&'"};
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
        auto body = formula(stream, span_of(tokens, close + 2, end - 1), depth + 1, context);
        if (body.failure)
            return body;
        if (context.intrinsics && states_intrinsic(body.shape)) {
            return {{},
                    {},
                    "'" + std::string(first_intrinsic(body.shape)) +
                        "' states resources, so it stands only as a top-level conjunct of the clause, never under '" +
                        std::string(existential ? "exists" : "forall") + "' (SPEC.md MEM-028)"};
        }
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

    // A resource specification intrinsic, inside the profile and in a contract
    // clause only (SPEC.md MEM-025). Its operands are copied into a lambda
    // that is called for their types and does nothing, as a capability's are.
    // Beside it stands a generic lambda that is never called, whose body calls
    // the name as ordinary C++ would: Clang's unqualified lookup of it there is
    // what tells the bridge whether an ordinary interpretation coexists
    // (MEM-026). Being never instantiated, it resolves no overload and
    // instantiates nothing. It captures by reference so that a member function
    // the name finds in a member's contract is named through `this`, as an
    // ordinary call there would be, rather than rejected.
    if (context.intrinsics) {
        if (const auto call = intrinsic_at(tokens, begin, begin, end); call.has_value() && call->close == end - 1) {
            std::string arguments;
            for (const auto& [first, last] : call->operands) {
                if (first == last) {
                    return {{},
                            {},
                            "an operand of '" + std::string(call->intrinsic->name) + "' is empty; it takes " +
                                std::to_string(call->intrinsic->arity) + " (SPEC.md MEM-027)"};
                }
                arguments += (arguments.empty() ? "" : ", ") + copied(stream, span_of(tokens, first, last));
            }
            const std::string name(call->intrinsic->name);
            return {{call->intrinsic->kind, {}},
                    "(([](auto&&...) {})(" + arguments + "), (void)[&](auto&&... cppl_lookup) { (void)" + name +
                        "(static_cast<decltype(cppl_lookup)&&>(cppl_lookup)...); })",
                    {}};
        }
        // Anywhere else in a proposition with no `&&` or `||` of its own, a
        // candidate stands inside a C++ expression, an entry value or a formal
        // equality's operand, where no resource may (MEM-028).
        if (connective_operator(tokens, begin, end, Kind::Disjunction) == end &&
            connective_operator(tokens, begin, end, Kind::Conjunction) == end) {
            if (const std::size_t at = nested_intrinsic(tokens, begin, end); at != end) {
                const std::string name(tokens[at].text);
                return {{},
                        {},
                        "'" + name +
                            "(...)' stands inside an expression here, where no resource may: an intrinsic stands "
                            "only as a top-level conjunct of the clause (SPEC.md MEM-028); to call an ordinary "
                            "function, qualify it, as in '::" +
                            name + "(...)'"};
            }
        }
    }

    if (const auto eq = equality_syntax(stream, expression); eq && !contains_formal_equality(stream, eq->arguments)) {
        const auto type = std::string(stream.spelling(eq->type));
        return {{Kind::Equality, {}},
                "([](" + type + " const&, " + type + " const&) {})(" + copied(stream, eq->arguments) + ")",
                {}};
    }
    if (contains_formal_syntax(stream, expression, context)) {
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

bool formal_at(const TokenStream& stream, source::ByteSpan expression, unsigned depth, FormulaContext context) {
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
        if (context.intrinsics && intrinsic_at(tokens, begin, index, end).has_value())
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
            (operand != begin || index != end) &&
            formal_at(stream, span_of(tokens, operand, index), depth + 1, context))
            return true;
        operand = index + 1;
    }
    return false;
}

} // namespace

bool contains_formal_syntax(const TokenStream& stream, source::ByteSpan expression, FormulaContext context) {
    return formal_at(stream, expression, 0, context);
}

FormulaProjection project_formula(const TokenStream& stream, source::ByteSpan expression, FormulaContext context) {
    return formula(stream, expression, 0, context);
}

} // namespace cppl::frontend::detail
