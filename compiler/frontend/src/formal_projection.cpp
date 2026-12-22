#include "formal_projection.hpp"

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "formula_tokens.hpp"
#include "indexed_binders.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <initializer_list>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend::detail {

namespace {

using Kind = source::ProjectionKind;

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
            // FORALL-002. The preprocessing lexer also classifies C++ Boolean
            // literals as identifiers. Neither can name a pointer member.
            if (member >= end || !tokens[member].is(TokenKind::Identifier) || tokens[member].is_identifier("true") ||
                tokens[member].is_identifier("false")) {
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

// Implication is looser than every ordinary C++ operator (GRAMMAR.md 33).
// Only an arrow outside all brackets splits here. Parenthesized C++ expressions,
// argument lists and quantifier bodies stay opaque here; Clang alone parses
// the C++ leaves, and a member access written inside them keeps its C++
// meaning. Returns `end` when the proposition states no implication, or
// `unbalanced` when the delimiters do not nest.
constexpr std::size_t kUnbalanced = static_cast<std::size_t>(-1);

// FORALL-003. Do not change the C++ lexer. The two formal operators arrive
// as contiguous pairs or triples of C++ preprocessing tokens. Keep a closing
// template angle after an operator-function-id with the C++ expression.
bool canonical_at(const std::vector<Token>& tokens, std::size_t i, std::size_t end, Kind kind) {
    if (end - i < 2 || (i != 0 && tokens[i - 1].is_identifier("operator")) ||
        tokens[i].span.end() != tokens[i + 1].span.offset)
        return false;
    if (kind == Kind::Implication)
        return tokens[i].text == "==" && tokens[i + 1].text == ">";
    return end - i >= 3 && tokens[i].text == "<=" && tokens[i + 1].text == "=" && tokens[i + 2].text == ">" &&
           tokens[i + 1].span.end() == tokens[i + 2].span.offset;
}

bool canonical_clause(const TokenStream& stream, source::ByteSpan expression) {
    const auto& tokens = stream.tokens();
    const auto [begin, end] = token_range(stream, expression);
    for (auto i = begin; i < end; ++i) {
        if (canonical_at(tokens, i, end, Kind::Implication) || canonical_at(tokens, i, end, Kind::Equivalence))
            return true;
    }
    return false;
}

// Legacy equivalence is a contiguous '<' and '->'.
bool is_equivalence(const std::vector<Token>& tokens, std::size_t begin, std::size_t index) {
    return index > begin && tokens[index - 1].text == "<" && tokens[index - 1].span.end() == tokens[index].span.offset;
}

std::size_t implication_operator(const std::vector<Token>& tokens, std::size_t begin, std::size_t end, bool canonical) {
    for (std::size_t index = begin; index < end; ++index) {
        const auto token = tokens[index].text;
        if (token == "(" || token == "{" || token == "[") {
            index = matching(tokens, index, end);
            if (index == end)
                return kUnbalanced;
        } else if (canonical ? canonical_at(tokens, index, end, Kind::Implication) : token == "->") {
            return index;
        }
    }
    return end;
}

// Equivalence associates to the left; implication associates to the right.
// Bracketed C++ expressions remain opaque and are always resolved by Clang.
std::size_t connective_operator(const std::vector<Token>& tokens, std::size_t begin, std::size_t end, Kind kind,
                                bool canonical = false) {
    std::size_t found = end;
    for (std::size_t index = begin; index < end; ++index) {
        const auto token = tokens[index].text;
        if (token == "(" || token == "{" || token == "[") {
            index = matching(tokens, index, end);
            if (index == end)
                return kUnbalanced;
        } else if ((kind == Kind::Equivalence && (canonical ? canonical_at(tokens, index, end, kind)
                                                            : token == "->" && is_equivalence(tokens, begin, index))) ||
                   (kind == Kind::Disjunction && token == "||") || (kind == Kind::Conjunction && token == "&&")) {
            found = index;
        }
    }
    return found;
}

// The first operator in [begin, end), outside every bracket, of those C++ binds
// more loosely than `||`: the conditional operator and the assignments. Their
// order against the formal connectives is not C++'s to give, so an operand of a
// connective holding one needs parentheses (GRAMMAR.md 33). Returns `end` when
// there is none.
std::size_t loose_operator(const std::vector<Token>& tokens, std::size_t begin, std::size_t end) {
    static constexpr std::array<std::string_view, 12> kLoose{
        "?", "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="};
    for (std::size_t index = begin; index < end; ++index) {
        const auto token = tokens[index].text;
        if (token == "(" || token == "{" || token == "[") {
            index = matching(tokens, index, end);
            if (index == end)
                return end;
        } else if (std::ranges::find(kLoose, token) != kLoose.end()) {
            // `operator=` names a function; it is no assignment.
            const bool named = index > begin && tokens[index - 1].is_identifier("operator");
            if (!named)
                return index;
        }
    }
    return end;
}

std::string formal_types(const TokenStream& stream, source::ByteSpan span, const FormulaContext& context,
                         bool preserve_spelling = false) {
    const auto components = collection_arguments(stream, span, context);
    if (components.empty())
        return preserve_spelling ? std::string(stream.spelling(span)) : copied(stream, span);
    std::string result;
    auto cursor = span.offset;
    for (const auto& component : components) {
        result += stream.spelling({cursor, component.span.offset - cursor});
        result += component.replacement;
        cursor = component.span.end();
    }
    result += stream.spelling({cursor, span.end() - cursor});
    return result;
}

// Eq<R<indices>>(a,b) uses the same resolved family as a dependent binder.
// A zero-instantiated alias is solely an identity marker. The real indices
// go through the predicate probe, and the two operands through the existing
// typed equality probe. Nothing is evaluated by this scaffolding at runtime.
std::optional<FormulaProjection> indexed_equality(const TokenStream& stream, const EqualitySyntax& eq,
                                                  const FormulaContext& context) {
    const auto& tokens = stream.tokens();
    const auto first =
        std::lower_bound(tokens.begin(), tokens.end(), eq.type.offset,
                         [](const Token& token, std::size_t offset) { return token.span.offset < offset; });
    const auto after = std::lower_bound(first, tokens.end(), eq.type.end(), [](const Token& token, std::size_t offset) {
        return token.span.offset < offset;
    });
    if (first == after)
        return std::nullopt;
    const auto closing = static_cast<std::size_t>(after - tokens.begin() - 1);
    // The final token can be the shared >> of the family and Eq. Its first
    // byte belongs to the family; the second belongs to the outer wrapper.
    if (tokens[closing].span.offset >= eq.type.end() ||
        (tokens[closing].text == ">>" && eq.type.end() != tokens[closing].span.offset + 1))
        return std::nullopt;
    auto family = indexed_type(stream, static_cast<std::size_t>(first - tokens.begin()), closing, {}, context);
    if (!family)
        return std::nullopt;
    source::ProjectionShape shape{Kind::Equality, {}};
    shape.dependent_refinement = family->probe_name;
    const std::string marker = std::string(context.generated_prefix) + "dependent_type";
    const std::string equality = "([](" + family->carrier + " const&, " + family->carrier + " const&) {}) (" +
                                 copied(stream, eq.arguments) + ")";
    return FormulaProjection{std::move(shape),
                             "[=]() { [[maybe_unused]] " + family->marker_type + "* " + marker + " = nullptr; (" +
                                 family->predicate_probe + "(" + family->arguments + ", *" + marker + ")); return (" +
                                 equality + "); }",
                             {}};
}

// If at least one binder is dependent, split the telescope in declaration
// order. Thus an earlier binder is in scope in a later index expression, but
// never the reverse. All nondependent binders keep their original tokens.
std::optional<FormulaProjection> indexed_quantifier(const TokenStream& stream, std::size_t first, std::size_t last,
                                                    Kind kind, const FormulaProjection& body,
                                                    const FormulaContext& context) {
    if (!context.syntax)
        return std::nullopt;
    auto groups = binder_groups(stream.tokens(), first, last);
    if (!groups)
        return std::nullopt;
    std::vector<std::optional<IndexedBinder>> dependent;
    bool any = false;
    for (const auto& [a, b] : *groups) {
        dependent.push_back(indexed_binder(stream, a, b, context));
        any = any || dependent.back().has_value();
    }
    if (!any)
        return std::nullopt;
    // Splitting the original lambda must not make duplicate parameter names
    // legal or change a complex declarator's binding. The ordinary path still
    // owns declarators outside this supported telescope form.
    std::vector<std::string_view> names;
    const auto& tokens = stream.tokens();
    for (const auto& [a, b] : *groups) {
        if (b - a < 2 || tokens[b - 1].kind != TokenKind::Identifier ||
            std::ranges::find(names, tokens[b - 1].text) != names.end())
            return FormulaProjection{{}, {}, "a dependent quantifier requires distinct named binders"};
        names.push_back(tokens[b - 1].text);
    }
    FormulaProjection projected = body;
    for (std::size_t i = groups->size(); i > 0; --i) {
        const auto index = i - 1;
        source::ProjectionShape shape{kind, {std::move(projected.shape)}};
        std::string parameters, prefix;
        if (const auto& binder = dependent[index]) {
            // DEP-006. Resolve the index in the enclosing scope. In
            // forall (Index<n> n) the two occurrences of n must denote
            // different declarations. Bind the source name only in the body.
            const auto self = bound_value_name(context);
            parameters = binder->carrier + " " + self;
            const std::string marker = std::string(context.generated_prefix) + "dependent_type";
            prefix.append("[[maybe_unused]] ").append(binder->marker_type).append("* ").append(marker);
            prefix.append(" = nullptr; (").append(binder->predicate_probe).append("(").append(binder->arguments);
            prefix.append(", ").append(self).append(")); ");
            projected.expression =
                "[=](" + binder->carrier + " " + binder->name + ") { return (" + projected.expression + "); }";
            // Store only the unqualified generated function name; the actual
            // declaration is independently resolved by Clang in the bridge.
            shape.dependent_refinement = binder->probe_name;
        } else {
            const auto [a, b] = (*groups)[index];
            parameters = formal_types(stream, span_of(tokens, a, b), context);
        }
        std::string quantified = "[=](";
        quantified.append(parameters).append(") { ").append(prefix);
        quantified.append("return (").append(projected.expression).append("); }");
        projected = FormulaProjection{std::move(shape), std::move(quantified), {}};
    }
    return projected;
}

FormulaProjection formula(const TokenStream& stream, source::ByteSpan expression, unsigned depth,
                          FormulaContext context);

// Whether a projected shape states a memory capability or a resource anywhere
// in it.
bool states_resource(const source::ProjectionShape& shape, unsigned depth = 0) {
    switch (shape.kind) {
        case Kind::Readable:
        case Kind::Writable:
        case Kind::Capabilities:
        case Kind::NullableCapability:
            return true;
        default:
            break;
    }
    if (is_intrinsic(shape.kind) || depth > 128) {
        return true;
    }
    return std::ranges::any_of(shape.children,
                               [&](const source::ProjectionShape& child) { return states_resource(child, depth + 1); });
}

// `!P` of a proposition P that states formal syntax (GRAMMAR.md 25, SPEC.md
// LOOP-009, B.4). `!(P || Q)` is stated as `!P && !Q`, `!(P && Q)` as
// `P -> !Q` and `!(exists (x) { P })` as `forall (x) { !P }`, each equivalent
// without excluded middle (SPEC.md 7.8); any other P as `P -> false`. A C++
// condition is negated by C++'s own `!`.
FormulaProjection negation(const TokenStream& stream, source::ByteSpan operand, unsigned depth,
                           FormulaContext context) {
    if (depth > 128)
        return {{}, {}, "proposition nesting exceeds the supported limit"};
    const auto& tokens = stream.tokens();
    auto [begin, end] = token_range(stream, operand);
    if (begin < end &&
        (parenthesized_member_access(tokens, begin, end) || !contains_formal_syntax(stream, operand, context)))
        return {{Kind::Expression, {}}, "!(" + copied(stream, operand) + ")", {}};
    const auto joined = [](Kind kind, const FormulaProjection& left,
                           const FormulaProjection& right) -> FormulaProjection {
        if (left.failure)
            return left;
        if (right.failure)
            return right;
        return {
            {kind, {left.shape, right.shape}}, "[=]() { (" + left.expression + "); (" + right.expression + "); }", {}};
    };
    const auto stated = [&](std::size_t first, std::size_t last) -> FormulaProjection {
        auto projected = formula(stream, span_of(tokens, first, last), depth + 1, context);
        if (!projected.failure && states_resource(projected.shape)) {
            return {{},
                    {},
                    "a memory capability or a resource stands only as a top-level conjunct of the clause, never "
                    "under '!' (SPEC.md MEM-028)"};
        }
        return projected;
    };
    const auto negated = [&](std::size_t first, std::size_t last) {
        return negation(stream, span_of(tokens, first, last), depth + 1, context);
    };
    const std::size_t written = begin;
    const std::size_t after = end;
    strip_parentheses(tokens, begin, end);
    if (connective_operator(tokens, begin, end, Kind::Equivalence, context.canonical_arrows) == end &&
        implication_operator(tokens, begin, end, context.canonical_arrows) == end) {
        if (const std::size_t at = connective_operator(tokens, begin, end, Kind::Disjunction);
            at != end && at != kUnbalanced)
            return joined(Kind::Conjunction, negated(begin, at), negated(at + 1, end));
        if (const std::size_t at = connective_operator(tokens, begin, end, Kind::Conjunction);
            at != end && at != kUnbalanced)
            return joined(Kind::Implication, stated(begin, at), negated(at + 1, end));
        if (begin < end && tokens[begin].is_identifier("exists") && quantifier_form(tokens, begin, end) == end) {
            const auto close = matching(tokens, begin + 1, end);
            if (close == begin + 2)
                return {{}, {}, "exists requires at least one binder"};
            auto body = negated(close + 2, end - 1);
            if (body.failure)
                return body;
            if (auto dependent = indexed_quantifier(stream, begin + 2, close, Kind::Universal, body, context))
                return *dependent;
            return {{Kind::Universal, {body.shape}},
                    "[=](" + formal_types(stream, span_of(tokens, begin + 2, close), context) + ") { return (" +
                        body.expression + "); }",
                    {}};
        }
    }
    return joined(Kind::Implication, stated(written, after), {{Kind::Expression, {}}, "false", {}});
}

// What a proposition whose formal syntax C++ would have to read states, by the
// first such form in it.
std::string misplaced_form(const TokenStream& stream, source::ByteSpan expression) {
    const auto& tokens = stream.tokens();
    const auto [begin, end] = token_range(stream, expression);
    std::string_view written = "a formal proposition";
    for (std::size_t index = equality_syntax(stream, expression) ? begin + 1 : begin; index < end; ++index) {
        if (quantifier_form(tokens, index, end) != index) {
            written = tokens[index].is_identifier("exists") ? "'exists (...) { ... }'" : "'forall (...) { ... }'";
        } else if (capability_form(tokens, index, end) != index) {
            written = tokens[index].is_identifier("readable") ? "'readable(...)'" : "'writable(...)'";
        } else if (tokens[index].is_identifier("Eq") && index + 1 < end && tokens[index + 1].text == "<") {
            written = "'Eq<T>(a, b)'";
        } else {
            continue;
        }
        break;
    }
    return "nested or malformed formal syntax is not supported in this proposition: " + std::string(written) +
           " stands whole, alone or under '!', '&&', '||', '->', '<->' or a quantifier, never inside a C++ "
           "expression (SPEC.md SPECEXPR-005)";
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
    const auto spelled = [](Kind kind) -> std::string {
        return kind == Kind::Conjunction   ? "'&&'"
               : kind == Kind::Disjunction ? "'||'"
               : kind == Kind::Implication ? "'==>'"
                                           : "'<==>'";
    };
    const auto paired = [&](Kind kind, std::size_t before, std::size_t after) {
        for (const auto& [first, last] : {std::pair{begin, before}, std::pair{after, end}}) {
            if (const std::size_t loose = loose_operator(tokens, first, last); loose != last) {
                return FormulaProjection{{},
                                         {},
                                         "'" + std::string(tokens[loose].text) + "' stands in an operand of " +
                                             spelled(kind) +
                                             ": parenthesize the C++ expression it belongs to (GRAMMAR.md 33)",
                                         loose};
            }
        }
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

    const std::size_t equivalence =
        connective_operator(tokens, begin, end, Kind::Equivalence, context.canonical_arrows);
    if (equivalence == kUnbalanced)
        return {{}, {}, "unbalanced proposition delimiters"};
    if (equivalence != end) {
        // Equivalence does not associate (SPEC.md FORALL-003).
        const std::size_t left = context.canonical_arrows ? equivalence : equivalence - 1;
        if (const std::size_t other =
                connective_operator(tokens, begin, left, Kind::Equivalence, context.canonical_arrows);
            other != left && other != kUnbalanced)
            return {{},
                    {},
                    "'<==>' does not associate: parenthesize one side of the chain (SPEC.md FORALL-003)",
                    context.canonical_arrows ? equivalence : equivalence - 1};
        if (context.canonical_arrows)
            return paired(Kind::Equivalence, equivalence, equivalence + 3);
        return paired(Kind::Equivalence, equivalence - 1, equivalence + 1);
    }

    // Implication is right associative, so the first operator carries the rest.
    const std::size_t arrow = implication_operator(tokens, begin, end, context.canonical_arrows);
    if (arrow == kUnbalanced)
        return {{}, {}, "unbalanced proposition delimiters"};
    if (arrow != end)
        return paired(Kind::Implication, arrow, arrow + (context.canonical_arrows ? 2 : 1));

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
        if (auto dependent = indexed_quantifier(stream, begin + 2, close,
                                                existential ? Kind::Existential : Kind::Universal, body, context))
            return *dependent;
        return {{existential ? Kind::Existential : Kind::Universal, {body.shape}},
                "[=](" + formal_types(stream, span_of(tokens, begin + 2, close), context) + ") { return (" +
                    body.expression + "); }",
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
        if (auto dependent = indexed_equality(stream, *eq, context))
            return *dependent;
        const auto type = formal_types(stream, eq->type, context, true);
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
        if (tokens[begin].is_punctuator("!"))
            return negation(stream, span_of(tokens, begin + 1, end), depth + 1, context);
        return {{}, {}, misplaced_form(stream, expression)};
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
    if (implication_operator(tokens, begin, end, context.canonical_arrows) < end ||
        (context.canonical_arrows && connective_operator(tokens, begin, end, Kind::Equivalence, true) < end))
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
        // So does a negated one: `!(a > 0 -> b > 0)`.
        std::size_t group = operand;
        while (group < index && tokens[group].is_punctuator("!"))
            ++group;
        if (group < index && tokens[group].text == "(" && matching(tokens, group, index) == index - 1 &&
            (group != begin || index != end) &&
            (group == operand || !parenthesized_member_access(tokens, group, index)) &&
            formal_at(stream, span_of(tokens, group, index), depth + 1, context))
            return true;
        operand = index + 1;
    }
    return false;
}

} // namespace

bool contains_formal_syntax(const TokenStream& stream, source::ByteSpan expression, FormulaContext context) {
    context.canonical_arrows = context.canonical_arrows || canonical_clause(stream, expression);
    return formal_at(stream, expression, 0, context);
}

FormulaProjection project_formula(const TokenStream& stream, source::ByteSpan expression, FormulaContext context) {
    context.canonical_arrows = context.canonical_arrows || canonical_clause(stream, expression);
    return formula(stream, expression, 0, context);
}

} // namespace cppl::frontend::detail
