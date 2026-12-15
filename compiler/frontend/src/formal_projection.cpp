#include "formal_projection.hpp"

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "formula_tokens.hpp"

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

// A dependent scalar binder has an ordinary, index-independent carrier and a
// predicate applied at proof terms. Keep the source family lookup visible to
// Clang through a marker of its written alias, but never substitute the marker's
// zero indices into the proposition. The marker is proof-only and is used only
// to resolve the alias declaration. The following probe call carries the actual
// index expressions, with their ordinary lexical lookup and conversions.
struct IndexedBinder {
    std::string carrier;
    std::string name;
    std::string marker_type;
    std::string predicate_probe;
    std::string probe_name;
    std::string arguments;
    std::string runtime_carrier;
};

// A template argument containing a comparison/shift must be parenthesized in
// this initial slice. Reject unbalanced angle tokens rather than guessing which
// comma belongs to a template and which separates quantifier parameters.
std::optional<std::vector<std::pair<std::size_t, std::size_t>>> binder_groups(const std::vector<Token>& tokens,
                                                                              std::size_t first, std::size_t last) {
    std::vector<std::pair<std::size_t, std::size_t>> groups;
    unsigned angle = 0;
    auto begin = first;
    for (auto i = first; i < last; ++i) {
        const auto token = tokens[i].text;
        if (token == "(" || token == "[" || token == "{") {
            i = matching(tokens, i, last);
            if (i == last)
                return std::nullopt;
        } else if (token == "<") {
            if (++angle > 32)
                return std::nullopt;
        } else if (token == ">" || token == ">>") {
            const unsigned count = token == ">>" ? 2 : 1;
            if (count > angle)
                return std::nullopt;
            angle -= count;
        } else if (token == "," && angle == 0) {
            if (i == begin || groups.size() >= 32)
                return std::nullopt;
            groups.emplace_back(begin, i);
            begin = i + 1;
        }
    }
    if (angle != 0 || begin == last || groups.size() >= 32)
        return std::nullopt;
    groups.emplace_back(begin, last);
    return groups;
}

// The family name as the runtime program spells it: its own tokens, on one line
// and without the line directives `copied` writes for the analysis text.
std::string written_name(const std::vector<Token>& tokens, std::size_t first, std::size_t last) {
    std::string name;
    for (std::size_t i = first; i < last; ++i) {
        if (i != first && tokens[i].span.offset != tokens[i - 1].span.end())
            name += ' ';
        name += tokens[i].text;
    }
    return name;
}

std::optional<IndexedBinder> indexed_type(const TokenStream& stream, std::size_t first, std::size_t closing,
                                          std::string name_of_value, const FormulaContext& context) {
    const auto& tokens = stream.tokens();
    if (!context.syntax || context.generated_prefix.empty() || closing < first + 3 || closing >= tokens.size() ||
        (tokens[closing].text != ">" && tokens[closing].text != ">>"))
        return std::nullopt;
    // `const` qualifies the value and is no part of the family's name.
    const std::string constant = tokens[first].text == "const" ? "const " : "";
    if (!constant.empty())
        ++first;
    // A qualified name may be used. The predicate probe is declared in the
    // same namespace/class as the alias and is qualified the same way.
    auto open = first;
    while (open < closing && tokens[open].text != "<") {
        if (tokens[open].kind != TokenKind::Identifier && tokens[open].text != "::")
            return std::nullopt;
        ++open;
    }
    if (open == first || open >= closing || tokens[open - 1].kind != TokenKind::Identifier)
        return std::nullopt;
    const auto name = tokens[open - 1].text;
    // Do not guess among multiple declarations with the same spelling. A
    // nearer C++ declaration may also shadow the candidate; the bridge's
    // resolved marker check is mandatory even when this selection is unique.
    std::optional<std::size_t> selected;
    for (std::size_t i = 0; i < context.syntax->refinement_types.size(); ++i) {
        const auto& family = context.syntax->refinement_types[i];
        if (!family.indexed || family.name != name || family.range.span.offset >= tokens[first].span.offset)
            continue;
        if (selected)
            return std::nullopt;
        selected = i;
    }
    if (!selected)
        return std::nullopt;
    const auto& family = context.syntax->refinement_types[*selected];
    if (!symbolic_carrier(stream, family))
        return std::nullopt;
    auto groups = binder_groups(tokens, open + 1, closing);
    if (!groups || groups->empty())
        return std::nullopt;
    // Leave literal-only applications on the existing constant-index path.
    // A name, call, or expression involving a name can require symbolic
    // resolution in the current proof scope, including a function parameter.
    bool symbolic = false;
    for (auto i = open + 1; i < closing; ++i)
        symbolic = symbolic ||
                   (tokens[i].kind == TokenKind::Identifier && tokens[i].text != "true" && tokens[i].text != "false");
    if (!symbolic)
        return std::nullopt;
    std::string zeros;
    std::string arguments;
    for (const auto& [a, b] : *groups) {
        if (!arguments.empty()) {
            arguments += ", ";
            zeros += ", ";
        }
        arguments += "(" + copied(stream, span_of(tokens, a, b)) + ")";
        zeros += "0";
    }
    std::string qualifier;
    if (open - 1 != first)
        qualifier = copied(stream, span_of(tokens, first, open - 1));
    const auto suffix =
        std::to_string(*selected) + (context.unit_key.empty() ? "" : "_" + std::string(context.unit_key));
    const auto alias = copied(stream, span_of(tokens, first, open));
    const auto probe_name = std::string(context.generated_prefix) + "refinement_" + suffix;
    // Resolve the carrier at the same lexical site as the predicate rather
    // than copying the base type's name into a possibly shadowing scope.
    return IndexedBinder{constant + qualifier + probe_name + "_carrier",
                         std::move(name_of_value),
                         alias + "<" + zeros + ">",
                         qualifier + probe_name,
                         probe_name,
                         std::move(arguments),
                         constant + written_name(tokens, first, open) + "<" + zeros + ">"};
}

std::optional<IndexedBinder> indexed_binder(const TokenStream& stream, std::size_t first, std::size_t last,
                                            const FormulaContext& context) {
    const auto& tokens = stream.tokens();
    if (last < first + 5 || tokens[last - 1].kind != TokenKind::Identifier || tokens[last - 2].text != ">")
        return std::nullopt;
    return indexed_type(stream, first, last - 2, std::string(tokens[last - 1].text), context);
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
            parameters = binder->carrier + " " + binder->name;
            const std::string marker = std::string(context.generated_prefix) + "dependent_type";
            prefix = "[[maybe_unused]] " + binder->marker_type + "* " + marker + " = nullptr; (" +
                     binder->predicate_probe + "(" + binder->arguments + ", " + binder->name + ")); ";
            // Store only the unqualified generated function name; the actual
            // declaration is independently resolved by Clang in the bridge.
            shape.dependent_refinement = binder->probe_name;
        } else {
            const auto [a, b] = (*groups)[index];
            parameters = copied(stream, span_of(tokens, a, b));
        }
        std::string quantified = "[=](";
        quantified.append(parameters).append(") { ").append(prefix);
        quantified.append("return (").append(projected.expression).append("); }");
        projected = FormulaProjection{std::move(shape), std::move(quantified), {}};
    }
    return projected;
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
        if (auto dependent = indexed_quantifier(stream, begin + 2, close,
                                                existential ? Kind::Existential : Kind::Universal, body, context))
            return *dependent;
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
        if (auto dependent = indexed_equality(stream, *eq, context))
            return *dependent;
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

std::vector<DependentParameterProjection> dependent_parameters(const TokenStream& stream, source::ByteSpan parameters,
                                                               FormulaContext context, bool executable) {
    std::vector<DependentParameterProjection> projected;
    if (!context.syntax || context.generated_prefix.empty())
        return projected;
    const auto [first, last] = token_range(stream, parameters);
    if (first == last)
        return projected;
    const auto& tokens = stream.tokens();
    const auto groups = binder_groups(tokens, first, last);
    if (!groups)
        return projected; // leave complex declarators to Clang
    for (std::size_t i = 0; i < groups->size(); ++i) {
        auto [a, b] = (*groups)[i];
        if (executable) {
            // Preserve the actual const qualifier in both projections.
            // Other declarators retain their ordinary C++ meaning; an
            // unresolved symbolic application cannot be accepted by Clang.
            if (a == b || tokens[a].text != "const")
                continue;
            ++a;
        }
        const auto binder = indexed_binder(stream, a, b, context);
        if (!binder)
            continue;
        source::ProjectionShape shape{Kind::DependentMembership, {}};
        shape.dependent_refinement = binder->probe_name;
        shape.dependent_parameter = static_cast<std::uint32_t>(i);
        shape.executable_parameter = executable;
        const auto marker = std::string(context.generated_prefix) + "dependent_type";
        // The only evaluated source expressions in this scaffold are the
        // actual indices and the parameter. The marker is identity evidence
        // from Clang, never a runtime value or a membership assertion.
        FormulaProjection membership{std::move(shape),
                                     "[=]() { [[maybe_unused]] " + binder->marker_type + "* " + marker +
                                         " = nullptr; (" + binder->predicate_probe + "(" + binder->arguments + ", " +
                                         binder->name + ")); return true; }",
                                     {}};
        projected.push_back({span_of(tokens, a, b - 1), stream.location_of(tokens[a]), binder->carrier,
                             std::move(membership), binder->runtime_carrier});
    }
    return projected;
}

std::optional<DependentParameterProjection> dependent_result(const TokenStream& stream,
                                                             const VerifiedFunction& function, FormulaContext context) {
    // The written parameter names precede a trailing result type. A leading
    // return type does not see those declarations in ordinary C++ lookup.
    if (function.member || function.constructor || function.destructor || function.trailing_return.length == 0 ||
        function.trailing_return.offset > stream.text().size() ||
        function.trailing_return.length > stream.text().size() - function.trailing_return.offset)
        return std::nullopt;
    const auto [first, last] = token_range(stream, function.trailing_return);
    if (last <= first + 3)
        return std::nullopt;
    const auto& tokens = stream.tokens();
    const auto binder = indexed_type(stream, first, last - 1, "result", context);
    if (!binder)
        return std::nullopt;
    source::ProjectionShape shape{Kind::DependentMembership, {}};
    shape.dependent_refinement = binder->probe_name;
    shape.dependent_result = true;
    const auto marker = std::string(context.generated_prefix) + "dependent_type";
    FormulaProjection membership{std::move(shape),
                                 "[=]() { [[maybe_unused]] " + binder->marker_type + "* " + marker + " = nullptr; (" +
                                     binder->predicate_probe + "(" + binder->arguments + ", result)); return true; }",
                                 {}};
    return DependentParameterProjection{span_of(tokens, first, last), stream.location_of(tokens[first]),
                                        binder->carrier, std::move(membership), binder->runtime_carrier};
}

bool contains_formal_syntax(const TokenStream& stream, source::ByteSpan expression, FormulaContext context) {
    return formal_at(stream, expression, 0, context);
}

FormulaProjection project_formula(const TokenStream& stream, source::ByteSpan expression, FormulaContext context) {
    return formula(stream, expression, 0, context);
}

} // namespace cppl::frontend::detail
