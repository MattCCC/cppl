#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "formal_projection.hpp"
#include "formula_tokens.hpp"
#include "indexed_binders.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend::detail {

namespace {
using Kind = source::ProjectionKind;
} // namespace

// A verified function's parameter list as its probes declare it: the list as
// written, without its default arguments (SPEC.md R.16, CONTRACTCOMP-002).
//
// A default argument is a value a call relying on it evaluates at the call, so
// it belongs to the call, never to the contract: a probe states the clause over
// the parameters, and the bridge lowers a default where a call uses it. A probe
// that kept one would also need one for every parameter after it, `result`
// included, and a template's probes are declared twice, where C++ forbids
// stating a default again. The function's own declaration keeps its defaults in
// both texts; only the generated copies leave them out.
//
// A default runs from a `=` outside every bracket to the first comma outside
// every bracket after it, or to the end of the list. A comma after a `<` the
// default leaves open may instead separate the arguments of a template-id, and
// which it is depends on lookup Clang has not done yet: there the default is
// not delimited, and `ambiguous` holds the `=` it starts at. A comma before
// which every `<` is closed separates parameters, since a template-id that
// contains a comma has a `<` still open there whose `>` follows it.
DefaultArguments default_arguments(const TokenStream& stream, source::ByteSpan parameters) {
    DefaultArguments defaults;
    std::optional<source::ByteSpan> current;
    source::SourceLocation current_at; // the `=` of the default being read
    unsigned depth = 0;                // (), [], {} open within the list
    unsigned angles = 0;               // `<` a default leaves open outside every bracket
    const std::vector<Token>& tokens = stream.tokens();
    for (auto at = std::ranges::lower_bound(tokens, parameters.offset, {},
                                            [](const Token& token) { return token.span.offset; });
         at != tokens.end(); ++at) {
        const Token& token = *at;
        if (token.kind == TokenKind::EndOfFile || token.span.offset >= parameters.end()) {
            break;
        }
        if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{")) {
            ++depth;
        } else if ((token.is_punctuator(")") || token.is_punctuator("]") || token.is_punctuator("}")) && depth > 0) {
            --depth;
        } else if (depth == 0 && !current.has_value() && token.is_punctuator("=")) {
            current = token.span;
            current_at = stream.location_of(token);
            angles = 0;
            continue;
        } else if (depth == 0 && current.has_value() && token.is_punctuator(",")) {
            if (angles != 0 && !defaults.ambiguous.has_value()) {
                defaults.ambiguous = current_at;
            }
            defaults.spans.push_back(*current);
            current.reset();
            continue;
        } else if (depth == 0 && current.has_value()) {
            if (token.is_punctuator("<")) {
                ++angles;
            } else if (token.is_punctuator(">") || token.is_punctuator(">=")) {
                angles = angles > 0 ? angles - 1 : 0;
            } else if (token.is_punctuator(">>") || token.is_punctuator(">>=")) {
                angles = angles > 1 ? angles - 2 : 0;
            }
        }
        if (current.has_value()) {
            current->length = token.span.end() - current->offset;
        }
    }
    if (current.has_value()) {
        defaults.spans.push_back(*current);
    }
    return defaults;
}

std::vector<DependentParameterProjection> dependent_parameters(const TokenStream& stream, source::ByteSpan parameters,
                                                               FormulaContext context, bool executable) {
    std::vector<DependentParameterProjection> projected;
    if (!context.syntax || context.generated_prefix.empty())
        return projected;
    const auto [first, last] = token_range(stream, parameters);
    if (first == last)
        return projected;
    const auto& tokens = stream.tokens();
    const auto defaults = default_arguments(stream, parameters);
    const auto groups = binder_groups(tokens, first, last, defaults.spans);
    if (!groups)
        return projected; // leave complex declarators to Clang
    for (std::size_t i = 0; i < groups->size(); ++i) {
        auto [a, b] = (*groups)[i];
        for (const source::ByteSpan& value : defaults.spans) {
            while (b > a && value.offset <= tokens[b - 1].span.offset && tokens[b - 1].span.offset < value.end())
                --b;
        }
        // A top-level const may stand on either side of the type. Leave
        // it in place in both projections, including in the membership
        // probe. Clang still checks the bound value and each index source.
        if (b < a + 5 || tokens[b - 1].kind != TokenKind::Identifier)
            continue;
        const bool prefix = tokens[a].text == "const";
        const bool suffix = tokens[b - 2].text == "const";
        if ((executable && !prefix && !suffix) || (prefix && suffix))
            continue;
        if (prefix)
            ++a;
        const auto end = suffix ? b - 2 : b - 1;
        const auto binder = indexed_type(stream, a, end - 1, std::string(tokens[b - 1].text), context);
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
                                         bound_value_name(context) + ")); return true; }",
                                     {}};
        projected.push_back({span_of(tokens, a, end), tokens[b - 1].span, stream.location_of(tokens[a]),
                             binder->carrier, std::move(membership), binder->runtime_carrier});
    }
    return projected;
}

std::optional<DependentParameterProjection> dependent_result(const TokenStream& stream,
                                                             const VerifiedFunction& function, FormulaContext context) {
    // The written parameter names precede a trailing result type. A leading
    // return type does not see those declarations in ordinary C++ lookup.
    if (function.constructor || function.destructor || function.trailing_return.length == 0 ||
        function.trailing_return.offset > stream.text().size() ||
        function.trailing_return.length > stream.text().size() - function.trailing_return.offset)
        return std::nullopt;
    const auto [first, last] = token_range(stream, function.trailing_return);
    if (last <= first + 3)
        return std::nullopt;
    const auto& tokens = stream.tokens();
    const auto binder = indexed_type(stream, first, last - 1, bound_value_name(context), context);
    if (!binder)
        return std::nullopt;
    source::ProjectionShape shape{Kind::DependentMembership, {}};
    shape.dependent_refinement = binder->probe_name;
    shape.dependent_result = true;
    const auto marker = std::string(context.generated_prefix) + "dependent_type";
    FormulaProjection membership{std::move(shape),
                                 "[=]() { [[maybe_unused]] " + binder->marker_type + "* " + marker + " = nullptr; (" +
                                     binder->predicate_probe + "(" + binder->arguments + ", " + binder->name +
                                     ")); return true; }",
                                 {}};
    return DependentParameterProjection{
        span_of(tokens, first, last), {}, stream.location_of(tokens[first]), binder->carrier, std::move(membership),
        binder->runtime_carrier};
}

std::string bound_value_name(const FormulaContext& context) {
    return std::string(context.generated_prefix) + "dependent_value";
}

} // namespace cppl::frontend::detail

namespace cppl::frontend {

std::vector<source::ByteSpan> dependent_type_spans(const TokenStream& stream, const Syntax& syntax) {
    std::vector<source::ByteSpan> spans;
    const detail::FormulaContext context{false, &syntax, "__cppl_", {}};
    for (const auto& function : syntax.verified_functions) {
        for (const auto& parameter : detail::dependent_parameters(stream, function.parameters, context, true))
            spans.push_back(parameter.type_span);
        if (const auto result = detail::dependent_result(stream, function, context))
            spans.push_back(result->type_span);
    }
    return spans;
}

} // namespace cppl::frontend
