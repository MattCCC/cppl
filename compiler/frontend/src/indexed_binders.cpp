#include "indexed_binders.hpp"

#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "formal_projection.hpp"
#include "formula_tokens.hpp"
#include "namespaces.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend::detail {

namespace {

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

} // namespace

std::optional<std::vector<std::pair<std::size_t, std::size_t>>> binder_groups(
    const std::vector<Token>& tokens, std::size_t first, std::size_t last, std::span<const source::ByteSpan> defaults) {
    std::vector<std::pair<std::size_t, std::size_t>> groups;
    unsigned angle = 0;
    auto begin = first;
    for (auto i = first; i < last; ++i) {
        if (std::ranges::any_of(defaults, [&](const source::ByteSpan& span) {
                return span.offset <= tokens[i].span.offset && tokens[i].span.offset < span.end();
            }))
            continue;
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
    std::vector<std::string_view> qualifiers;
    for (auto i = first; i + 1 < open; ++i) {
        if (tokens[i].kind == TokenKind::Identifier)
            qualifiers.push_back(tokens[i].text);
    }
    const auto selected =
        indexed_family(*context.syntax, qualifiers, tokens[first].text == "::", name, tokens[first].span.offset);
    if (!selected)
        return std::nullopt;
    const auto& family = context.syntax->refinement_types[*selected];
    if (!symbolic_carrier(stream, family))
        return std::nullopt;
    // With another number of indices than the family declares, it is the C++ type
    // as written, for Clang to judge: only there the default arguments of the
    // alias stand for the indices left out.
    auto groups = binder_groups(tokens, open + 1, closing);
    if (!groups || groups->size() != index_parameters(stream, family).size())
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

// A dependent application in a collection cannot be a C++ non-type
// template argument. Keep the written alias marker and real arguments
// together, unevaluated, at their lexical position (DEP-006). The bridge
// checks the alias against the resolved predicate before using the indices.
std::vector<CollectionArgument> collection_arguments(const TokenStream& stream, source::ByteSpan written,
                                                     const FormulaContext& context) {
    std::vector<CollectionArgument> result;
    if (!context.syntax || context.syntax->refinement_types.empty() || !stream.spelling(written).contains('@'))
        return result;
    const auto& tokens = stream.tokens();
    const auto [first, last] = token_range(stream, written);
    std::vector<std::size_t> starts;
    for (auto i = first; i < last; ++i) {
        const auto text = tokens[i].text;
        if (text == "(" || text == "[" || text == "{") {
            i = matching(tokens, i, last);
        } else if (text == "<") {
            const bool collection =
                i >= first + 2 && tokens[i - 2].text == "@" &&
                (tokens[i - 1].text == "Seq" || tokens[i - 1].text == "Map" || tokens[i - 1].text == "Set");
            if (starts.size() >= 32)
                return {};
            starts.push_back(collection ? i + 1 : last);
        } else if (text == "," && !starts.empty() && starts.back() != last) {
            starts.back() = i + 1;
        } else if (text == ">" || text == ">>") {
            for (unsigned j = 0; j < text.size() && !starts.empty(); ++j) {
                starts.pop_back();
                if (starts.empty() || starts.back() == last || j != 0)
                    continue;
                const auto begin = starts.back();
                auto family = indexed_type(stream, begin, i, {}, context);
                if (!family)
                    continue;
                const auto offset = tokens[begin].span.offset;
                const auto end = tokens[i].span.offset + 1;
                if (end > written.end() || (!result.empty() && offset < result.back().span.end()))
                    return {};
                result.push_back({{offset, end - offset},
                                  "decltype(::$math::$indexed(static_cast<" + family->marker_type + " *>(nullptr), &" +
                                      family->predicate_probe + ", " + family->arguments + "))"});
            }
        }
    }
    return result;
}

std::optional<IndexedBinder> indexed_binder(const TokenStream& stream, std::size_t first, std::size_t last,
                                            const FormulaContext& context) {
    const auto& tokens = stream.tokens();
    if (last < first + 5 || tokens[last - 1].kind != TokenKind::Identifier)
        return std::nullopt;
    const bool suffix = tokens[last - 2].text == "const";
    if (suffix && tokens[first].text == "const")
        return std::nullopt;
    auto binder =
        indexed_type(stream, first, suffix ? last - 3 : last - 2, std::string(tokens[last - 1].text), context);
    if (binder && suffix) {
        binder->carrier += " const";
        binder->runtime_carrier += " const";
    }
    return binder;
}

} // namespace cppl::frontend::detail

namespace cppl::frontend {

std::optional<std::size_t> dependent_arity(const TokenStream& stream, source::ByteSpan type) {
    const auto [first, last] = detail::token_range(stream, type);
    const auto& tokens = stream.tokens();
    auto open = first;
    while (open < last && tokens[open].text != "<")
        ++open;
    if (open == last || last - open < 3)
        return std::nullopt;
    const auto groups = detail::binder_groups(tokens, open + 1, last - 1);
    if (!groups)
        return std::nullopt;
    return groups->size();
}

} // namespace cppl::frontend
