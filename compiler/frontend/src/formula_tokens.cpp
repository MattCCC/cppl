#include "formula_tokens.hpp"

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/line_directive.hpp"
#include "cppl/source/location.hpp"
#include "formal_projection.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend::detail {

using source::line_directive;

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

namespace {

// The names an index parameter list declares: the last identifier of each
// parameter before any default argument. The type names the declarations
// use, such as `std` and `size_t` in `std::size_t n`, are not among them.
std::vector<std::string_view> index_names(const TokenStream& stream, const RefinementType& family) {
    const auto& tokens = stream.tokens();
    const auto [first, last] = token_range(stream, family.indices);
    std::vector<std::string_view> names;
    std::size_t nesting = 0;
    bool initializer = false;
    std::string_view name;
    for (auto i = first; i <= last; ++i) {
        const auto token = i < last ? tokens[i].text : std::string_view(",");
        if (token == "(" || token == "[" || token == "{" || token == "<") {
            ++nesting;
        } else if (token == ")" || token == "]" || token == "}" || token == ">" || token == ">>") {
            const std::size_t closed = token == ">>" ? 2 : 1;
            nesting = nesting > closed ? nesting - closed : 0;
        } else if (token == "," && nesting == 0) {
            if (!name.empty())
                names.push_back(name);
            name = {};
            initializer = false;
        } else if (token == "=" && nesting == 0) {
            initializer = true;
        } else if (nesting == 0 && !initializer && tokens[i].kind == TokenKind::Identifier) {
            name = token;
        }
    }
    return names;
}

} // namespace

std::optional<std::size_t> carrier_index(const TokenStream& stream, const RefinementType& family) {
    if (!family.indexed)
        return std::nullopt;
    const auto names = index_names(stream, family);
    const auto& tokens = stream.tokens();
    const auto [first, last] = token_range(stream, family.base);
    for (auto i = first; i < last; ++i)
        if (tokens[i].kind == TokenKind::Identifier && std::ranges::find(names, tokens[i].text) != names.end())
            return i;
    return std::nullopt;
}

bool symbolic_carrier(const TokenStream& stream, const RefinementType& family) {
    if (!family.indexed)
        return false;
    const auto& tokens = stream.tokens();
    const auto [first, last] = token_range(stream, family.base);
    if (first == last || last - first > 256)
        return false;
    constexpr std::array<std::string_view, 12> integral_words{"bool",    "char",     "signed",   "unsigned",
                                                              "short",   "int",      "long",     "wchar_t",
                                                              "char8_t", "char16_t", "char32_t", "__int128"};
    bool fundamental = true;
    for (auto i = first; i < last; ++i)
        fundamental = fundamental && std::ranges::find(integral_words, tokens[i].text) != integral_words.end();
    if (fundamental)
        return true;
    // An index-independent carrier can itself be a resolved structural
    // specialization, not just a scalar or an unparameterized alias. The
    // declaration-site carrier alias is independently type-checked by Clang.
    // Reject dependent spellings, packs and declarators whose placement of
    // the introduced name would require a separate declarator projection.
    if (carrier_index(stream, family))
        return false;
    unsigned angle = 0;
    bool name = false;
    for (auto i = first; i < last; ++i) {
        const auto token = tokens[i].text;
        const bool qualifier = token == "::" || (token == "," && angle != 0);
        // Fixed template arguments such as std::array<int, 4>.
        const bool fixed_argument = angle != 0 && !token.empty() && token.front() >= '0' && token.front() <= '9';
        if (token == "<") {
            if (++angle > 32 || !name)
                return false;
        } else if (token == ">" || token == ">>") {
            const unsigned closed = token == ">>" ? 2 : 1;
            if (closed > angle)
                return false;
            angle -= closed;
        } else if (tokens[i].kind == TokenKind::Identifier) {
            if (token == "decltype" || token == "auto" || token == "typename" || token == "template")
                return false;
            name = true;
        } else if (!qualifier && !fixed_argument) {
            return false;
        }
    }
    return name && angle == 0;
}

} // namespace cppl::frontend::detail
