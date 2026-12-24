// Reading template headers as tokens: where one ends, the constraint of its
// requires-clause, and the text a generated declaration under it is written with.

#include "template_headers.hpp"

#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "recognizer_state.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend::detail::templates {

namespace {

bool opens(const Token& token) {
    return token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{");
}

bool closes(const Token& token) {
    return token.is_punctuator(")") || token.is_punctuator("]") || token.is_punctuator("}");
}

} // namespace

std::optional<std::size_t> bracket_end(const std::vector<Token>& tokens, std::size_t open) {
    std::size_t depth = 0;
    for (std::size_t index = open; index < tokens.size() && tokens[index].kind != TokenKind::EndOfFile; ++index) {
        if (opens(tokens[index])) {
            ++depth;
        } else if (closes(tokens[index])) {
            if (depth == 0) {
                return std::nullopt;
            }
            if (--depth == 0) {
                return index + 1;
            }
        }
    }
    return std::nullopt;
}

std::optional<std::size_t> bracket_start(const std::vector<Token>& tokens, std::size_t close, std::size_t limit) {
    std::size_t depth = 0;
    for (std::size_t steps = 0; steps <= limit && steps <= close; ++steps) {
        const std::size_t index = close - steps;
        if (closes(tokens[index])) {
            ++depth;
        } else if (opens(tokens[index])) {
            if (depth == 0) {
                return std::nullopt;
            }
            if (--depth == 0) {
                return index;
            }
        }
    }
    return std::nullopt;
}

std::optional<std::size_t> list_end(const std::vector<Token>& tokens, std::size_t open) {
    if (open >= tokens.size() || !tokens[open].is_punctuator("<")) {
        return std::nullopt;
    }
    std::size_t depth = 0;
    for (std::size_t index = open; index < tokens.size(); ++index) {
        const Token& token = tokens[index];
        if (token.kind == TokenKind::EndOfFile || token.is_punctuator(";") || closes(token)) {
            return std::nullopt;
        }
        if (opens(token)) {
            const std::optional<std::size_t> end = bracket_end(tokens, index);
            if (!end.has_value()) {
                return std::nullopt;
            }
            index = *end - 1;
        } else if (token.is_punctuator("<")) {
            ++depth;
        } else if (token.is_punctuator(">")) {
            if (--depth == 0) {
                return index + 1;
            }
        } else if (token.is_punctuator(">>")) {
            if (depth < 2) {
                return std::nullopt;
            }
            depth -= 2;
            if (depth == 0) {
                return index + 1;
            }
        }
    }
    return std::nullopt;
}

std::optional<std::size_t> list_start(const std::vector<Token>& tokens, std::size_t close, std::size_t limit) {
    if (close >= tokens.size() || (!tokens[close].is_punctuator(">") && !tokens[close].is_punctuator(">>"))) {
        return std::nullopt;
    }
    const std::size_t first = close > limit ? close - limit : 0;
    std::size_t depth = 0;
    for (std::size_t past = close + 1; past > first; --past) {
        const Token& token = tokens[past - 1];
        if (closes(token)) {
            const std::optional<std::size_t> start = bracket_start(tokens, past - 1, past - 1 - first);
            if (!start.has_value()) {
                return std::nullopt;
            }
            past = *start + 1;
        } else if (opens(token) || token.is_punctuator(";")) {
            return std::nullopt;
        } else if (token.is_punctuator(">")) {
            ++depth;
        } else if (token.is_punctuator(">>")) {
            depth += 2;
        } else if (token.is_punctuator("<") && --depth == 0) {
            return past - 1;
        }
    }
    return std::nullopt;
}

std::optional<std::size_t> arguments_end(const std::vector<Token>& tokens, std::size_t open, std::size_t end,
                                         bool comparisons) {
    constexpr auto casts =
        std::to_array<std::string_view>({"const_cast", "dynamic_cast", "reinterpret_cast", "static_cast"});
    constexpr auto operands = std::to_array<std::string_view>({"(", "[", "+", "-", "*", "&", "!", "~", "++", "--"});
    const std::optional<std::size_t> past = list_end(tokens, open);
    if (!past.has_value() || *past > end) {
        return std::nullopt;
    }
    // The type of a cast follows its word, and no comparison ends at its `>`.
    if (*past == end || (open > 0 && recognizer::is_one_of(tokens[open - 1], casts))) {
        return past;
    }
    // A name or a literal after the `>` is the operand of a comparison, for
    // none follows a list. Of the other tokens these alone may begin one.
    const Token& next = tokens[*past];
    if (next.kind != TokenKind::Punctuator) {
        return std::nullopt;
    }
    if (std::ranges::find(operands, next.text) == operands.end()) {
        return past;
    }
    // A type is no operand, `f<int, 3>(x)`, and a comparison may be the
    // condition a `?` follows, `f < a ? 1 : 2, b > (x)`.
    bool condition = false;
    for (std::size_t at = open + 1; at + 1 < *past; ++at) {
        if (opens(tokens[at])) {
            at = bracket_end(tokens, at).value_or(*past) - 1;
        } else if (recognizer::is_type_keyword(tokens[at]) && !opens(tokens[at + 1])) {
            return past;
        } else {
            condition = condition || tokens[at].is_punctuator("?");
        }
    }
    return comparisons || condition ? std::nullopt : past;
}

namespace {

// The index past the primary expression at `index` a requires-clause may join,
// or nothing where the tokens are not one.
std::optional<std::size_t> constraint_primary_end(const std::vector<Token>& tokens, std::size_t index) {
    if (index >= tokens.size()) {
        return std::nullopt;
    }
    if (tokens[index].is_punctuator("(")) {
        return bracket_end(tokens, index);
    }
    // requires [(parameters)] { requirements }
    if (tokens[index].is_identifier("requires")) {
        std::size_t body = index + 1;
        if (body < tokens.size() && tokens[body].is_punctuator("(")) {
            const std::optional<std::size_t> parameters = bracket_end(tokens, body);
            if (!parameters.has_value()) {
                return std::nullopt;
            }
            body = *parameters;
        }
        if (body >= tokens.size() || !tokens[body].is_punctuator("{")) {
            return std::nullopt;
        }
        return bracket_end(tokens, body);
    }
    std::size_t cursor = index;
    if (tokens[cursor].is_punctuator("::")) {
        ++cursor;
    }
    while (cursor < tokens.size() && tokens[cursor].kind == TokenKind::Identifier) {
        if (tokens[cursor].is_identifier("template")) {
            ++cursor;
            continue;
        }
        ++cursor;
        if (cursor < tokens.size() && tokens[cursor].is_punctuator("<")) {
            const std::optional<std::size_t> arguments = list_end(tokens, cursor);
            if (!arguments.has_value()) {
                return std::nullopt;
            }
            cursor = *arguments;
        }
        if (cursor >= tokens.size() || !tokens[cursor].is_punctuator("::")) {
            return cursor;
        }
        ++cursor;
    }
    return std::nullopt;
}

} // namespace

std::optional<std::size_t> constraint_end(const std::vector<Token>& tokens, std::size_t index) {
    if (index >= tokens.size() || !tokens[index].is_identifier("requires")) {
        return std::nullopt;
    }
    std::size_t cursor = index + 1;
    while (true) {
        const std::optional<std::size_t> primary = constraint_primary_end(tokens, cursor);
        if (!primary.has_value() || *primary >= tokens.size()) {
            return std::nullopt;
        }
        cursor = *primary;
        if (!tokens[cursor].is_punctuator("&&") && !tokens[cursor].is_punctuator("||")) {
            return cursor;
        }
        ++cursor;
    }
}

std::optional<std::size_t> header_end(const std::vector<Token>& tokens, std::size_t index) {
    if (index >= tokens.size() || !tokens[index].is_identifier("template")) {
        return std::nullopt;
    }
    const std::optional<std::size_t> parameters = list_end(tokens, index + 1);
    if (!parameters.has_value() || *parameters >= tokens.size() || !tokens[*parameters].is_identifier("requires")) {
        return parameters;
    }
    return constraint_end(tokens, *parameters);
}

namespace {

// The tokens from `from` to `to`, each separated by one space.
std::string joined(const std::vector<Token>& tokens, std::size_t from, std::size_t to) {
    std::string text;
    for (std::size_t index = from; index < to; ++index) {
        if (!text.empty()) {
            text += " ";
        }
        text += tokens[index].text;
    }
    return text;
}

} // namespace

std::vector<Parameter> parameters_between(const std::vector<Token>& tokens, std::size_t from, std::size_t to) {
    std::vector<Parameter> parameters;
    std::size_t begin = from;
    std::optional<std::size_t> value;
    const auto finish = [&](std::size_t end) {
        if (begin < end) {
            parameters.push_back(Parameter{begin, end, value.value_or(end)});
        }
        begin = end + 1;
        value.reset();
    };
    std::size_t depth = 0;
    for (std::size_t index = from; index < to; ++index) {
        const Token& token = tokens[index];
        if (opens(token)) {
            index = bracket_end(tokens, index).value_or(to) - 1;
        } else if (token.is_punctuator("<")) {
            ++depth;
        } else if (token.is_punctuator(">") && depth > 0) {
            --depth;
        } else if (token.is_punctuator(">>")) {
            depth = depth > 2 ? depth - 2 : 0;
        } else if (depth == 0 && token.is_punctuator("=") && !value.has_value()) {
            value = index;
        } else if (depth == 0 && token.is_punctuator(",")) {
            finish(index);
        }
    }
    finish(to);
    return parameters;
}

// A name is the last identifier of the declaration, `unsigned N` or
// `typename... Ts`, before its bounds and attributes. Before it stands a type:
// neither a `::`, whose qualified name is a type itself, nor only what may lead
// one, a cv-qualifier or the `enum` of `enum E`; `class T` declares the type
// parameter `T`. Or it stands in the parentheses of a pointer or reference
// declarator, `int (*F)(int)`.
std::optional<std::string_view> parameter_name(const std::vector<Token>& tokens, const Parameter& parameter) {
    const auto qualifier = [&](std::size_t index) {
        return tokens[index].is_identifier("const") || tokens[index].is_identifier("volatile");
    };
    const std::size_t begin = parameter.begin;
    std::size_t end = parameter.value;
    while (begin < end && tokens[end - 1].is_punctuator("]")) {
        end = bracket_start(tokens, end - 1, end - 1 - begin).value_or(begin);
    }
    if (end < begin + 2) {
        return std::nullopt;
    }
    const Token& last = tokens[end - 1];
    if (last.kind == TokenKind::Identifier) {
        bool typed = false;
        for (std::size_t index = begin; index + 1 < end; ++index) {
            typed = typed || !(qualifier(index) || tokens[index].is_identifier("enum") ||
                               tokens[index].is_identifier("struct") || tokens[index].is_identifier("union"));
        }
        if (!typed || recognizer::is_type_keyword(last) || tokens[end - 2].is_punctuator("::") ||
            tokens[end - 2].is_identifier("template")) {
            return std::nullopt;
        }
        return last.text;
    }
    for (std::size_t index = begin; index < end; ++index) {
        if (tokens[index].is_punctuator("<")) {
            const std::optional<std::size_t> arguments = list_end(tokens, index);
            if (!arguments.has_value()) {
                return std::nullopt;
            }
            index = *arguments - 1;
            continue;
        }
        if (!tokens[index].is_punctuator("(")) {
            continue;
        }
        const std::optional<std::size_t> close = bracket_end(tokens, index);
        if (!close.has_value() || *close < index + 4 || tokens[*close - 2].kind != TokenKind::Identifier) {
            return std::nullopt;
        }
        const Token& before = tokens[*close - 3];
        const bool declarator = before.is_punctuator("*") || before.is_punctuator("&") || before.is_punctuator("&&") ||
                                qualifier(*close - 3);
        return declarator ? std::optional<std::string_view>{tokens[*close - 2].text} : std::nullopt;
    }
    return std::nullopt;
}

std::string parameter_list(const std::vector<AddedParameter>& added) {
    std::string list;
    for (const AddedParameter& parameter : added) {
        if (!list.empty()) {
            list += ", ";
        }
        list += parameter.constraint.empty() ? "typename" : parameter.constraint;
        list += parameter.pack ? "... " : " ";
        list += parameter.name;
    }
    return list;
}

std::string declared_constraint(const TokenStream& stream, const source::ByteSpan& constraint, const std::string& name,
                                bool pack) {
    const std::vector<Token>& tokens = stream.tokens();
    const auto index_of = [&](std::size_t offset) {
        const auto at =
            std::ranges::lower_bound(tokens, offset, {}, [](const Token& token) { return token.span.offset; });
        return static_cast<std::size_t>(at - tokens.begin());
    };
    const std::size_t first = index_of(constraint.offset);
    const std::size_t last = index_of(constraint.end());
    // The concept's own argument list is the one its last token closes.
    std::size_t open = first;
    while (open < last && (!tokens[open].is_punctuator("<") || list_end(tokens, open) != last)) {
        ++open;
    }
    std::string declared = joined(tokens, first, open) + "<" + name;
    declared += open + 1 < last && !tokens[open + 1].is_punctuator(">") ? ", " + joined(tokens, open + 1, last)
                                                                        : std::string(">");
    return pack ? "(" + declared + " && ...)" : declared;
}

Header read_header(const TokenStream& stream, const source::ByteSpan& header,
                   const std::vector<AddedParameter>& added) {
    // A pack takes every argument written after it, so a parameter that follows
    // one is fixed only by deduction, which naming a template does not do.
    bool packed = false;
    bool named = true;
    std::string arguments;
    const auto name = [&](std::string_view parameter, bool pack) {
        named = named && !packed;
        packed = packed || pack;
        if (!arguments.empty()) {
            arguments += ", ";
        }
        arguments += parameter;
        arguments += pack ? "..." : "";
    };
    if (header.length == 0) {
        Header stated;
        stated.declared = "template <" + parameter_list(added) + ">";
        stated.defined = stated.declared;
        for (const AddedParameter& parameter : added) {
            name(parameter.name, parameter.pack);
        }
        if (named) {
            stated.arguments = std::move(arguments);
        }
        return stated;
    }
    const std::vector<Token>& tokens = stream.tokens();
    const auto index_of = [&](std::size_t offset) {
        const auto at =
            std::ranges::lower_bound(tokens, offset, {}, [](const Token& token) { return token.span.offset; });
        return static_cast<std::size_t>(at - tokens.begin());
    };
    const std::size_t first = index_of(header.offset);
    const std::size_t last = index_of(header.end());
    Header read;
    read.declared = joined(tokens, first, last);
    read.defined = read.declared;
    const std::optional<std::size_t> past = list_end(tokens, first + 1);
    if (!past.has_value() || *past > last) {
        return read;
    }
    const std::size_t close = *past - 1;
    read.list_close = tokens[close].span.end() - 1;
    // A `>>` closing the header's own list closes one of the last parameter's
    // first, which goes with that parameter or with the default it ends.
    const bool shared = tokens[close].is_punctuator(">>");
    const std::vector<Parameter> parameters = parameters_between(tokens, first + 2, close);

    std::string declared;
    std::string defined;
    bool omitted = false;
    for (const Parameter& parameter : parameters) {
        if (!defined.empty()) {
            declared += ", ";
            defined += ", ";
        }
        declared += joined(tokens, parameter.begin, parameter.end);
        declared += shared && parameter.end == close ? " >" : "";
        defined += joined(tokens, parameter.begin, parameter.value);
        if (shared && !parameter.defaulted() && parameter.end == close) {
            defined += " >";
        }
        // `typename... Ts`, or `typename...` where the pack has no name.
        const bool pack = tokens[parameter.value - 1].is_punctuator("...") ||
                          (parameter.value >= parameter.begin + 2 && tokens[parameter.value - 2].is_punctuator("..."));
        // The closing `>` of a type constraint's arguments ends the parameter,
        // so nothing after them names it.
        const std::optional<std::string_view> written = shared && !parameter.defaulted() && parameter.end == close
                                                            ? std::nullopt
                                                            : parameter_name(tokens, parameter);
        if (!omitted && written.has_value()) {
            name(*written, pack);
        } else if (parameter.defaulted() || pack) {
            omitted = true;
        } else {
            named = false;
        }
    }
    for (const AddedParameter& parameter : added) {
        named = named && !omitted;
        name(parameter.name, parameter.pack);
    }
    if (!added.empty()) {
        const std::string list = (parameters.empty() ? "" : ", ") + parameter_list(added);
        declared += list;
        defined += list;
    }
    const std::string constraint = *past < last ? " " + joined(tokens, *past, last) : std::string();
    read.declared = "template <" + declared + ">" + constraint;
    read.defined = "template <" + defined + ">" + constraint;
    if (named) {
        read.arguments = std::move(arguments);
    }
    return read;
}

} // namespace cppl::frontend::detail::templates
