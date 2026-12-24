#include "cppl/frontend/type_arguments.hpp"

#include "cppl/frontend/token.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <vector>

namespace cppl::frontend {

namespace {

// Whether the `<` at `at` follows a mathematical type word, `@Seq<`.
bool opens_type_arguments(const std::vector<Token>& tokens, std::size_t at) {
    return at >= 2 && at < tokens.size() && tokens[at].is_punctuator("<") && tokens[at - 1].is(TokenKind::Identifier) &&
           tokens[at - 2].is_punctuator("@") && tokens[at - 2].span.end() == tokens[at - 1].span.offset;
}

} // namespace

std::optional<JoinedEquals> joined_equals(const std::vector<Token>& tokens, std::size_t open) {
    if (!opens_type_arguments(tokens, open)) {
        return std::nullopt;
    }
    std::size_t lists = 1;
    for (std::size_t at = open + 1; at < tokens.size(); ++at) {
        const Token& token = tokens[at];
        if (token.is_punctuator("(") || token.is_punctuator("[") || token.is_punctuator("{")) {
            // A comparison among type arguments stands in parentheses.
            const std::optional<std::size_t> past = detail::templates::bracket_end(tokens, at);
            if (!past) {
                return std::nullopt;
            }
            at = *past - 1;
        } else if (token.is_punctuator("<")) {
            ++lists;
        } else if (token.is_punctuator(">") || token.is_punctuator(">>") || token.is_punctuator(">=") ||
                   token.is_punctuator(">>=")) {
            const std::size_t closing = std::min(lists, token.text.starts_with(">>") ? std::size_t{2} : 1);
            lists -= closing;
            if (lists == 0) {
                return token.text.substr(closing) == "=" ? std::optional(JoinedEquals{at, closing}) : std::nullopt;
            }
        } else if (token.is_punctuator(";") || token.is_punctuator(")") || token.is_punctuator("]") ||
                   token.is_punctuator("}")) {
            return std::nullopt;
        }
    }
    return std::nullopt;
}

} // namespace cppl::frontend
