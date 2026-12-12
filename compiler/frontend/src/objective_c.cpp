#include "objective_c.hpp"

#include "cppl/frontend/token.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <string_view>
#include <vector>

namespace cppl::frontend::detail {

namespace {

// Every identifier Clang reads after `@` in Objective-C++: its Objective-C
// keywords and the literals `@true`, `@false`, `@__objc_yes` and `@__objc_no`
// (RFC 0032 CLI-007). Anything else after `@` is no Objective-C, so a domain
// keeps the meaning C++L gives it.
constexpr auto kObjectiveCWords = std::to_array<std::string_view>({
    "autoreleasepool",
    "available",
    "catch",
    "class",
    "compatibility_alias",
    "defs",
    "dynamic",
    "encode",
    "end",
    "finally",
    "implementation",
    "import",
    "interface",
    "optional",
    "package",
    "private",
    "property",
    "protected",
    "protocol",
    "public",
    "required",
    "selector",
    "synchronized",
    "synthesize",
    "throw",
    "try",
    "true",
    "false",
    "__objc_yes",
    "__objc_no",
});

// The furthest back a container's head is looked for. A head is its keyword,
// a name, a category, a superclass and lists of type parameters and protocols:
// far fewer tokens than this.
constexpr std::size_t kMaxHeadTokens = 256;

bool adjacent(const Token& first, const Token& second) {
    return first.span.end() == second.span.offset;
}

// Whether `token` may stand in a container's head after its keyword: a name,
// or the punctuation of a category, a superclass, or a list of type
// parameters or protocols.
bool in_head(const Token& token) {
    return token.is(TokenKind::Identifier) || token.is_punctuator("(") || token.is_punctuator(")") ||
           token.is_punctuator(":") || token.is_punctuator("<") || token.is_punctuator(">") ||
           token.is_punctuator(",") || token.is_punctuator("*");
}

} // namespace

bool objective_c_word(Dialect dialect, const Token& at, const Token& name) {
    return dialect == Dialect::ObjectiveCpp && at.is_punctuator("@") && name.is(TokenKind::Identifier) &&
           adjacent(at, name) && std::ranges::contains(kObjectiveCWords, name.text);
}

bool after_objective_c_container(Dialect dialect, const std::vector<Token>& tokens, std::size_t index) {
    if (dialect != Dialect::ObjectiveCpp || index < 2 || index > tokens.size()) {
        return false;
    }
    if (objective_c_word(dialect, tokens[index - 2], tokens[index - 1]) && tokens[index - 1].text == "end") {
        return true;
    }
    // The head runs back from `index` to its keyword over nothing a head
    // cannot hold, and names at least the container.
    const std::size_t lowest = index > kMaxHeadTokens ? index - kMaxHeadTokens : 0;
    for (std::size_t keyword = index - 1; keyword > lowest; --keyword) {
        const Token& name = tokens[keyword];
        const Token& at = tokens[keyword - 1];
        if (objective_c_word(dialect, at, name) &&
            (name.text == "interface" || name.text == "implementation" || name.text == "protocol")) {
            return keyword + 1 < index && tokens[keyword + 1].is(TokenKind::Identifier);
        }
        if (!in_head(name)) {
            return false;
        }
    }
    return false;
}

} // namespace cppl::frontend::detail
