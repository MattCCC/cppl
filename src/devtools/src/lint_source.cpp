#include "lint_detail.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// The `//` comments of a source, for the suppression comments of `cppl-dev
// lint`. This is not a parser: it tells apart only what can hold the text
// `// cppl-lint:` without being a comment, which is a string, character or raw
// string literal, and a `/* */` comment, as translation phases 1 to 3 of the
// C++ standard separate them. A macro is no concern of it: the preprocessor
// removes comments before it expands anything, so no expansion makes one.
namespace cppl::devtools::lint::detail {

namespace {

bool identifier_character(char c) {
    // Bytes past ASCII are taken as part of a name, as UTF-8 identifiers are.
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' ||
           static_cast<unsigned char>(c) >= 0x80;
}

bool digit(char c) {
    return c >= '0' && c <= '9';
}

class Scanner {
  public:
    explicit Scanner(std::string_view source) : source_(source) {}

    std::vector<LineComment> comments() {
        std::vector<LineComment> out;
        std::size_t at = joined(0);
        while (at < source_.size()) {
            const char c = source_[at];
            const std::size_t after = joined(at + 1);
            if (c == '/' && peek(after) == '/') {
                at = line_comment(at, joined(after + 1), out);
            } else if (c == '/' && peek(after) == '*') {
                at = block_comment(joined(after + 1));
            } else if (c == '"' || c == '\'') {
                at = quoted(after, c);
            } else if (digit(c) || (c == '.' && digit(peek(after)))) {
                at = number(after);
            } else if (identifier_character(c)) {
                at = identifier(at);
            } else {
                at = after;
            }
        }
        return out;
    }

  private:
    [[nodiscard]] char peek(std::size_t at) const {
        return at < source_.size() ? source_[at] : '\0';
    }

    // The length of the line splice at `at`: a backslash, optional spaces and
    // tabs, then the end of the line. Zero when there is none.
    [[nodiscard]] std::size_t splice(std::size_t at) const {
        if (peek(at) != '\\') {
            return 0;
        }
        std::size_t end = at + 1;
        while (peek(end) == ' ' || peek(end) == '\t') {
            ++end;
        }
        if (peek(end) == '\r' && peek(end + 1) == '\n') {
            return end + 2 - at;
        }
        return peek(end) == '\n' ? end + 1 - at : 0;
    }

    // Where the character at or after `at` is, past any line splices.
    [[nodiscard]] std::size_t joined(std::size_t at) const {
        for (std::size_t length = splice(at); length != 0; length = splice(at)) {
            at += length;
        }
        return at;
    }

    // The line holding byte `at`. Called with increasing offsets.
    std::uint32_t line_of(std::size_t at) {
        for (; counted_ < at && counted_ < source_.size(); ++counted_) {
            if (source_[counted_] == '\n') {
                ++line_;
            }
        }
        return line_;
    }

    // From `//` at `start` to the end of its line, splices joining lines.
    std::size_t line_comment(std::size_t start, std::size_t at, std::vector<LineComment>& out) {
        LineComment comment;
        comment.line = line_of(start);
        while (at < source_.size() && source_[at] != '\n') {
            comment.text += source_[at];
            at = joined(at + 1);
        }
        if (!comment.text.empty() && comment.text.back() == '\r') {
            comment.text.pop_back();
        }
        out.push_back(std::move(comment));
        return at;
    }

    // Past the `*/` closing a comment that opened before `at`.
    [[nodiscard]] std::size_t block_comment(std::size_t at) const {
        while (at < source_.size()) {
            const std::size_t after = joined(at + 1);
            if (source_[at] == '*' && peek(after) == '/') {
                return after + 1;
            }
            at = after;
        }
        return at;
    }

    // Past the `quote` closing a literal that opened before `at`. A literal
    // left open ends with its line, as the compiler would report it.
    // Every position read here is past any line splice, so a backslash read is
    // an escape, and the character after it is taken as it is.
    [[nodiscard]] std::size_t quoted(std::size_t at, char quote) const {
        while (at < source_.size() && source_[at] != '\n') {
            const char c = source_[at];
            if (c == quote) {
                return at + 1;
            }
            at = joined(at + 1);
            if (c == '\\' && at < source_.size() && source_[at] != '\n') {
                at = joined(at + 1);
            }
        }
        return at;
    }

    // Past a preprocessing number begun before `at`, whose digit separators
    // are not the quotes of a character literal (`1'000`).
    [[nodiscard]] std::size_t number(std::size_t at) const {
        while (at < source_.size()) {
            const char c = source_[at];
            const std::size_t after = joined(at + 1);
            // An exponent takes its sign, and a separator the digit after it.
            const bool exponent =
                (c == 'e' || c == 'E' || c == 'p' || c == 'P') && (peek(after) == '+' || peek(after) == '-');
            const bool separator = c == '\'' && identifier_character(peek(after));
            if (exponent || separator) {
                at = joined(after + 1);
            } else if (identifier_character(c) || c == '.') {
                at = after;
            } else {
                break;
            }
        }
        return at;
    }

    // Past a name starting at `at`, and past the literal it prefixes when it
    // is an encoding or raw prefix written right before a quote.
    std::size_t identifier(std::size_t at) {
        std::string name;
        while (at < source_.size() && identifier_character(source_[at])) {
            name += source_[at];
            at = joined(at + 1);
        }
        if (peek(at) == '"' && (name == "R" || name == "u8R" || name == "uR" || name == "UR" || name == "LR")) {
            return raw(at);
        }
        return at;
    }

    // Past a raw string whose opening quote is at `quote`. Line splices are
    // not made inside one, so its text is read as written. One whose opening
    // is not well formed is read as an ordinary string.
    [[nodiscard]] std::size_t raw(std::size_t quote) const {
        constexpr std::size_t kLongestDelimiter = 16;
        const std::size_t open = source_.find('(', quote + 1);
        if (open == std::string_view::npos || open - quote - 1 > kLongestDelimiter) {
            return quoted(quote + 1, '"');
        }
        const std::string_view delimiter = source_.substr(quote + 1, open - quote - 1);
        if (delimiter.find_first_of(" \t\v\f\r\n\\)\"") != std::string_view::npos) {
            return quoted(quote + 1, '"');
        }
        const std::string closing = ")" + std::string(delimiter) + "\"";
        const std::size_t close = source_.find(closing, open + 1);
        return close == std::string_view::npos ? source_.size() : close + closing.size();
    }

    std::string_view source_;
    std::size_t counted_ = 0;
    std::uint32_t line_ = 1;
};

} // namespace

std::vector<LineComment> line_comments(std::string_view source) {
    return Scanner(source).comments();
}

} // namespace cppl::devtools::lint::detail
