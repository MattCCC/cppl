#pragma once

// The text layer of a verification interface (cppl/artifact/interface.hpp):
// how a field is encoded as one token, how a digest and a number are spelled,
// and the line reader every field of the format is read through. What a line
// means is interface.cpp's; this file knows only how lines and tokens are
// written.
//
// This header is a private implementation detail of cppl_artifact.

#include "cppl/artifact/interface.hpp"
#include "cppl/source/digest.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>

namespace cppl::artifact::detail {

inline constexpr std::string_view kUpperHex = "0123456789ABCDEF";
inline constexpr std::string_view kLowerHex = "0123456789abcdef";

// The most fields any line has:
// `runtime <line> <column> <file> <refinement> <predicate> <owner> <offset>`.
inline constexpr std::size_t kMaxFields = 8;

// A byte a token may hold as itself. Everything else, the separator and the
// escape character included, is written as `%XX`.
[[nodiscard]] bool plain(unsigned char byte);

[[nodiscard]] std::string encode(std::string_view text);

[[nodiscard]] std::optional<unsigned> digit_value(char character, std::string_view digits);

// The one spelling `encode` gives a text: no raw byte that must be escaped, no
// escape of a byte that need not be, upper-case hex only, and never empty.
[[nodiscard]] std::optional<std::string> decode(std::string_view token);

[[nodiscard]] std::optional<source::Digest> parse_digest(std::string_view token);

// A decimal with no sign, no leading zero and no more than a 32-bit value.
[[nodiscard]] std::optional<std::uint32_t> parse_number(std::string_view token, std::uint32_t least);

// A text taken from the input, shortened and kept printable for a diagnostic.
[[nodiscard]] std::string quoted(std::string_view text);

struct Line {
    std::size_t number = 0;
    std::string_view text;
    std::array<std::string_view, kMaxFields> fields{};
    std::size_t count = 0;

    [[nodiscard]] std::string_view key() const {
        return fields[0];
    }
};

// Reads the body one line at a time. Nothing is split up front, so memory does
// not grow with the number of lines an input has.
class Parser {
  public:
    Parser(std::string_view body, std::size_t first_number) : rest_(body), number_(first_number) {}

    [[nodiscard]] bool done() const {
        return rest_.empty();
    }

    // The next line, whatever its key, without consuming it.
    [[nodiscard]] std::expected<Line, ParseError> peek() const {
        const std::size_t end = rest_.find('\n');
        if (end == std::string_view::npos) {
            // The body is the text between the first and the checksum line, so
            // every line of it ends in a newline.
            return std::unexpected(ParseError{"a line is not terminated", number_});
        }
        if (end > kMaxLineBytes) {
            return std::unexpected(
                ParseError{"a line is longer than the " + std::to_string(kMaxLineBytes) + " bytes allowed", number_});
        }
        Line line;
        line.number = number_;
        line.text = rest_.substr(0, end);
        for (const char character : line.text) {
            const auto byte = static_cast<unsigned char>(character);
            if (byte < 0x20U || byte > 0x7EU) {
                return std::unexpected(ParseError{"a line holds a byte that must be escaped", number_});
            }
        }
        std::string_view remaining = line.text;
        while (true) {
            const std::size_t space = remaining.find(' ');
            const std::string_view field = remaining.substr(0, space);
            if (field.empty()) {
                return std::unexpected(ParseError{"a line has an empty field", number_});
            }
            if (line.count == kMaxFields) {
                return std::unexpected(ParseError{"a line has too many fields", number_});
            }
            line.fields[line.count++] = field;
            if (space == std::string_view::npos) {
                break;
            }
            remaining.remove_prefix(space + 1);
        }
        return line;
    }

    // The next line, which must have `key` and exactly `arity` fields after it.
    [[nodiscard]] std::expected<Line, ParseError> take(std::string_view key, std::size_t arity) {
        if (done()) {
            return std::unexpected(ParseError{"it ends where '" + std::string(key) + "' was expected", number_});
        }
        std::expected<Line, ParseError> line = peek();
        if (!line) {
            return line;
        }
        if (line->key() != key) {
            return std::unexpected(ParseError{
                "found " + quoted(line->key()) + " where '" + std::string(key) + "' was expected", line->number});
        }
        return consume(*line, arity);
    }

    // The next line when it has `key`; nothing, and nothing consumed, otherwise.
    [[nodiscard]] std::expected<std::optional<Line>, ParseError> take_if(std::string_view key, std::size_t arity) {
        if (done()) {
            return std::optional<Line>{};
        }
        std::expected<Line, ParseError> line = peek();
        if (!line) {
            return std::unexpected(line.error());
        }
        if (line->key() != key) {
            return std::optional<Line>{};
        }
        std::expected<Line, ParseError> taken = consume(*line, arity);
        if (!taken) {
            return std::unexpected(taken.error());
        }
        return std::optional<Line>{*taken};
    }

  private:
    // A line only views the text, so the one consumed is returned as a copy.
    std::expected<Line, ParseError> consume(const Line& line, std::size_t arity) {
        if (line.count != arity + 1) {
            return std::unexpected(ParseError{"'" + std::string(line.key()) + "' has " +
                                                  std::to_string(line.count - 1) + " fields, not " +
                                                  std::to_string(arity),
                                              line.number});
        }
        rest_.remove_prefix(line.text.size() + 1);
        ++number_;
        return line;
    }

    std::string_view rest_;
    std::size_t number_;
};

[[nodiscard]] std::unexpected<ParseError> malformed(std::string what, const Line& line);

[[nodiscard]] std::expected<std::string, ParseError> text_field(const Line& line, std::size_t index);

[[nodiscard]] std::expected<source::Digest, ParseError> digest_field(const Line& line, std::size_t index);

[[nodiscard]] std::expected<std::uint32_t, ParseError> number_field(const Line& line, std::size_t index,
                                                                    std::uint32_t least);

// Items of one kind are written in the byte order of their lines, each once.
[[nodiscard]] std::expected<void, ParseError> in_order(std::string_view previous, const Line& line,
                                                       std::string_view what);

[[nodiscard]] std::expected<std::string, ParseError> single_text(Parser& parser, std::string_view key);

} // namespace cppl::artifact::detail
