#include "interface_text.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

namespace cppl::artifact::detail {

// A byte a token may hold as itself. Everything else, the separator and the
// escape character included, is written as `%XX`.
bool plain(unsigned char byte) {
    return byte >= 0x21U && byte <= 0x7EU && byte != '%';
}

std::string encode(std::string_view text) {
    std::string encoded;
    encoded.reserve(text.size());
    for (const char character : text) {
        const auto byte = static_cast<unsigned char>(character);
        if (plain(byte)) {
            encoded.push_back(character);
            continue;
        }
        encoded.push_back('%');
        encoded.push_back(kUpperHex[static_cast<std::size_t>(byte >> 4U)]);
        encoded.push_back(kUpperHex[static_cast<std::size_t>(byte & 0x0FU)]);
    }
    return encoded;
}

std::optional<unsigned> digit_value(char character, std::string_view digits) {
    const std::size_t position = digits.find(character);
    if (position == std::string_view::npos) {
        return std::nullopt;
    }
    return static_cast<unsigned>(position);
}

// The one spelling `encode` gives a text: no raw byte that must be escaped, no
// escape of a byte that need not be, upper-case hex only, and never empty.
std::optional<std::string> decode(std::string_view token) {
    if (token.empty()) {
        return std::nullopt;
    }
    std::string decoded;
    decoded.reserve(token.size());
    for (std::size_t index = 0; index < token.size(); ++index) {
        const auto byte = static_cast<unsigned char>(token[index]);
        if (byte != '%') {
            if (!plain(byte)) {
                return std::nullopt;
            }
            decoded.push_back(token[index]);
            continue;
        }
        if (token.size() - index < 3) {
            return std::nullopt;
        }
        const std::optional<unsigned> high = digit_value(token[index + 1], kUpperHex);
        const std::optional<unsigned> low = digit_value(token[index + 2], kUpperHex);
        if (!high.has_value() || !low.has_value()) {
            return std::nullopt;
        }
        const auto value = static_cast<unsigned char>((*high << 4U) | *low);
        if (plain(value)) {
            return std::nullopt;
        }
        decoded.push_back(static_cast<char>(value));
        index += 2;
    }
    return decoded;
}

std::optional<source::Digest> parse_digest(std::string_view token) {
    source::Digest digest;
    if (token.size() != digest.bytes.size() * 2) {
        return std::nullopt;
    }
    for (std::size_t index = 0; index < digest.bytes.size(); ++index) {
        const std::optional<unsigned> high = digit_value(token[2 * index], kLowerHex);
        const std::optional<unsigned> low = digit_value(token[(2 * index) + 1], kLowerHex);
        if (!high.has_value() || !low.has_value()) {
            return std::nullopt;
        }
        digest.bytes[index] = static_cast<std::uint8_t>((*high << 4U) | *low);
    }
    return digest;
}

// A decimal with no sign, no leading zero and no more than a 32-bit value.
std::optional<std::uint32_t> parse_number(std::string_view token, std::uint32_t least) {
    constexpr std::size_t kMaxDigits = 10;
    if (token.empty() || token.size() > kMaxDigits || (token.size() > 1 && token.front() == '0')) {
        return std::nullopt;
    }
    std::uint64_t value = 0;
    for (const char character : token) {
        const std::optional<unsigned> digit = digit_value(character, kLowerHex.substr(0, 10));
        if (!digit.has_value()) {
            return std::nullopt;
        }
        value = (value * 10U) + *digit;
    }
    if (value > std::numeric_limits<std::uint32_t>::max() || value < least) {
        return std::nullopt;
    }
    return static_cast<std::uint32_t>(value);
}

// A text taken from the input, shortened and kept printable for a diagnostic.
std::string quoted(std::string_view text) {
    constexpr std::size_t kShown = 64;
    std::string shown;
    for (const char character : text.substr(0, kShown)) {
        const auto byte = static_cast<unsigned char>(character);
        shown.push_back(byte >= 0x20U && byte <= 0x7EU ? character : '?');
    }
    if (text.size() > kShown) {
        shown += "...";
    }
    return "'" + shown + "'";
}

std::unexpected<ParseError> malformed(std::string what, const Line& line) {
    return std::unexpected(ParseError{std::move(what), line.number});
}

std::expected<std::string, ParseError> text_field(const Line& line, std::size_t index) {
    std::optional<std::string> decoded = decode(line.fields[index]);
    if (!decoded.has_value()) {
        return malformed("'" + std::string(line.key()) + "' holds a field that is not canonically encoded", line);
    }
    return std::move(*decoded);
}

std::expected<source::Digest, ParseError> digest_field(const Line& line, std::size_t index) {
    const std::optional<source::Digest> digest = parse_digest(line.fields[index]);
    if (!digest.has_value()) {
        return malformed("'" + std::string(line.key()) + "' holds a malformed digest", line);
    }
    return *digest;
}

std::expected<std::uint32_t, ParseError> number_field(const Line& line, std::size_t index, std::uint32_t least) {
    const std::optional<std::uint32_t> number = parse_number(line.fields[index], least);
    if (!number.has_value()) {
        return malformed("'" + std::string(line.key()) + "' holds a malformed number", line);
    }
    return *number;
}

// Items of one kind are written in the byte order of their lines, each once.
std::expected<void, ParseError> in_order(std::string_view previous, const Line& line, std::string_view what) {
    if (!previous.empty() && !(previous < line.text)) {
        return malformed(std::string(what) + " are not in canonical order, or one is repeated", line);
    }
    return {};
}

std::expected<std::string, ParseError> single_text(Parser& parser, std::string_view key) {
    auto line = parser.take(key, 1);
    if (!line) {
        return std::unexpected(line.error());
    }
    return text_field(*line, 1);
}

} // namespace cppl::artifact::detail
