#pragma once

#include <charconv>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>

// The vocabulary of case labels, shared by the generic parser, the projector and
// the generic case engine.
//
// A case label is written in one of two ways, and which one it is belongs to the
// representation, not to the syntax:
//
//   Expression  the label is an ordinary C++ expression naming a state, so
//               Clang resolves it and a provider says which case it denotes.
//               A scoped enumerator, `State::idle`, is one.
//   Keyword     the label is a name the representation reserves for a state
//               that has no C++ expression, so it is resolved by spelling
//               against the provider's own labels. `unnamed` is one.
//
// This header is deliberately free of any dependency: the parser must classify a
// label before any semantic information exists, and the generic engine must
// agree with it afterwards. Adding a representation that reserves a label adds
// it here, beside the provider that defines it.
namespace cppl::decomposition {

enum class LabelKind : std::uint8_t {
    Expression,
    Keyword,
};

// GRAMMAR.md 5.9. Only an integer-literal can index this formal label.
// Compare its value to the provider's index so different bases, separators
// and suffixes cannot create distinct arms for the same state (CASE-004).
[[nodiscard]] inline std::optional<std::size_t> alternative_index(std::string_view token) {
    int base = 10;
    if (token.starts_with("0x") || token.starts_with("0X")) {
        base = 16;
        token.remove_prefix(2);
    } else if (token.starts_with("0b") || token.starts_with("0B")) {
        base = 2;
        token.remove_prefix(2);
    } else if (token.starts_with('0')) {
        base = 8;
    }

    std::string digits;
    bool separated = false;
    while (!token.empty()) {
        const char c = token.front();
        if (c == '\'') {
            if (digits.empty() || separated) {
                return std::nullopt;
            }
            separated = true;
        } else if ((c >= '0' && c <= '9') || (base == 16 && ((c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')))) {
            digits.push_back(c);
            separated = false;
        } else {
            break;
        }
        token.remove_prefix(1);
    }
    if (digits.empty() || separated) {
        return std::nullopt;
    }
    if (token.starts_with('u') || token.starts_with('U')) {
        token.remove_prefix(1);
    } else if (token.ends_with('u') || token.ends_with('U')) {
        token.remove_suffix(1);
    }
    if (!token.empty() && token != "L" && token != "l" && token != "LL" && token != "ll" && token != "Z" &&
        token != "z") {
        return std::nullopt;
    }
    std::size_t value = 0;
    const auto* end = digits.data() + digits.size();
    const auto parsed = std::from_chars(digits.data(), end, value, base);
    if (parsed.ec != std::errc{} || parsed.ptr != end) {
        return std::nullopt;
    }
    return value;
}

// The labels representations reserve. Every one belongs to a provider and is
// documented with it; the parser only needs to know that they are not
// expressions. `true` and `false` are the two values of a `bool`, written as
// the literals.
inline constexpr std::string_view kReservedLabels[] = {
    // Scoped enumerations: the underlying values equal to no enumerator.
    "unnamed", "valueless", "none", "some", "value", "error", "null", "non_null", "components", "true", "false",
};

[[nodiscard]] constexpr LabelKind label_kind(std::string_view label) {
    if (label.starts_with("alternative<") && label.ends_with(">"))
        return LabelKind::Keyword;
    for (const std::string_view reserved : kReservedLabels) {
        if (label == reserved) {
            return LabelKind::Keyword;
        }
    }
    return LabelKind::Expression;
}

} // namespace cppl::decomposition
