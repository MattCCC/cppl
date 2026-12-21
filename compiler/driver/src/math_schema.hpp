#pragma once

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
struct Error final : std::runtime_error {
    std::size_t line;
    std::size_t offset;
    Error(std::size_t at, const std::string& message, std::size_t byte = std::string_view::npos)
        : std::runtime_error(message),
          line(at),
          offset(byte) {}
};
enum class Form : std::uint8_t {
    Name,
    Number,
    Type,
    List,
    Binder,
    Apply,
    Member,
    Unary,
    Binary,
    Conditional,
    Lambda,
    Family,
    Forall,
    Exists,
    Match,
    Arm,
    Definition,
    Quotient,
    Lift,
    Structure,
    Inductive,
    Schema,
    Instantiate
};
struct Node {
    Form form;
    std::string text;
    std::size_t line;
    std::vector<Node> parts{};
    std::size_t height{1};
    void add(Node child) {
        if (child.height >= 64)
            throw Error(line, "math syntax nesting limit");
        if (child.height >= height)
            height = child.height + 1;
        parts.push_back(std::move(child));
    }
    const Node& operator[](std::size_t i) const {
        return parts.at(i);
    }
};
[[nodiscard]] bool keyword(std::string_view word);
[[nodiscard]] Node parse(std::string_view input);
[[nodiscard]] Node parse_argument(std::string_view input);
[[nodiscard]] std::string elaborate(const Node& unit);
// Public Laws always require a general proof. elaborate() is the offline
// candidate expander and must never be used to verify a declaration.
[[nodiscard]] std::string general_law(const Node& law);
} // namespace cppl::driver::math
