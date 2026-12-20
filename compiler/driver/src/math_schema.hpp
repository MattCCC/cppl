#pragma once

#include <cstddef>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::math {
struct Error final : std::runtime_error {
    std::size_t line;
    Error(std::size_t at, const std::string& message) : std::runtime_error(message), line(at) {}
};
enum class Form {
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
[[nodiscard]] Node parse(std::string_view input);
[[nodiscard]] std::string elaborate(const Node& unit);
[[nodiscard]] int run(int argc, const char* const* argv);
} // namespace cppl::driver::math
