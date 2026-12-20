#pragma once
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <optional>

namespace math::general {
enum class Op { Literal, Infix, Call, Unary, Negation, ProjectOrder };
struct Model {
    Op op;
    string name;
    size_t left;
    size_t right{};
};
std::optional<Model> operation(const Law& law, const Node& n);
} // namespace math::general
