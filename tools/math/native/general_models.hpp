#pragma once
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <functional>
#include <map>
#include <optional>
#include <tuple>

namespace math::general {
enum class Op { Literal, Infix, Call, Unary, Negation, ProjectOrder };
struct Model {
    Op op;
    string name;
    size_t left;
    size_t right{};
};
std::optional<Model> operation(const Law& law, const Node& n);
struct Observations {
    size_t scope;
    std::map<std::tuple<string, string, string>, string> names{};
    Strings prefixes{};
    string introduce(const string& operation, const string& a, const string& b = {});
    string wrap(string prop, size_t index) const;
};
string additional(const Law& law, const Node& n, size_t level, Observations* graph,
                  const std::function<string(size_t)>& term);
} // namespace math::general
