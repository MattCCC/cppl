#pragma once
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <tuple>

namespace math::general {
enum class Op : std::uint8_t { Literal, Infix, Call, Unary, Negation, ProjectOrder };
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
using Render = std::function<string(size_t)>;
struct Projection {
    string model;
    size_t function, left, right;
};
string binary_model(const Law& l, const Node& n);
string binary_type(const Node& n, const string& op, const Render& type, const Render& term);
std::optional<Projection> binary_projection(const Law& l, const Node& n);
bool predicate_domain(const Law& l, size_t i);
string predicates(const Law& l, const Node& n, size_t depth, const Render& type, const Render& term);
} // namespace math::general
