#pragma once
#include "io.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace math::review {
// Restricted offline review expressions. The compiler and checker only
// receive the original statements.
struct Expr {
    string op{};
    std::vector<Expr> args{};
    bool leaf() const {
        return args.empty();
    }
    const Expr& operator[](size_t i) const {
        return args.at(i);
    }
    bool is(const string& name) const {
        return op == name;
    }
    bool operator==(const Expr&) const = default;
    string key() const;
    size_t uses(const string& name) const;
};
struct Parsed {
    string name{};
    std::vector<std::pair<string, string>> types{};
    Expr goal{}, statement{};
    bool conditional{};
    string type(const string& id) const;
};
bool digits(string_view text);
Parsed parse(const string& line);
std::vector<Expr> conjunctions(const Expr& expr);
std::optional<Parsed> collection(const Parsed& law);
struct Signature {
    string key;
    bool trivial{};
};
Signature signature(const Parsed& law, bool strict = false);
} // namespace math::review
