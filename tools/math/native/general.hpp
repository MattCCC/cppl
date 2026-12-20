#pragma once
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <exception>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace math::general {
// A referenced declaration has a source identity, never an assumed
// interpretation. Only the separate publication pipeline can close it.
struct Symbol {
    size_t levels;
    string category, module, safety;
};
using Symbols = std::map<string, Symbol>;
struct Reference {
    string token;
    string kind;
};
struct Target {
    string statement;
    std::map<string, Reference> dependencies;
    Strings telescope;
    Set features;
};
struct Gap : std::exception {
    string reason;
    size_t node;
    Gap(string why, size_t index) : reason(std::move(why)), node(index) {}
    const char* what() const noexcept override {
        return reason.c_str();
    }
};
Target translate(const Law& law, const Strings& levels, const Symbols& symbols, string_view products);
string identifier(string_view name);
} // namespace math::general
