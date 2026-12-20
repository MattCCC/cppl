#pragma once
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <functional>
#include <set>
#include <string>
#include <string_view>
#include <vector>

namespace math {
using std::size_t;
using std::string;
using std::string_view;
using Path = std::filesystem::path;
using Strings = std::vector<string>;
using Set = std::set<string>;
extern Path home;
void check(bool valid, const string& what);
size_t number(string_view text);
Strings split(string_view text, char separator = '\t');
string hex(string_view bytes);
string contents(const Path& file);
string digest(string_view bytes);
std::ofstream create(const Path& file);
void save(const Path& file, string_view bytes);
void rows(const Path& file, const std::function<void(const string&)>& fn);
void compressed(const Path& file, const std::function<void(string_view)>& fn);
string member(string_view data);
string inflate_member(string_view data);
template <class Range> string join(const Range& values, string_view separator) {
    string result;
    bool first = true;
    for (const auto& item : values) {
        if (!first)
            result += separator;
        first = false;
        result += item;
    }
    return result;
}
template <class Range> string csv(const Range& values) {
    return values.empty() ? "-" : join(values, ",");
}
} // namespace math
