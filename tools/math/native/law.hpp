#pragma once
#include "cppl/json/json.hpp"
#include "io.hpp"

#include <cstddef>
#include <functional>
#include <string>
#include <string_view>
#include <vector>
namespace math {
namespace json = cppl::json;
struct Node {
    string kind, token, tag;
    std::vector<size_t> args;
    size_t operator[](size_t i) const {
        return args.at(i);
    }
    bool product() const;
    bool binds() const {
        return product() || kind == "let" || kind == "lambda";
    }
    size_t index() const {
        return number(string_view(token).substr(2));
    }
};
struct Binder {
    string role, token;
    size_t domain;
};
struct Law {
    size_t root{}, result{};
    std::vector<Binder> binders;
    string sort;
    std::vector<Node> nodes;
    Set gaps;
    const Node& operator[](size_t i) const {
        return nodes.at(i);
    }
    const string& raw(size_t i) const {
        return nodes.at(i).token;
    }
    string syntax() const;
};
struct Draft {
    string text;
    Set missing;
};
struct Record {
    string source, name, origin, types, bodies;
    Law law;
    Draft draft;
    string key() const {
        return source + "\t" + name;
    }
    string serialize() const;
    string original() const;
};
string bare(const string& token);
Law lower(const string& syntax, const string& source, const string& origin, const string& roles, const string& sort);
Record parse_record(string_view text);
Draft emit(const Record& record);
string surface(const Record& record);
string display(const Record& record, Set* slots = nullptr);
void corpus(const Path& run, const std::function<void(const Record&)>& fn);
void build(const Strings& args);
void take(const Strings& args);
void test(const Strings& args);
void profile(const Strings& args);
void scan(const Strings& args);
void details(const Strings& args);
void terms(const Strings& args);
} // namespace math
