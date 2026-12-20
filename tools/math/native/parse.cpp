#include "cppl/json/json.hpp"
#include "io.hpp"
#include "review.hpp"

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>
namespace math::review {
bool digits(string_view text) {
    return !text.empty() && text.find_first_not_of("0123456789") == string_view::npos;
}
string Expr::key() const {
    const auto name = cppl::json::Value(op).dump();
    if (leaf())
        return name;
    string text = "[" + name;
    for (const auto& part : args)
        text += "," + part.key();
    return text + "]";
}
size_t Expr::uses(const string& name) const {
    size_t count = op == name;
    for (auto& child : args)
        count += child.uses(name);
    return count;
}
string Parsed::type(const string& id) const {
    for (auto& [name, ty] : types)
        if (id == name)
            return ty;
    return {};
}
std::vector<Expr> conjunctions(const Expr& expr) {
    if (!expr.is("&&"))
        return {expr};
    auto left = conjunctions(expr[0]), right = conjunctions(expr[1]);
    left.insert(left.end(), right.begin(), right.end());
    return left;
}
namespace {
bool word(char c) {
    return c == '_' || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
}
const std::map<string, int> precedence{{"<->", 1}, {"->", 2}, {"||", 3}, {"&&", 4}, {"|", 5},  {"^", 6},  {"&", 7},
                                       {"==", 8},  {"!=", 8}, {"<", 9},  {">", 9},  {"<=", 9}, {">=", 9}, {"<<", 10},
                                       {">>", 10}, {"+", 11}, {"-", 11}, {"*", 12}, {"/", 12}, {"%", 12}};
Strings tokenize(string_view input) {
    Strings result;
    while (!input.empty()) {
        if (std::isspace(static_cast<unsigned char>(input[0]))) {
            input.remove_prefix(1);
            continue;
        }
        // Match formal arrows as whole tokens. The key is used only to
        // reject duplicates across archived and current mathematical units.
        if (input.starts_with("<==>") || input.starts_with("<->") || input.starts_with("==>")) {
            bool iff = input.front() == '<';
            result.emplace_back(iff ? "<->" : "->");
            input.remove_prefix(input.starts_with("<==>") ? 4 : 3);
            continue;
        }
        size_t len = 1;
        if (input.starts_with("Eq<@Seq<") || input.starts_with("Eq<@Map<") || input.starts_with("Eq<@Set<")) {
            auto pos = input.find(">>");
            check(pos != string_view::npos, "token");
            len = pos + 2;
        } else if (input.starts_with("@Seq<@N>") || input.starts_with("@Seq<@Z>"))
            len = 8;
        else if (input[0] == '@' || word(input[0])) {
            while (len < input.size() && word(input[len]))
                ++len;
        } else if (input.size() >= 2 && precedence.contains(string(input.substr(0, 2))))
            len = 2;
        result.emplace_back(input.substr(0, len));
        input.remove_prefix(len);
    }
    return result;
}
class Parser {
    const Parsed& law;
    Strings bound;
    Strings input;
    size_t pos = 0;
    string next() {
        check(pos < input.size(), "token");
        return input[pos++];
    }
    bool accept(const string& s) {
        if (pos < input.size() && input[pos] == s) {
            ++pos;
            return true;
        }
        return false;
    }
    void take(const string& s) {
        check(accept(s), "delimiter");
    }
    Expr atom(size_t depth) {
        check(depth < 128, "depth");
        string t = next();
        if (t == "forall" || t == "exists") {
            take("(");
            Strings sorts;
            do {
                auto sort = next(), id = next();
                check((sort == "@Z" || sort == "@N" || sort == "bool" || sort == "@Seq<@N>" || sort == "@Seq<@Z>") &&
                          !id.empty() && std::all_of(id.begin(), id.end(), word),
                      "quantifier");
                check(law.type(id).empty() && std::find(bound.begin(), bound.end(), id) == bound.end(), "shadowing");
                bound.push_back(id);
                sorts.push_back(sort);
            } while (accept(","));
            take(")");
            take("{");
            auto body = expr(depth + 1);
            take("}");
            bound.resize(bound.size() - sorts.size());
            return {t + join(sorts, ","), {std::move(body)}};
        }
        auto it = std::find(bound.begin(), bound.end(), t);
        if (it != bound.end())
            return {"#bound" + std::to_string(it - bound.begin())};
        if (!law.type(t).empty() || digits(t) || (t.ends_with('u') && digits(t.substr(0, t.size() - 1))) ||
            t == "true" || t == "false")
            return {t};
        if (t == "-")
            return {"neg", {atom(depth + 1)}};
        if (t == "!" || t == "~" || t == "@Z" || t == "@N" || t == "size")
            return {t, {atom(depth + 1)}};
        if (t == "contains" || t == "at" || t.starts_with("Eq<")) {
            take("(");
            auto a = expr(depth + 1);
            take(",");
            auto b = expr(depth + 1);
            take(")");
            return {t, {std::move(a), std::move(b)}};
        }
        check(t == "(", "token");
        auto body = expr(depth + 1);
        take(")");
        return body;
    }
    Expr expr(size_t depth, int min = 0) {
        auto left = atom(depth);
        size_t chain = 0;
        while (pos < input.size()) {
            auto p = precedence.find(input[pos]);
            if (p == precedence.end() || p->second < min)
                break;
            check(++chain < 128, "depth");
            const auto op = next();
            auto right = expr(depth + 1, p->second + (op != "->"));
            left = Expr{op, {std::move(left), std::move(right)}};
        }
        if (min == 0 && accept("?")) {
            auto yes = expr(depth + 1);
            take(":");
            auto no = expr(depth + 1);
            return {"?", {std::move(left), std::move(yes), std::move(no)}};
        }
        return left;
    }

  public:
    Parser(const Parsed& p, string_view text) : law(p), input(tokenize(text)) {}
    Expr parse() {
        auto root = expr(0);
        check(pos == input.size(), "trailing");
        return root;
    }
};
} // namespace
Parsed parse(const string& line) {
    check(line.size() <= 65536 && line.starts_with("law math_") && line.ends_with(';'), "syntax");
    size_t open = line.find('('), end = line.find(") ");
    check(open != string::npos && end != string::npos && open > 9 && end >= open + 1, "syntax");
    Parsed parsed;
    parsed.name = line.substr(9, open - 9);
    check(std::all_of(parsed.name.begin(), parsed.name.end(), word), "syntax");
    const auto params = line.substr(open + 1, end - open - 1);
    size_t start = 0, depth = 0;
    string arg;
    for (size_t j = 0; j <= params.size(); ++j) {
        if (j == params.size() || (params[j] == ',' && !depth)) {
            const auto pieces = split(arg, ' ');
            check(pieces.size() == 2 && !pieces[0].empty() && !pieces[1].empty() && parsed.type(pieces[1]).empty(),
                  "parameter");
            parsed.types.emplace_back(pieces[1], pieces[0]);
            arg.clear();
            if (j < params.size()) {
                check(j + 1 < params.size() && params[j + 1] == ' ', "parameter");
                ++j;
            }
            continue;
        }
        if (params[j] == '<')
            ++depth;
        if (params[j] == '>') {
            check(depth != 0, "parameter");
            --depth;
        }
        if (!depth || params[j] != ' ')
            arg += params[j];
    }
    check(!depth, "parameter");
    start = end + 2;
    const auto proves = line.find("proves ", start);
    check(proves != string::npos, "syntax");
    parsed.goal = Parser(parsed, string_view(line).substr(proves + 7, line.size() - proves - 8)).parse();
    parsed.conditional = proves != start;
    if (parsed.conditional) {
        check(line.compare(start, 8, "expects ") == 0 && proves > start + 8, "syntax");
        auto premise = Parser(parsed, string_view(line).substr(start + 8, proves - start - 9)).parse();
        parsed.statement = {"->", {std::move(premise), parsed.goal}};
    } else
        parsed.statement = parsed.goal;
    return parsed;
}
} // namespace math::review
