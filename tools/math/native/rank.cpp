#include "commands.hpp"
#include "io.hpp"
#include "review.hpp"

#include <algorithm>
#include <iostream>
#include <map>
#include <string>
#include <utility>

// Ranking after review and replay only. Erasing a carrier here can only
// deprioritize a candidate. It never gives rise to a replacement statement.
namespace math {
namespace {
using review::Expr;
using Table = std::map<string, string>;
bool boolean(const Expr& t) {
    return t.is("true") || t.is("false");
}
Expr normalize(Expr t) {
    static const Table complement{{"==", "!="}, {"!=", "=="}, {"<", ">="}, {"<=", ">"}};
    static const Table units{{"+", "0"}, {"*", "1"}, {"&&", "true"}, {"||", "false"}};
    if (t.leaf())
        return t;
    for (auto& child : t.args)
        child = normalize(std::move(child));
    auto& a = t.args.at(0);
    if (t.is("@Z") || t.is("@N"))
        return a;
    if (t.is("!")) {
        if (a.is("!"))
            return a[0];
        if (boolean(a))
            return {a.is("true") ? "false" : "true"};
        if (complement.contains(a.op))
            return normalize({complement.at(a.op), a.args});
    }
    if (t.args.size() < 2)
        return t;
    auto& b = t.args.at(1);
    if (t.is(">") || t.is(">="))
        return {t.is(">") ? "<" : "<=", {b, a}};
    if (t.is("&&") && a.is("==>") && b.is("==>") && a[0] == b[1] && a[1] == b[0])
        return normalize({"==", a.args});
    if (t.is("==") || t.is("!=")) {
        if (boolean(a))
            std::swap(a, b);
        if (boolean(b))
            return t.is("==") == b.is("true") ? a : normalize({"!", {a}});
    }
    if (t.is("?")) {
        if (a.is("<") || a.is("<=")) {
            if (a[0] == b && a[1] == t[2])
                return {"min", {b, t[2]}};
            if (a[0] == t[2] && a[1] == b)
                return {"max", {b, t[2]}};
        }
        if (b == t[2])
            return b;
    }
    if (t.is("==>") && a.is("true"))
        return b;
    if (t.is("==>") && (a.is("false") || b.is("true")))
        return {"true"};
    if (a == b && (t.is("==") || t.is("<=") || t.is("==>")))
        return {"true"};
    if (t.is("!=") && a == b)
        return {"false"};
    if (auto it = units.find(t.op); it != units.end()) {
        if (a.is(it->second))
            return b;
        if (b.is(it->second))
            return a;
    }
    if (t.is("-") && b.is("0"))
        return a;
    if (t.is("*") && (a.is("0") || b.is("0")))
        return {"0"};
    if (t.is("&&") && (a.is("false") || b.is("false")))
        return {"false"};
    if (t.is("||") && (a.is("true") || b.is("true")))
        return {"true"};
    return t;
}
string key(const Expr& t, const Table& vars = {}) {
    static const Set comm{"==", "!=", "+", "*", "&&", "||", "max", "min", "&", "|", "^"};
    if (t.leaf())
        return vars.contains(t.op) ? vars.at(t.op) : t.op;
    Strings parts;
    for (auto& a : t.args)
        parts.push_back(key(a, vars));
    if (comm.contains(t.op))
        std::sort(parts.begin(), parts.end());
    return t.op + "(" + join(parts, ",") + ")";
}
bool has(const string& s, string_view part) {
    return s.find(part) != string::npos;
}
string inspect(Table& seen, const string& id, const string& law, bool published) {
    auto p = review::parse(law);
    if (p.types.size() > 5)
        return "domain";
    Strings vars;
    for (auto& [name, ty] : p.types) {
        if (ty != "@Z" && ty != "@N" && ty != "bool")
            return "domain";
        vars.push_back(name);
    }
    auto s = normalize(p.statement), g = normalize(p.goal);
    string signature;
    std::sort(vars.begin(), vars.end());
    do {
        Table labels;
        for (size_t i = 0; i < vars.size(); ++i)
            labels[vars[i]] = (p.type(vars[i]) == "bool" ? "b" : "n") + std::to_string(i);
        auto k = key(s, labels);
        if (signature.empty() || k < signature)
            signature = std::move(k);
    } while (std::next_permutation(vars.begin(), vars.end()));
    if (!published) {
        if (seen.contains(signature))
            return "similar\t" + seen.at(signature);
        auto plain = key(g);
        if (g.leaf() || s.is("true") || (s.is("==>") && s[0] == g))
            return "projection";
        if ((g.is("==") || g.is("<=") || g.is("==>")) && key(g[0]) == key(g[1]))
            return "projection";
        bool simple = !has(plain, "min(") && !has(plain, "max(") && plain.find_first_of("?%*/") == string::npos;
        if (vars.size() < 2 && simple)
            return "small";
        if (simple && plain.find_first_of("+&|") == string::npos && !has(plain, "-(") && !has(plain, "->("))
            return "order";
        if (id.starts_with("Pos.") || id.starts_with("Fin.") || id.starts_with("List.") || id.starts_with("Finset.") ||
            has(id, ".unfold_") || has(id, ".rewrite_") || has(id, ".ext_Lean") || has(id, ".ext_Mathlib"))
            return "specialization";
    }
    seen[signature] = id;
    return "review";
}
} // namespace
void screen_rank(const Strings& args) {
    check(args.size() == 4, "screen-rank RENDER SHORTLIST RESULTS REVIEW");
    Table seen, sampled;
    Set chosen;
    rows(args[1], [&](auto& line) { check(split(line).size() == 2 && chosen.insert(line).second, "shortlist row"); });
    rows(args[2], [&](auto& line) {
        auto fields = split(line);
        check(fields.size() >= 3 && sampled.emplace(fields[0] + "\t" + fields[1], fields[2]).second, "diagnostic row");
    });
    for (auto view : {"original", "translated"})
        rows(Path(args[0]) / view, [&](auto& line) {
            auto fields = split(line);
            check(fields.size() == 2, "base row");
            inspect(seen, fields[0], fields[1], true);
        });
    rows(args[3], [&](auto& line) {
        auto f = split(line);
        check(f.size() == 3, "review row");
        auto k = f[0] + "\t" + f[1];
        if (!chosen.erase(k))
            return;
        check(sampled.contains(k), "missing diagnostic " + f[1]);
        auto& status = sampled.at(k);
        std::cout << k << '\t' << (status == "sampled" ? inspect(seen, f[1], f[2], false) : status) << '\n';
    });
    check(chosen.empty(), "stale shortlist");
}
} // namespace math
