#include "io.hpp"
#include "review.hpp"

#include <algorithm>
#include <map>
#include <string>
#include <utility>
#include <vector>

// Diagnostic keys only. Neither canonicalization nor a match authorizes a law.
namespace math::review {
namespace {
Expr negate(const Expr& t) {
    if (t.is("true") || t.is("false"))
        return {t.is("true") ? "false" : "true"};
    if (t.is("!"))
        return t[0];
    if (t.is("==") || t.is("!="))
        return {t.is("==") ? "!=" : "==", t.args};
    if (t.is("<") || t.is("<="))
        return {t.is("<") ? "<=" : "<", {t[1], t[0]}};
    return {"!", {t}};
}
struct Scalar {
    string carrier;
    Set nonzero{}, bounds{};
    bool zero(const Expr& t) const {
        return t.is("0") || (t.is(carrier) && t[0].is("0"));
    }
    void collect(const Expr& cond) {
        for (auto& h : conjunctions(cond)) {
            if ((h.is("!=") || h.is("<")) && zero(h[0]))
                nonzero.insert(h[1].key());
            if ((h.is("!=") || h.is(">")) && zero(h[1]))
                nonzero.insert(h[0].key());
            if (h.is("<=") || h.is("<"))
                bounds.insert(h[0].key() + "," + h[1].key());
        }
    }
    Expr visit(Expr t, bool natural) const {
        if (t.leaf())
            return t;
        if (!natural && t.is("?") && (t[0].is("==") || t[0].is("!="))) {
            auto& cmp = t[0];
            if (zero(cmp[0]) || zero(cmp[1])) {
                const auto& v = zero(cmp[1]) ? cmp[0] : cmp[1];
                auto& lit = v.is(carrier) ? v[0] : v;
                if (nonzero.contains(v.key()) || (digits(lit.op) && lit.op[0] != '0'))
                    return visit(t[cmp.is("==") ? 2 : 1], false);
            }
        }
        for (auto& child : t.args)
            child = visit(std::move(child), natural);
        auto& a = t[0];
        if (!natural && t.is("!"))
            return negate(a);
        if (t.args.size() < 2)
            return t;
        auto& b = t[1];
        if (t.is("&&") && a.is("==>") && b.is("==>") && a[0] == b[1] && a[1] == b[0])
            return {"==", a.args};
        if (natural) {
            if (t.is("<=") && a.is("+") && a[1].is("1"))
                return {"<", {a[0], b}};
            if (t.is("?") && a.is("<") && t[2].is("-") && b.is("@N") && b[0].is("0") && a.args == t[2].args &&
                bounds.contains(a[1].key() + "," + a[0].key()))
                return t[2];
            return t;
        }
        if (t.is(">") || t.is(">="))
            return {t.is(">") ? "<" : "<=", {b, a}};
        if (t.is("==") || t.is("!=")) {
            for (size_t i = 0; i < 2; ++i)
                if (t[i].is("true") || t[i].is("false"))
                    return t[i].is("true") == t.is("==") ? t[1 - i] : negate(t[1 - i]);
        }
        if (t.is("||") && (a == negate(b) || b == negate(a)))
            return {"true"};
        return t;
    }
};
using Labels = std::map<string, string>;
struct Canonical {
    const Parsed& p;
    Expr tree;
    bool strict;
    Signature result{};
    size_t probes = 0;
    string normalize(const Expr& t, const Labels& labels, bool& trivial) const {
        if (t.leaf()) {
            auto it = labels.find(t.op);
            return it == labels.end() ? t.op : it->second;
        }
        string op = t.op;
        Strings a;
        for (auto& child : t.args)
            a.push_back(normalize(child, labels, trivial));
        if (!strict) {
            if ((op == "@N" || op == "@Z") && (a[0] == "0" || a[0] == "1" || a[0] == "2"))
                return a[0];
            if ((op == "+" || op == "*") &&
                std::all_of(a.begin(), a.end(), [](auto& v) { return v.size() <= 6 && digits(v); })) {
                auto x = number(a[0]), y = number(a[1]);
                return std::to_string(op == "+" ? x + y : x * y);
            }
            if (op == "?" && a[1] == a[2])
                return a[1];
            if (op == "*" || op == "+") {
                for (size_t i = 0; i < 2; ++i)
                    if (a[i] == (op == "*" ? "1" : "0"))
                        return a[1 - i];
            }
            if (op == "<==>") {
                if (a[0] == a[1])
                    trivial = true;
                if (a[1] < a[0])
                    std::swap(a[0], a[1]);
            }
            if (op == "==>") {
                trivial |= a[0] == a[1];
                a[0] = a[0].starts_with("!( ") ? a[0].substr(3, a[0].size() - 4) : "!( " + a[0] + ")";
                op = "||";
            }
            if (op == "?" && (t[0].is("<") || t[0].is(">") || t[0].is("<=") || t[0].is(">=")) &&
                normalize(t[0][0], labels, trivial) == a[1] && normalize(t[0][1], labels, trivial) == a[2]) {
                if (a[2] < a[1])
                    std::swap(a[1], a[2]);
                return (t[0].op[0] == '<' ? "min(" : "max(") + a[1] + "," + a[2] + ")";
            }
        }
        if (op == ">" || op == ">=") {
            std::swap(a[0], a[1]);
            op[0] = '<';
        }
        static const Set commutative{"==", "!=", "+", "*", "&&", "||", "&", "|", "^"};
        if (commutative.contains(op))
            std::sort(a.begin(), a.end());
        if (!strict) {
            if ((op == "<=" && a[0] == "0" && a[1].starts_with("@N")) ||
                (op == "<" && a[1] == "0" && a[0].starts_with("@N")))
                trivial = true;
            if ((op == "==" || op == "<=") && a[0] == a[1])
                trivial = true;
            if (op == "!" && a[0].starts_with("!( "))
                return a[0].substr(3, a[0].size() - 4);
            if (op == "==") {
                for (size_t i = 0; i < 2; ++i)
                    if (a[i] == "true")
                        return a[1 - i];
                for (size_t i = 0; i < 2; ++i)
                    if (a[i] == "false")
                        return "!( " + a[1 - i] + ")";
            }
            if (op == "!=")
                return "!( ==( " + join(a, ",") + "))";
        }
        return op + "( " + join(a, ",") + ")";
    }
    // Probes with tied placeholders never contribute triviality or a final key.
    void visit(Labels& labels, const Strings& left) {
        auto slot = std::to_string(p.types.size() - left.size());
        if (left.empty()) {
            auto k = normalize(tree, labels, result.trivial);
            if (result.key.empty() || k < result.key)
                result.key = std::move(k);
            return;
        }
        Strings tied;
        if (p.types.size() <= 6 || left.size() == 1)
            tied = left;
        else {
            string least;
            for (auto& v : left) {
                check(++probes <= 50000, "arity");
                bool ignored = false;
                labels[v] = p.type(v) + slot;
                auto probe = normalize(tree, labels, ignored);
                labels[v] = p.type(v) + "#";
                if (least.empty() || probe < least) {
                    least = probe;
                    tied.clear();
                }
                if (probe == least)
                    tied.push_back(v);
            }
        }
        for (auto& v : tied) {
            labels[v] = p.type(v) + slot;
            auto next = left;
            std::erase(next, v);
            visit(labels, next);
            labels[v] = p.type(v) + "#";
        }
    }
};
} // namespace
Signature signature(const Parsed& p, bool strict) {
    Canonical c{p, p.statement, strict};
    Labels labels;
    Strings vars;
    check(p.types.size() <= 12, "arity");
    for (auto& [v, ty] : p.types) {
        labels[v] = ty + "#";
        vars.push_back(v);
    }
    if (!strict && !p.types.empty()) {
        auto ty = p.types.front().second;
        if ((ty == "@N" || ty == "@Z") &&
            std::all_of(p.types.begin(), p.types.end(), [&](auto& b) { return b.second == ty; })) {
            Scalar s{ty};
            if (p.conditional && p.statement.is("==>"))
                s.collect(p.statement[0]);
            c.tree = s.visit(c.tree, false);
            if (c.tree.is("true"))
                return {"true", true};
            if (ty == "@N") {
                s.bounds.clear();
                if (p.conditional && c.tree.is("==>"))
                    s.collect(c.tree[0]);
                c.tree = s.visit(c.tree, true);
            }
        }
    }
    c.visit(labels, vars);
    return c.result;
}
} // namespace math::review
