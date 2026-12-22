// Extra diagnostic comparison after proof replay. No simplified expression
// is serialized as a Law or submitted to the proof driver.
#include "commands.hpp"
#include "io.hpp"
#include "review.hpp"

#include <algorithm>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace math {
namespace {
using review::Expr;
using review::Parsed;

bool number(const Expr& expression, string_view value) {
    if (expression.leaf())
        return expression.op == value;
    return (expression.is("@N") || expression.is("@Z")) && expression.args.size() == 1 && expression[0].op == value &&
           expression[0].leaf();
}

bool constant(const Expr& e) {
    return e.is("true") || e.is("false");
}

// Reduce only comparison keys. A match withholds the entire candidate,
// even if a discarded subexpression would carry a definedness obligation.
Expr reduce(Expr t) {
    for (auto& child : t.args)
        child = reduce(std::move(child));
    if (t.args.size() == 1 && t.is("!") && constant(t[0]))
        return {t[0].is("true") ? "false" : "true"};
    if (t.args.size() == 3 && t.is("?")) {
        if (constant(t[0]))
            return t[0].is("true") ? t[1] : t[2];
        if (t[1] == t[2])
            return t[1];
    }
    if (t.args.size() != 2)
        return t;
    const auto& a = t[0];
    const auto& b = t[1];
    if (a == b) {
        if (t.is("==") || t.is("<=") || t.is(">=") || t.is("==>"))
            return {"true"};
        if (t.is("!=") || t.is("<") || t.is(">"))
            return {"false"};
        if (t.is("&&") || t.is("||"))
            return a;
    }
    if (t.is("&&") || t.is("||")) {
        for (size_t i = 0; i < 2; ++i)
            if (constant(t[i]))
                return t[i].is("true") == t.is("&&") ? t[1 - i] : t[i];
    }
    if (t.is("==>")) {
        if (a.is("false") || b.is("true"))
            return {"true"};
        if (a.is("true"))
            return b;
    }
    if (t.is("==") || t.is("!=")) {
        if (constant(a) && constant(b))
            return {t.is("!=") ? "true" : "false"};
        if ((number(a, "0") && number(b, "1")) || (number(a, "1") && number(b, "0")))
            return {t.is("!=") ? "true" : "false"};
    }
    return t;
}

// Detect statements which simply repeat a premise after an equality
// identifies two free parameters. Bound slots have separate identifiers.
Expr identify(Expr e, const string& from, const string& to) {
    if (e.leaf() && e.op == from)
        e.op = to;
    for (auto& child : e.args)
        child = identify(std::move(child), from, to);
    return e;
}

bool restates(const Parsed& p) {
    if (!p.conditional)
        return false;
    auto premises = review::conjunctions(p.statement[0]);
    Expr goal = p.goal;
    for (auto& premise : premises) {
        if (premise.is("==") && premise[0].leaf() && premise[1].leaf()) {
            const string x = premise[0].op, y = premise[1].op;
            if (x != y && !p.type(x).empty() && p.type(x) == p.type(y)) {
                goal = identify(std::move(goal), x, y);
                for (auto& item : premises)
                    item = identify(std::move(item), x, y);
            }
        }
    }
    return std::find(premises.begin(), premises.end(), goal) != premises.end() || reduce(goal).is("true");
}

struct Comparison {
    std::map<string, string> seen, structural, published;
    void inspect(const string& id, const string& law, const string& source = {}) {
        auto p = review::parse(law);
        auto report = [&](string_view reason, string_view match = "-") {
            std::cout << source << '\t' << id << '\t' << reason << '\t' << match << '\t' << digest(law) << '\n';
        };
        // Compare both ways. A new biconditional can contain a whole
        // earlier one-way Law. Keep the upstream statement intact and
        // defer such overlaps instead of emitting the other half.
        if (source.empty()) {
            published.emplace(review::signature(p).key, id);
        } else if (p.goal.is("&&") && p.goal[0].is("==>") && p.goal[1].is("==>")) {
            for (const auto& direction : p.goal.args) {
                auto copy = p;
                copy.statement = p.conditional ? Expr{"==>", {p.statement[0], direction}} : direction;
                copy.conditional = true;
                if (auto match = published.find(review::signature(copy).key); match != published.end())
                    return report("covered-direction", match->second);
            }
        }
        const auto shape = review::signature(p, true).key;
        if (const auto match = structural.find(shape); !source.empty() && match != structural.end())
            return report("same-form", match->second);
        p.statement = reduce(std::move(p.statement));
        p.conditional = p.statement.is("==>");
        p.goal = p.conditional ? p.statement[1] : p.statement;
        const auto count = p.types.size();
        std::erase_if(p.types, [&](const auto& var) { return !p.statement.uses(var.first); });
        if (!source.empty()) {
            if (constant(p.goal) || p.types.empty() || count != p.types.size())
                return report("constant-projection");
            if (restates(p))
                return report("equality-copy");
        }
        const auto s = review::signature(p);
        if (!source.empty() && s.trivial)
            return report("reduced-identity");
        const auto [it, inserted] = seen.emplace(s.key, id);
        if (!source.empty() && !inserted)
            return report("reduced-match", it->second);
        structural.emplace(shape, id);
        if (!source.empty())
            report("candidate");
    }
};
} // namespace

// Bind scheduling to both the full seven-column declaration (including
// its proof edges) and exact C++L text. This is not a cache of proofs.
void batch_keys(const Strings& args) {
    check(args.size() >= 3, "batch-keys POOL CANDIDATES D1...");
    std::map<string, string> originals, keys;
    rows(args[0], [&](const string& line) {
        const auto row = split(line);
        check(row.size() == 5, "invalid origin row");
        const string source = row[0] == "lean" ? "lean" : "rocq";
        const string key = row[0] + "\t" + row[1];
        check(originals.emplace(source + "\t" + row[2], key).second, "repeated original");
    });
    for (size_t i = 2; i < args.size(); ++i)
        rows(args[i], [&](const string& line) {
            const auto row = split(line);
            check(row.size() == 7 && row[0] == "D1", "invalid original");
            if (const auto it = originals.find(row[1] + "\t" + row[2]); it != originals.end())
                check(keys.emplace(it->second, digest(line)).second, "repeated target");
        });
    check(keys.size() == originals.size(), "missing declaration");
    rows(args[1], [&](const string& line) {
        const auto row = split(line);
        check(row.size() == 3, "invalid candidate");
        const auto key = row[0] + "\t" + row[1];
        const auto it = keys.find(key);
        check(it != keys.end(), "missing or repeated candidate " + key);
        std::cout << key << '\t' << it->second << '\t' << digest(row[2]) << '\n';
        keys.erase(it);
    });
    check(keys.empty(), "missing candidate");
}

void curate(const Strings& args) {
    check(args.size() == 4, "curate ORIGINAL TRANSLATED LOCAL REVIEW");
    Comparison comparison;
    for (size_t i = 0; i < 2; ++i)
        rows(args[i], [&](const string& line) {
            auto f = split(line);
            check(f.size() == 2, "invalid library row");
            comparison.inspect(f[0], f[1]);
        });
    rows(args[2], [&](const string& line) { comparison.inspect(line.substr(0, line.find('(')), line); });
    rows(args[3], [&](const string& line) {
        auto f = split(line);
        check(f.size() == 3 && !f[0].empty(), "invalid review row");
        comparison.inspect(f[1], f[2], f[0]);
    });
}
} // namespace math
