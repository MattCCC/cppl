#include "commands.hpp"
#include "cppl/json/json.hpp"
#include "io.hpp"
#include "review.hpp"

#include <algorithm>
#include <exception>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace math {
namespace {
using namespace review;
string origin(const string& id) {
    if (!id.starts_with("List.") || id.starts_with("List.rocq_"))
        return {};
    string name = id.substr(5);
    if (name.starts_with("array_nat_"))
        return "array_" + name.substr(10);
    bool natural = name.starts_with("natural_");
    if (!natural && !name.starts_with("qualified_"))
        return name;
    string result;
    const string codes = "dupa", escapes = "._'@", hexes = "0123456789abcdef";
    for (size_t i = natural ? 8 : 10; i < name.size(); ++i) {
        if (name[i] == '_' && i + 1 < name.size()) {
            auto n = codes.find(name[i + 1]);
            if (natural && n != string::npos) {
                result += escapes[n];
                ++i;
                continue;
            }
            if (!natural && i + 2 < name.size()) {
                auto a = hexes.find(name[i + 1]), b = hexes.find(name[i + 2]);
                if (a != string::npos && b != string::npos) {
                    result += static_cast<char>(16 * a + b);
                    i += 2;
                    continue;
                }
            }
        }
        result += name[i];
    }
    return result;
}
using Env = std::map<string, bool>;
bool value(const Expr& t, Env& env, size_t depth = 0) {
    if (t.leaf())
        return env.at(t.op);
    if (t.is("forallbool") || t.is("existsbool")) {
        auto slot = "#bound" + std::to_string(depth);
        env[slot] = false;
        bool lo = value(t[0], env, depth + 1);
        env[slot] = true;
        bool hi = value(t[0], env, depth + 1);
        env.erase(slot);
        return t.is("forallbool") ? (lo && hi) : (lo || hi);
    }
    bool a = value(t[0], env, depth);
    if (t.is("!"))
        return !a;
    bool b = value(t[1], env, depth);
    if (t.is("&&"))
        return a && b;
    if (t.is("||"))
        return a || b;
    if (t.is("=="))
        return a == b;
    if (t.is("!="))
        return a != b;
    if (t.is("<"))
        return a < b;
    if (t.is(">"))
        return a > b;
    if (t.is(">="))
        return a >= b;
    if (t.is("<=") || t.is("==>"))
        return a <= b;
    if (t.is("?"))
        return a ? b : value(t[2], env, depth);
    throw std::runtime_error("boolean operator");
}
string bool_filter(const Parsed& p) {
    if (p.types.size() > 8 || std::any_of(p.types.begin(), p.types.end(), [](auto& v) { return v.second != "bool"; }))
        return "domain";
    Env env{{"true", true}, {"false", false}};
    auto premises = p.conditional ? conjunctions(p.statement[0]) : std::vector<Expr>{};
    std::set<size_t> needed;
    size_t witnesses = 0;
    for (size_t i = 0; i < (size_t{1} << p.types.size()); ++i) {
        for (size_t j = 0; j < p.types.size(); ++j)
            env[p.types[j].first] = ((i >> j) & 1) != 0;
        size_t count = 0, last = 0;
        for (size_t j = 0; j < premises.size(); ++j)
            if (!value(premises[j], env)) {
                ++count;
                last = j;
            }
        if (!count) {
            check(value(p.goal, env), "Boolean counterexample");
            ++witnesses;
        } else if (count == 1 && !value(p.goal, env))
            needed.insert(last);
    }
    if (!witnesses)
        return "impossible";
    if (witnesses == 1)
        return "single-assignment";
    return needed.size() == premises.size() ? "" : "redundant";
}
bool constant_count(const Expr& t) {
    auto zero = [](const Expr& e) {
        return e.is("@N") && e[0].is("0");
    };
    auto empty = [&](const Expr& e) {
        return e.is("<") && zero(e[0]) && zero(e[1]);
    };
    return (t.is("<=") && zero(t[0])) || (t.is("==>") && (empty(t[0]) || (t[1].is("!") && empty(t[1][0]))));
}
bool eligible(const Parsed& p, const string& id, const string& law, const string& v) {
    if (p.goal.uses(v))
        return true;
    if (!p.statement.is("==>"))
        return false;
    auto& h = p.statement[0];
    auto count = h.uses(v);
    if (count > 1 || (count && (law.find("contains(") != string::npos || law.find("exists (") != string::npos)))
        return true;
    if (id.starts_with("Fin.") && v.starts_with('n') && digits(v.substr(1)) &&
        law.find_first_of("?%") != string::npos) {
        for (auto& c : conjunctions(h))
            if (c.is("<") && c[0].op.starts_with('i') && digits(c[0].op.substr(1)) && p.goal.uses(c[0].op) &&
                c[1].uses(v))
                return true;
    }
    return false;
}
struct Review {
    string mode;
    Set names, sources, intervals, projected;
    std::map<string, string> seen, existing, structural;
    std::map<string, size_t> counts;
    Strings order;
    // Review only. A Law with extra hypotheses is redundant if an earlier
    // declaration already covers its conclusion. Never emit a subset.
    string covered(const Parsed& p) const {
        const auto hypotheses = conjunctions(p.statement[0]);
        if (hypotheses.size() > 8)
            return {};
        const size_t all = (size_t{1} << hypotheses.size()) - 1;
        auto copy = p;
        for (size_t mask = 0; mask < all; ++mask) {
            Expr premise;
            for (size_t i = 0; i < hypotheses.size(); ++i) {
                if (mask & (size_t{1} << i))
                    premise = premise.op.empty() ? hypotheses[i] : Expr{"&&", {premise, hypotheses[i]}};
            }
            copy.conditional = mask != 0;
            copy.statement = mask ? Expr{"==>", {premise, p.goal}} : p.goal;
            // A dropped guard can be the only occurrence of a variable.
            // Compare just the free parameters of this diagnostic view.
            // Never mutate the original statement or its binders.
            copy.types = p.types;
            std::erase_if(copy.types, [&](const auto& binding) { return !copy.statement.uses(binding.first); });
            auto match = seen.find(signature(copy).key);
            if (match != seen.end())
                return match->second;
        }
        return {};
    }
    void inspect(const string& source, const string& id, const string& law, bool published) {
        auto record = [&](const string& reason, const string& target = "-") {
            if (++counts[reason] == 1)
                order.push_back(reason);
            if (mode == "--decisions" || mode == "--recover")
                std::cout << source << '\t' << id << '\t' << reason << '\t' << target << '\n';
        };
        auto from = origin(id);
        if (published && !from.empty())
            check(sources.insert(from).second, "repeated List declaration " + from);
        Parsed p;
        Signature s;
        string interval, view;
        try {
            p = parse(law);
            s = signature(p);
            if (id.starts_with("IntervalInt.") || id.starts_with("GenericInt.ext_Set_d") ||
                id.starts_with("GenericInt.ext_Finset_d") || id.starts_with("GenericNat.ext_Set_d") ||
                id.starts_with("GenericNat.ext_Finset_d")) {
                string other = law;
                for (size_t i = other.find("@N"); i != string::npos; i = other.find("@N", i + 2))
                    other[i + 1] = 'Z';
                interval = signature(parse(other)).key;
            }
        } catch (const std::runtime_error& e) {
            if (published)
                throw std::runtime_error(id + " " + e.what());
            return record(e.what());
        }
        auto& key = s.key;
        if (published && mode == "--audit") {
            auto shape = signature(p, true).key;
            if (structural.contains(shape))
                std::cerr << "same-form\t" << structural.at(shape) << '\t' << p.name << '\n';
            else if (existing.contains(key))
                std::cerr << "possible-duplicate\t" << existing.at(key) << '\t' << p.name << '\n';
            else
                existing[key] = p.name;
            structural[shape] = p.name;
        }
        if (!published) {
            if (names.contains(p.name))
                return record("published", id);
            if (sources.contains(from))
                return record("same-source");
            if (intervals.contains(interval))
                return record("interval-variant");
            if (s.trivial)
                return record("reflexive");
            if (id.starts_with("List.multiset_") && constant_count(p.goal))
                return record("constant-count");
            if (seen.contains(key))
                return record("equivalent", seen.at(key));
            if ((mode == "--recover" || p.name.starts_with("Rocq_")) && p.conditional) {
                for (const auto& premise : conjunctions(p.statement[0]))
                    if (premise == p.goal)
                        return record("premise-copy");
                if (auto match = covered(p); !match.empty())
                    return record("restricted", match);
            }
            if (id.starts_with("List.multiset_") || id.starts_with("List.vector_")) {
                auto c = collection(p);
                if (!c)
                    return record("projection");
                auto simple = signature(*c);
                if (simple.trivial)
                    return record("projection");
                if (seen.contains(simple.key) || projected.contains(simple.key))
                    return record("same-projection");
                view = simple.key;
            }
            if (id.starts_with("GenericBool.")) {
                auto skip = bool_filter(p);
                if (!skip.empty())
                    return record(skip);
            }
            for (auto& v : p.types)
                if (!eligible(p, id, law, v.first))
                    return record("premise-only");
        }
        // Compute all derived keys before registering any of them. A
        // bounded comparison can fail even when the full key was cheap.
        Strings consequences;
        if (p.goal.is("&&") && p.goal[0].is("==>") && p.goal[1].is("==>")) {
            for (const auto& part : p.goal.args) {
                auto copy = p;
                copy.statement = p.conditional ? Expr{"==>", {p.statement[0], part}} : part;
                copy.conditional = true;
                consequences.push_back(signature(copy).key);
            }
        }
        if (!view.empty())
            projected.insert(view);
        names.insert(p.name);
        if (!interval.empty())
            intervals.insert(interval);
        if (!from.empty())
            sources.insert(from);
        seen[key] = id;
        for (const auto& consequence : consequences)
            seen[consequence] = id;
        if (!published) {
            record("review");
            if (mode != "--decisions" && mode != "--recover")
                std::cout << source << '\t' << id << '\n';
        }
    }
};
} // namespace
void shortlist(const Strings& args) {
    check(args.size() >= 2 && args.size() <= 4, "shortlist BASE REVIEW [LOCAL [--audit|--decisions|--recover]]");
    Review r;
    if (args.size() == 4) {
        r.mode = args[3];
        check(r.mode == "--audit" || r.mode == "--decisions" || r.mode == "--recover", "shortlist mode");
    }
    if (args.size() >= 3)
        rows(args[2], [&](auto& line) { r.inspect("", line.substr(0, line.find('(')), line, true); });
    for (size_t i = 0; i < 2; ++i)
        rows(args[i], [&](auto& line) {
            auto row = split(line);
            check(row.size() == 2 + i, "review row");
            try {
                r.inspect(i ? row[0] : "", row[i], row[i + 1], !i);
            } catch (const std::runtime_error& error) {
                if (!i || string_view(error.what()) != "arity")
                    throw;
                if (++r.counts["arity"] == 1)
                    r.order.emplace_back("arity");
                if (r.mode == "--decisions" || r.mode == "--recover")
                    std::cout << row[0] << '\t' << row[1] << "\tarity\t-\n";
            }
        });
    Strings items;
    for (auto& key : r.order)
        items.push_back(cppl::json::Value(key).dump() + ":" + std::to_string(r.counts.at(key)));
    std::cerr << "{" << join(items, ",") << "}\n";
}
} // namespace math
