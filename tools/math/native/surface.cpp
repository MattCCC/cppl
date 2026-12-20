// Preserve qualified calls, implicit arguments and binders in open forms.
// These strings are diagnostic views and cannot authorize a concrete Law.
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <string>
#include <utility>
#include <vector>
namespace math {
namespace {
using std::to_string;
string symbol(const Law& law, size_t id) {
    const auto& n = law[id];
    const auto& h = n.kind == "apply" ? law[n[0]] : n;
    if (h.kind == "symbol" || h.kind == "inductive" || h.kind == "constructor" || h.kind == "project")
        return bare(h.token.substr(2));
    return h.kind;
}
string show(const Law& law, size_t root, Strings& scope) {
    struct Step {
        size_t id;
        size_t next{};
    };
    std::vector<Step> work{{root}};
    const bool opaque = law.gaps.contains("unsupported");
    const auto initial = scope.size();
    string out;
    while (!work.empty()) {
        const auto& n = law[work.back().id];
        const auto j = work.back().next++;
        if (n.binds()) {
            if (j == 0)
                out += "(" + n.kind + " x" + to_string(scope.size()) + " : ";
            if (j == n.args.size()) {
                check(scope.size() > initial, "surface scope");
                scope.pop_back();
                out += ')';
            } else {
                if (j + 1 == n.args.size()) {
                    scope.push_back("x" + to_string(scope.size()));
                    out += ", ";
                } else if (j)
                    out += " := ";
                work.push_back({n[j]});
                continue;
            }
        } else if (n.kind == "apply" || n.kind == "opaque" || n.kind == "project") {
            bool call = n.kind == "apply";
            if (!call && j == 0)
                out += n.token + "(";
            if (call && j == 1)
                out += '(';
            if (j == n.args.size())
                out += ')';
            else {
                if (j > static_cast<size_t>(call))
                    out += ", ";
                work.push_back({n[j]});
                continue;
            }
        } else if (n.kind == "ref") {
            const auto idx = n.index();
            out += !opaque && idx < scope.size() ? scope[scope.size() - idx - 1] : n.token;
        } else if (n.kind == "symbol" || n.kind == "number")
            out += n.token.substr(2);
        else if (n.kind == "sort")
            out += "Sort(" + n.token.substr(2) + ")";
        else {
            check(n.kind == "inductive" || n.kind == "constructor", "unsupported display node");
            out += n.token;
        }
        check(out.size() < 536870912, "surface size");
        work.pop_back();
    }
    return out;
}
} // namespace
string surface(const Record& r) {
    const auto& law = r.law;
    check(law.sort == "prop", "not a proposition");
    Strings scope, params, guards;
    for (const auto& b : law.binders) {
        const bool proof = b.role == "expects";
        string id = (proof ? "h" : "x") + to_string(scope.size());
        const auto text = show(law, b.domain, scope);
        if (proof)
            guards.push_back(id + " : (" + text + ")");
        else
            params.push_back(text + " " + id);
        scope.push_back(id);
    }
    const auto prefix = r.draft.text.substr(0, r.draft.text.find('('));
    return prefix + "(" + join(params, ", ") + ")" + (guards.empty() ? "" : " expects (" + join(guards, ", ") + ")") +
           " proves (" + show(law, law.result, scope) + ");";
}
string display(const Record& r, Set* slots) {
    const auto& t = r.draft.text;
    size_t pos = 0;
    string out;
    while (pos < t.size()) {
        size_t begin = t.find("{{", pos);
        out.append(t, pos, begin - pos);
        if (begin == string::npos)
            break;
        const auto end = t.find("}}", begin + 2);
        check(end != string::npos, "incomplete slot");
        auto key = t.substr(begin + 2, end - begin - 2);
        const auto colon = key.find(':');
        if (colon != string::npos)
            key.erase(0, colon + 1);
        auto name = symbol(r.law, number(key));
        if (slots)
            slots->insert(name);
        out += "{{" + name + "#" + key + "}}";
        pos = end + 2;
    }
    return out;
}
} // namespace math
