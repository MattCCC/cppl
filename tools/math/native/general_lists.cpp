// SPEC: SCHEMA-029..031,042,044,052,056. A list is an ordered finite
// sequence. Equality and pairwise relations observe original positions.
#include "general.hpp"
#include "general_collections.hpp"
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <string>

namespace math::general {
string Collections::sequenceType(size_t i) const {
    try {
        const auto& n = law[i];
        need(n.token == "a:1");
        const auto a = carrier(n[1], scope.size());
        need(app(i, a.at("List"), 1));
        return "@Seq<" + a.type + ">";
    } catch (const Unsupported&) {
        return {};
    }
}

class Collections::Sequence {
    const Collections& c;
    const Law& l;
    const size_t depth;
    size_t fuel = 128;
    const string suffix;

    Carrier element(size_t i) const {
        return c.carrier(i, depth);
    }
    Carrier listType(size_t i) const {
        need(l[i].token == "a:1");
        const auto a = element(l[i][1]);
        need(c.app(i, a.at("List"), 1));
        return a;
    }
    string argument(size_t i, const Carrier& a) const {
        const auto p = c.position(i, depth);
        const auto& b = c.scope[p];
        const auto type = domainOf(b);
        need(b.role == "parameter" && c.app(type, a.at("List"), 1) && c.carrier(l[type][1], p) == a);
        return b.name;
    }
    string item(size_t i, const Carrier& a) const {
        if (l[i].kind == "ref")
            return c.value(i, a);
        if (a.type == "@N")
            return c.natural(i, depth);
        need(a.type == "bool" && (l.raw(i) == "c:Bool.true" || l.raw(i) == "c:Bool.false"));
        return l.raw(i) == "c:Bool.true" ? "decide(true)" : "decide(false)";
    }
    static string read(const string& xs, const string& j, const string& x, const string& proof) {
        const auto inside = "(" + j + " < size(" + xs + "))";
        const auto value = "at(" + xs + ", " + j + ", " + proof + ")";
        return "(" + inside + " && (branch(" + inside + ", " + proof + ", " + value + ", " + x + ") == " + x + "))";
    }
    // With no position, render the length. Otherwise render xs[j]? = some x.
    // Every recursive step still checks the entire operation and all inputs.
    string render(size_t i, const Carrier& a, const string& j = {}, const string& x = {}) {
        need(fuel != 0 && j.size() <= 8192);
        --fuel;
        const bool length = j.empty();
        const auto& n = l[i];
        if (n.kind == "ref") {
            const auto xs = argument(i, a);
            return length ? "size(" + xs + ")" : read(xs, j, x, "readable" + suffix);
        }
        if (c.instance(i, a, "List.nil"))
            return length ? "@N(0)" : "false";
        if (c.app(i, a.at("List.cons"), 3)) {
            need(element(n[1]) == a);
            const auto y = item(n[2], a);
            if (length)
                return "(" + render(n[3], a) + " + @N(1))";
            const auto rest = render(n[3], a, "natSub(" + j + ", @N(1))", x);
            return "(((" + j + " == @N(0)) && (" + x + " == " + y + ")) || ((@N(0) < " + j + ") && " + rest + "))";
        }
        if (c.app(i, a.at("List.reverse"), 2)) {
            need(element(n[1]) == a);
            auto size = render(n[2], a);
            if (length)
                return size;
            const auto index = "natSub(natSub(" + size + ", @N(1)), " + j + ")";
            return "((" + j + " < " + size + ") && " + render(n[2], a, index, x) + ")";
        }
        if (n.token == "a:4" && bare(l.raw(n[0])) == "c:List.map") {
            const auto b = element(n[1]);
            need(c.app(i, "c:List.map@[" + b.level + "%2C%20" + a.level + "]", 4) && element(n[2]) == a);
            const auto f = c.unary(n[3], b, a);
            if (length)
                return render(n[4], b);
            const auto y = "preimageList" + std::to_string(i);
            return "exists (" + b.type + " " + y + "){(" + render(n[4], b, j, y) + " && (" + f + "(" + y + ") == " + x +
                   "))}";
        }
        const bool append = c.app(i, a.at("List.append"), 3);
        if (append)
            need(element(n[1]) == a);
        else {
            need(c.app(i, a.many("HAppend.hAppend", 3), 6) && listType(n[1]) == a && n[1] == n[2] && n[2] == n[3]);
            const auto& d = l[n[4]];
            need(c.app(n[4], a.at("instHAppendOfAppend"), 2) && d[1] == n[1] && c.instance(d[2], a, "List.instAppend"));
        }
        const auto left = n[append ? 2 : 5], right = n[append ? 3 : 6];
        const auto size = render(left, a);
        if (length)
            return "(" + size + " + " + render(right, a) + ")";
        const auto first = render(left, a, j, x);
        const auto rest = render(right, a, "natSub(" + j + ", " + size + ")", x);
        return "(" + first + " || ((" + size + " <= " + j + ") && " + rest + "))";
    }
    string member(size_t i, const Carrier& a, const string& x) {
        const auto j = "positionList" + suffix;
        return "exists (@N " + j + "){" + render(i, a, j, x) + "}";
    }
    string pairwise(size_t i, const string& op, const Carrier& a) {
        const auto& n = l[i];
        const bool distinct = op == "c:List.Nodup";
        const bool chain = op == "c:List.IsChain";
        need(c.app(i, op + "@[" + a.level + "]", distinct ? 2 : 3));
        const auto xs = n[distinct ? 2 : 3];
        const auto j = "earlier" + suffix, k = "later" + suffix;
        const auto x = "leftList" + suffix, y = "rightList" + suffix;
        const auto relation = distinct ? "(" + x + " != " + y + ")" : c.relationAt(n[2], a, x, y);
        const auto left = render(xs, a, j, x);
        const auto right = render(xs, a, chain ? "(" + j + " + @N(1))" : k, y);
        auto body = "(" + left + " ==> (" + right + " ==> " + relation + "))";
        if (!chain)
            body = "((" + j + " < " + k + ") ==> " + body + ")";
        const auto indices = chain ? j : j + ", @N " + k;
        return "forall (@N " + indices + ", " + a.type + " " + x + ", " + a.type + " " + y + "){" + body + "}";
    }

  public:
    explicit Sequence(const Collections& collections)
        : c(collections),
          l(c.law),
          depth(c.scope.size()),
          suffix(std::to_string(depth)) {}
    string observe(size_t i, const string& op) {
        const auto& n = l[i];
        need(n.args.size() >= 3);
        if (op == "c:Membership.mem") {
            const auto a = element(n[1]);
            need(c.app(i, a.many("Membership.mem", 2), 5) && listType(n[2]) == a &&
                 c.instance(n[3], a, "List.instMembership"));
            return member(n[4], a, item(n[5], a));
        }
        const auto x = "memberList" + suffix;
        if (op == "c:Eq" || op == "c:Ne") {
            const auto a = listType(n[1]);
            need(c.app(i, op + "@[" + a.up() + "]", 3));
            if (l[n[2]].kind == "ref" && l[n[3]].kind == "ref")
                return {}; // Direct sequence equality already checks the carrier.
            const auto j = "positionList" + suffix;
            const auto left = render(n[2], a, j, x), right = render(n[3], a, j, x);
            if (i == l.result && left == right && op == "c:Eq")
                throw Gap{"reflexive", i};
            const auto eq = "forall (@N " + j + ", " + a.type + " " + x + "){(" + left + " <==> " + right + ")}";
            return op == "c:Eq" ? eq : "(!" + eq + ")";
        }
        if (op == "c:HasSubset.Subset" || op == "c:List.Disjoint") {
            const bool subset = op == "c:HasSubset.Subset";
            const auto a = subset ? listType(n[1]) : element(n[1]);
            need(c.app(i, op + "@[" + a.level + "]", subset ? 4 : 3) &&
                 (!subset || c.instance(n[2], a, "List.instHasSubset")));
            const auto left = member(n[subset ? 3 : 2], a, x);
            const auto right = member(n[subset ? 4 : 3], a, x);
            if (i == l.result && left == right && subset)
                throw Gap{"reflexive", i};
            return "forall (" + a.type + " " + x + "){(" + left + " ==> " + (subset ? right : "(!" + right + ")") +
                   ")}";
        }
        const auto a = element(n[1]);
        if (op == "c:List.length") {
            need(c.app(i, a.at("List.length"), 2));
            return render(n[2], a);
        }
        need(op == "c:List.Nodup" || op == "c:List.Pairwise" || op == "c:List.IsChain");
        return pairwise(i, op, a);
    }
};

string Collections::sequenceObservation(size_t i) const {
    const auto& n = law[i];
    if (n.kind != "apply" || n.args.empty())
        return {};
    const auto op = bare(law.raw(n[0]));
    if (op != "c:Eq" && op != "c:Ne" && op != "c:Membership.mem" && op != "c:HasSubset.Subset" &&
        op != "c:List.Disjoint" && op != "c:List.length" && op != "c:List.Pairwise" && op != "c:List.IsChain" &&
        op != "c:List.Nodup")
        return {};
    try {
        return Sequence(*this).observe(i, op);
    } catch (const Unsupported&) {
        return {};
    }
}
} // namespace math::general
