// SPEC: SCHEMA-004, SCHEMA-014, SCHEMA-021, SCHEMA-029, SCHEMA-052.
// Lean Set A is the predicate A -> Prop. No finite carrier is assumed.
// Only the exact dictionaries from Set.Defs and Set.Operations reduce.
#include "general.hpp"
#include "general_collections.hpp"
#include "general_models.hpp"
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <string>

namespace math::general {
namespace {
string quantifier(const string& kind, const string& type, const string& name, const string& p) {
    return kind + " (" + type + " " + name + "){" + p + "}";
}
} // namespace
bool predicate_domain(const Law& l, size_t i) {
    // Do not compare functions, pairs, proofs or subtype representatives.
    return l[i].kind == "ref" || l.raw(i) == "c:Nat" || l.raw(i) == "c:Int" || l.raw(i) == "c:Bool";
}

// In A → A → Prop the second domain is under one more binder.
Collections::Carrier Collections::relationCarrier(size_t domain, size_t depth) const {
    const auto& first = law[domain];
    need(first.product());
    const auto& second = law[first[1]];
    need(second.product() && law.raw(second[1]) == "u:0");
    const auto a = carrier(first[0], depth);
    if (law[first[0]].kind == "ref")
        need(law[second[0]].kind == "ref" && law[second[0]].index() == law[first[0]].index() + 1);
    else
        need(law.raw(second[0]) == law.raw(first[0]));
    return a;
}

string Collections::relationCall(size_t i, const Render& term) const {
    const auto& n = law[i];
    if (n.token != "a:2" || law[n[0]].kind != "ref")
        return {};
    try {
        const auto p = position(n[0], scope.size());
        const auto& b = scope[p];
        if (b.model != "binary-relation")
            return {};
        need(b.role == "function");
        const auto a = relationCarrier(domainOf(b), p);
        auto argument = [&](size_t k) {
            return law[k].kind == "ref" ? value(k, a) : term(k);
        };
        const auto x = argument(n[1]), y = argument(n[2]);
        return b.name + "(" + x + ", " + y + ")";
    } catch (const Unsupported&) {
        return {};
    }
}

// SCHEMA-042,044,052. Set A is the complete predicate space, including
// infinite sets. Observe nested expressions at the same element. Never
// enumerate a carrier or compare the syntax of two function values.
class Collections::Predicate {
    const Collections& c;
    const Law& l;
    const size_t depth;
    size_t fuel = 128;
    static string levels(const string& first, const string& second) {
        return "@[" + first + "%2C%20" + second + "]";
    }
    void spend() {
        need(fuel != 0);
        --fuel;
    }
    Carrier element(size_t i) const {
        return c.carrier(i, depth);
    }
    Carrier ordinary(size_t i, size_t context) const {
        if (c.app(i, "c:Fin", 1))
            return {"@Fin<" + c.natural(l[i][1], context) + ">", "0"};
        return c.carrier(i, context);
    }
    static string equal(const Carrier& a, const string& x, const string& y) {
        if (a.type.starts_with("@Fin<"))
            return "(value(" + x + ") == value(" + y + "))";
        return "(" + x + " == " + y + ")";
    }
    Carrier setType(size_t i) const {
        const auto& n = l[i];
        need(n.kind == "apply" && n.args.size() == 2);
        auto a = element(n[1]);
        need(c.app(i, a.at("Set"), 1));
        return a;
    }
    Carrier input(size_t ref, const Carrier& result) const {
        const auto p = c.position(ref, depth);
        const auto& b = c.scope[p];
        const auto& sig = l[domainOf(b)];
        need(b.role == "function" && sig.product() && result == c.carrier(sig[1], p + 1));
        return c.carrier(sig[0], p);
    }
    string point(size_t i, const Carrier& a) {
        spend();
        if (l[i].kind == "ref")
            return c.value(i, a);
        if (l[i].token == "a:4")
            return c.orderCall(i, a, false, fuel);
        if (l[i].token == "a:1" && l[l[i][0]].kind == "ref") {
            const auto arg = input(l[i][0], a);
            return c.unary(l[i][0], arg, a) + "(" + point(l[i][1], arg) + ")";
        }
        if (a.type == "@N")
            return c.natural(i, depth);
        need(a.type == "bool" && (l.raw(i) == "c:Bool.true" || l.raw(i) == "c:Bool.false"));
        return l.raw(i) == "c:Bool.true" ? "decide(true)" : "decide(false)";
    }
    string variable(size_t i, const Carrier& a, const string& x, bool predicate) const {
        const auto slot = c.position(i, depth);
        const auto& b = c.scope[slot];
        const auto d = domainOf(b);
        if (predicate)
            need(b.role == "function" && l[d].product() && c.carrier(l[d][0], slot) == a && l.raw(l[d][1]) == "u:0");
        else
            need(b.role == "parameter" && c.app(d, a.at("Set"), 1) && c.carrier(l[d][1], slot) == a);
        return b.name + "(" + x + ")";
    }
    string apply(size_t i, const Carrier& from, const Carrier& to, const string& x) {
        spend();
        const auto& n = l[i];
        if (n.kind == "ref") {
            const auto p = c.position(i, depth);
            const auto& slot = c.scope[p];
            const auto& sig = l[domainOf(slot)];
            need(slot.role == "function" && sig.product() && ordinary(sig[0], p) == from &&
                 ordinary(sig[1], p + 1) == to);
            return slot.name + "(" + x + ")";
        }
        if (c.app(i, "c:id@[" + from.up() + "]", 1) && ordinary(n[1], depth) == from && from == to)
            return x;
        need(n.kind == "apply" && n.args.size() == 6);
        const auto mid = ordinary(n[2], depth);
        need(c.app(i, "c:Function.comp@[" + from.up() + "%2C%20" + mid.up() + "%2C%20" + to.up() + "]", 5) &&
             ordinary(n[1], depth) == from && ordinary(n[3], depth) == to);
        return apply(n[4], mid, to, apply(n[5], from, mid, x));
    }
    // Nonempty and IsEmpty quantify over Sort u. Nontrivial takes Type u.
    // No implicit inhabitant, even for an abstract carrier or Fin 0.
    string cardinality(size_t i, const string& head) const {
        const auto& n = l[i];
        need(n.args.size() == 2);
        const auto a = ordinary(n[1], depth);
        const bool multiple = head == "c:Nontrivial";
        need(c.app(i, head + "@[" + (multiple ? a.level : a.up()) + "]", 1));
        const auto x = "member" + std::to_string(depth);
        const auto y = "another" + std::to_string(depth);
        if (head == "c:Nonempty")
            return quantifier("exists", a.type, x, "true");
        if (head == "c:IsEmpty")
            return quantifier("forall", a.type, x, "false");
        const auto eq = equal(a, x, y);
        const string kind = multiple ? "exists" : "forall";
        return quantifier(kind, a.type, x, quantifier(kind, a.type, y, multiple ? "(!" + eq + ")" : eq));
    }
    // SCHEMA-014,031,042. A finite enumeration witnesses only support.
    // Its order, length and multiplicities are never observable by the set.
    string finiteness(size_t i, const string& op) {
        const auto& n = l[i];
        const bool set = op == "c:Set.Finite" || op == "c:Set.Infinite";
        const bool infinite = op == "c:Set.Infinite" || op == "c:Infinite";
        need(n.args.size() == (set ? 3U : 2U));
        const auto a = element(n[1]);
        need(c.app(i, op + "@[" + (set ? a.level : a.up()) + "]", set ? 2 : 1));
        const auto suffix = std::to_string(depth);
        const auto xs = "enumeration" + suffix, x = "member" + suffix;
        const auto j = "position" + suffix, h = "inRange" + suffix;
        const auto valid = "(" + j + " < size(" + xs + "))";
        const auto read = "at(" + xs + ", " + j + ", " + h + ")";
        const auto item = "branch(" + valid + ", " + h + ", " + read + ", " + x + ")";
        auto support = quantifier("exists", "@N", j, "(" + valid + " && " + equal(a, item, x) + ")");
        if (set)
            support = "(" + at(n[2], a, x) + " <==> " + support + ")";
        const auto witness = quantifier("exists", "@Seq<" + a.type + ">", xs, quantifier("forall", a.type, x, support));
        return infinite ? "(!" + witness + ")" : witness;
    }
    string inverse(size_t i, const string& op) {
        const auto& n = l[i];
        const bool restricted = op.starts_with("c:Set.");
        const bool both = op == "c:Set.InvOn";
        const bool right = op == "c:Set.RightInvOn" || op == "c:Function.RightInverse";
        const auto a = ordinary(n[1], depth), b = ordinary(n[2], depth);
        const auto suffix = restricted ? levels(a.level, b.level) : levels(a.up(), b.up());
        need(c.app(i, op + suffix, both ? 6 : restricted ? 5 : 4));
        auto side = [&](bool back) {
            const auto& domain = back ? b : a;
            const auto& codomain = back ? a : b;
            const auto x = "point" + std::to_string(depth);
            const auto inner = apply(n[back ? 3 : 4], domain, codomain, x);
            auto body = equal(domain, apply(n[back ? 4 : 3], codomain, domain, inner), x);
            if (restricted)
                body = "(" + at(n[back && both ? 6 : 5], domain, x) + " ==> " + body + ")";
            return quantifier("forall", domain.type, x, body);
        };
        if (!both)
            return side(right);
        const auto left = side(false);
        return "(" + left + " && " + side(true) + ")";
    }
    string function(size_t i, const string& op) {
        const auto& n = l[i];
        const auto a = ordinary(n[1], depth);
        const auto x = "argument" + std::to_string(depth);
        const auto y = "other" + std::to_string(depth);
        const auto z = "target" + std::to_string(depth);
        if (op == "c:Function.Involutive") {
            need(c.app(i, op + "@[" + a.up() + "]", 2));
            const auto twice = apply(n[2], a, a, apply(n[2], a, a, x));
            return quantifier("forall", a.type, x, equal(a, twice, x));
        }
        if (op == "c:Function.IsFixedPt") {
            need(c.app(i, op + "@[" + a.level + "]", 3));
            const auto v = point(n[3], a);
            return equal(a, apply(n[2], a, a, v), v);
        }
        if (op == "c:Function.Commute" || op == "c:Function.Semiconj") {
            const bool same = op == "c:Function.Commute";
            const auto b = same ? a : ordinary(n[2], depth);
            const auto suffix = same ? "@[" + a.level + "]" : levels(a.level, b.level);
            need(c.app(i, op + suffix, same ? 3 : 5));
            const auto f = n[same ? 2 : 3];
            const auto left = apply(f, a, b, apply(n[same ? 3 : 4], a, a, x));
            const auto right = apply(n[same ? 3 : 5], b, b, apply(f, a, b, x));
            return quantifier("forall", a.type, x, equal(b, left, right));
        }
        const auto b = ordinary(n[2], depth);
        need(c.app(i, op + levels(a.up(), b.up()), 3));
        const auto fx = apply(n[3], a, b, x);
        const auto fy = apply(n[3], a, b, y);
        const auto unique = "(" + equal(b, fx, fy) + " ==> " + equal(a, x, y) + ")";
        auto inj = quantifier("forall", a.type, x, quantifier("forall", a.type, y, unique));
        auto surj = quantifier("forall", b.type, z, quantifier("exists", a.type, x, equal(b, fx, z)));
        if (op == "c:Function.Injective")
            return inj;
        if (op == "c:Function.Surjective")
            return surj;
        need(op == "c:Function.Bijective");
        return "(" + inj + " && " + surj + ")";
    }
    string image(size_t i, const Carrier& a, const string& x, const string& op) {
        const auto& n = l[i];
        const bool range = op == "c:Set.range";
        const bool inverse = op == "c:Set.preimage";
        need(n.args.size() == (range ? 4U : 5U));
        const auto from = element(n[range ? 2 : 1]);
        const auto to = element(n[range ? 1 : 2]);
        const auto suffix = range ? levels(to.level, from.up()) : levels(from.level, to.level);
        need(l.raw(n[0]) == op + suffix && (inverse ? from : to) == a);
        if (inverse)
            return at(n[4], to, apply(n[3], from, to, x));
        // A distinct source witness is bound inside each image, including
        // for nested images with the same carrier.
        const auto y = "source" + std::to_string(i);
        const auto eq = "(" + apply(n[3], from, to, y) + " == " + x + ")";
        const auto body = range ? eq : "(" + at(n[4], from, y) + " && " + eq + ")";
        return quantifier("exists", from.type, y, body);
    }
    static string compare(const string& relation, const string& x, const string& y) {
        return relation + "(" + x + ", " + y + ")";
    }
    string relation(size_t i, const Carrier& a, const string& x, const string& y) {
        spend();
        const auto& n = l[i];
        if (n.kind == "ref") {
            const auto p = c.position(i, depth);
            const auto& b = c.scope[p];
            need(b.role == "function" && b.model == "binary-relation" && c.relationCarrier(domainOf(b), p) == a);
            return compare(b.name, x, y);
        }
        if (n.token == "a:5" && bare(l.raw(n[0])) == "c:Function.onFun") {
            const auto b = element(n[2]);
            need(c.app(i, "c:Function.onFun@[" + a.up() + "%2C%20" + b.up() + "%2C%201]", 5) && element(n[1]) == a &&
                 l.raw(n[3]) == "u:0");
            const auto fx = apply(n[5], a, b, x), fy = apply(n[5], a, b, y);
            return relation(n[4], b, fx, fy);
        }
        if (c.app(i, "c:Function.swap@[" + a.up() + "%2C%20" + a.up() + "%2C%201]", 4)) {
            const auto& outer = l[n[3]];
            need(element(n[1]) == a && element(n[2]) == a && outer.kind == "lambda" && element(outer[0]) == a);
            auto slots = c.scope;
            slots.push_back({x, "parameter", {}, outer[0]});
            const auto& inner = l[outer[1]];
            need(inner.kind == "lambda" && Collections(l, slots).carrier(inner[0], depth + 1) == a &&
                 l.raw(inner[1]) == "u:0");
            return relation(n[4], a, y, x);
        }
        if (n.kind == "lambda") {
            // Instantiate only the two bound variables of the checked order
            // operation. A captured operand is not an eta expansion.
            const auto& inner = l[n[1]];
            need(element(n[0]) == a && inner.kind == "lambda");
            auto slots = c.scope;
            slots.push_back({x, "parameter", {}, n[0]});
            need(Collections(l, slots).carrier(inner[0], depth + 1) == a);
            slots.push_back({y, "parameter", {}, inner[0]});
            const auto& call = l[inner[1]];
            if (call.token == "a:3") {
                const Collections nested(l, slots);
                const bool eq = nested.app(inner[1], "c:Eq@[" + a.up() + "]", 3);
                need((eq || nested.app(inner[1], "c:Ne@[" + a.up() + "]", 3)) &&
                     nested.carrier(call[1], depth + 2) == a && l.raw(call[2]) == "v:1" && l.raw(call[3]) == "v:0");
                return "(" + x + (eq ? " == " : " != ") + y + ")";
            }
            need(call.token == "a:4" && l.raw(call[3]) == "v:1" && l.raw(call[4]) == "v:0");
            return Collections(l, slots).orderCall(inner[1], a, true, fuel);
        }
        if (c.app(i, "c:Eq@[" + a.up() + "]", 1) || c.app(i, "c:Ne@[" + a.up() + "]", 1)) {
            need(element(n[1]) == a);
            return "(" + x + (bare(l.raw(n[0])) == "c:Eq" ? " == " : " != ") + y + ")";
        }
        need(n.token == "a:2" && element(n[1]) == a);
        const auto& head = l.raw(n[0]);
        const bool reverse = head == a.at("GE.ge") || head == a.at("GT.gt");
        const bool strict = head == a.at("GT.gt") || head == a.at("LT.lt");
        need(reverse || strict || head == a.at("LE.le"));
        const auto order = c.orderField(n[2], a, strict ? "LT" : "LE", strict ? "Strict" : "");
        return reverse ? compare(order, y, x) : compare(order, x, y);
    }
    string related(size_t i, const string& op) {
        const auto& n = l[i];
        const auto a = element(n[1]);
        if (op == "c:AntisymmRel" || op == "c:CompRel" || op == "c:IncompRel") {
            need(c.app(i, op + "@[" + a.level + "]", 4));
            const auto x = point(n[3], a), y = point(n[4], a);
            const auto xy = relation(n[2], a, x, y), yx = relation(n[2], a, y, x);
            if (op == "c:IncompRel")
                return "((!" + xy + ") && (!" + yx + "))";
            return "(" + xy + (op == "c:CompRel" ? " || " : " && ") + yx + ")";
        }
        const auto x = "first" + std::to_string(depth);
        const auto y = "second" + std::to_string(depth);
        const auto z = "third" + std::to_string(depth);
        auto all = [&](const string& v, const string& body) {
            return quantifier("forall", a.type, v, body);
        };
        if (isRelationProperty(op)) {
            need(c.app(i, op + "@[" + a.up() + "]", 2));
            auto rel = [&](const string& u, const string& v) {
                return relation(n[2], a, u, v);
            };
            const auto xx = rel(x, x);
            auto refl = all(x, xx), irrefl = all(x, "(!" + xx + ")");
            if (op == "c:Reflexive" || op == "c:IsRefl" || op == "c:Std.Refl")
                return refl;
            if (op == "c:Irreflexive" || op == "c:IsIrrefl" || op == "c:Std.Irrefl")
                return irrefl;
            const auto xy = rel(x, y), yx = rel(y, x);
            auto both = [&](const string& body) {
                return all(x, all(y, body));
            };
            const auto eq = equal(a, x, y);
            auto symm = both("(" + xy + " ==> " + yx + ")");
            if (op == "c:Symmetric" || op == "c:IsSymm" || op == "c:Std.Symm")
                return symm;
            if (op == "c:IsAsymm" || op == "c:Std.Asymm")
                return both("(" + xy + " ==> (!" + yx + "))");
            auto anti = both("(" + xy + " ==> (" + yx + " ==> " + eq + "))");
            if (op == "c:IsAntisymm" || op == "c:Std.Antisymm")
                return anti;
            auto total = both("(" + xy + " || " + yx + ")");
            if (op == "c:IsTotal" || op == "c:Std.Total")
                return total;
            auto tri = both("(" + xy + " || (" + eq + " || " + yx + "))");
            if (op == "c:IsTrichotomous")
                return tri;
            const auto yz = rel(y, z), xz = rel(x, z);
            auto trans = both(all(z, "(" + xy + " ==> (" + yz + " ==> " + xz + "))"));
            if (op == "c:Transitive" || op == "c:IsTrans")
                return trans;
            if (op == "c:Equivalence")
                return "(" + refl + " && (" + symm + " && " + trans + "))";
            auto strict = "(" + irrefl + " && " + trans + ")";
            if (op == "c:IsStrictOrder")
                return strict;
            if (op == "c:IsStrictTotalOrder")
                return "(" + tri + " && " + strict + ")";
            auto pre = "(" + refl + " && " + trans + ")";
            if (op == "c:IsPreorder")
                return pre;
            if (op == "c:IsEquiv")
                return "(" + pre + " && " + symm + ")";
            auto partial = "(" + pre + " && " + anti + ")";
            if (op == "c:IsPartialOrder")
                return partial;
            need(op == "c:IsLinearOrder");
            return "(" + partial + " && " + total + ")";
        }
        const bool global = op == "c:Pairwise";
        const bool pairs = op == "c:Set.Pairwise";
        need(c.app(i, op + "@[" + a.level + "]", global ? 2 : 3));
        const auto r = n[pairs ? 3 : 2];
        auto member = [&](const string& v) {
            return at(n[pairs ? 2 : 3], a, v);
        };
        auto on = [&](const string& body) {
            if (global)
                return all(x, all(y, body));
            const auto sx = member(x), sy = member(y);
            return all(x, "(" + sx + " ==> " + all(y, "(" + sy + " ==> " + body + ")") + ")");
        };
        if (op == "c:Set.OrdConnected") {
            const auto le = c.orderField(n[2], a, "Preorder", "");
            return on(all(z, "(" + compare(le, x, z) + " ==> (" + compare(le, z, y) + " ==> " + member(z) + "))"));
        }
        if (op == "c:DirectedOn") {
            const auto xz = relation(r, a, x, z), yz = relation(r, a, y, z);
            return on(quantifier("exists", a.type, z, "(" + member(z) + " && (" + xz + " && " + yz + "))"));
        }
        auto body = relation(r, a, x, y);
        if (op == "c:IsChain")
            body = "(" + body + " || " + relation(r, a, y, x) + ")";
        else if (op == "c:IsAntichain")
            body = "(!" + body + ")";
        else
            need(global || pairs);
        return on("((" + x + " != " + y + ") ==> " + body + ")");
    }
    string interval(size_t i, const Carrier& a, const string& x, const string& op) {
        const auto& n = l[i];
        const auto start = op.at(op.size() - 2), end = op.back();
        need(c.app(i, op + "@[" + a.level + "]", start == 'i' || end == 'i' ? 3 : 4) && element(n[1]) == a);
        const auto le = c.orderField(n[2], a, "Preorder", "");
        const auto lt = c.orderField(n[2], a, "Preorder", "Strict");
        const auto first = point(n[3], a);
        if (start == 'i')
            return compare(end == 'o' ? lt : le, x, first);
        auto lower = compare(start == 'o' ? lt : le, first, x);
        if (end == 'i')
            return lower;
        const auto upper = compare(end == 'o' ? lt : le, x, point(n[4], a));
        return "(" + lower + " && " + upper + ")";
    }
    string bound(size_t set, const Carrier& a, const string& le, const string& x, bool upper) {
        const auto y = "boundMember" + std::to_string(set);
        const auto order = upper ? compare(le, y, x) : compare(le, x, y);
        return quantifier("forall", a.type, y, "(" + at(set, a, y) + " ==> " + order + ")");
    }
    string bounds(size_t i, const string& op) {
        const auto& n = l[i];
        const auto a = element(n[1]);
        const bool closed = op == "c:IsUpperSet" || op == "c:IsLowerSet";
        const bool bounded = op == "c:BddAbove" || op == "c:BddBelow";
        need(c.app(i, op + "@[" + a.level + "]", closed || bounded ? 3 : 4));
        const auto le = c.orderField(n[2], a, "LE", "");
        const auto x = "candidate" + std::to_string(depth);
        const auto y = "neighbor" + std::to_string(depth);
        if (closed) {
            const auto sx = at(n[3], a, x), sy = at(n[3], a, y);
            const auto relation = op == "c:IsUpperSet" ? compare(le, x, y) : compare(le, y, x);
            const auto body = "(" + relation + " ==> (" + sx + " ==> " + sy + "))";
            return quantifier("forall", a.type, x, quantifier("forall", a.type, y, body));
        }
        if (bounded)
            return quantifier("exists", a.type, x, bound(n[3], a, le, x, op == "c:BddAbove"));
        const auto v = point(n[4], a);
        if (op == "c:Maximal" || op == "c:Minimal") {
            const bool maximum = op == "c:Maximal";
            const auto pv = variable(n[3], a, v, true), px = variable(n[3], a, x, true);
            const auto forward = maximum ? compare(le, v, x) : compare(le, x, v);
            const auto reverse = maximum ? compare(le, x, v) : compare(le, v, x);
            const auto body = "(" + px + " ==> (" + forward + " ==> " + reverse + "))";
            return "(" + pv + " && " + quantifier("forall", a.type, x, body) + ")";
        }
        const bool upper = op == "c:IsGreatest" || op == "c:IsLUB";
        const auto fixed = bound(n[3], a, le, v, upper);
        if (op == "c:IsLeast" || op == "c:IsGreatest")
            return "(" + at(n[3], a, v) + " && " + fixed + ")";
        need(op == "c:IsLUB" || op == "c:IsGLB");
        const auto other = bound(n[3], a, le, x, upper);
        const auto order = upper ? compare(le, v, x) : compare(le, x, v);
        return "(" + fixed + " && " + quantifier("forall", a.type, x, "(" + other + " ==> " + order + ")") + ")";
    }
    string cover(size_t i, const string& op) {
        const auto& n = l[i];
        const auto a = element(n[1]);
        need(c.app(i, op + "@[" + a.level + "]", 4));
        const bool weak = op == "c:WCovBy";
        const auto lt = c.orderField(n[2], a, weak ? "Preorder" : "LT", "Strict");
        const auto first = weak ? c.orderField(n[2], a, "Preorder", "") : lt;
        const auto x = point(n[3], a), y = point(n[4], a);
        const auto z = "between" + std::to_string(depth);
        const auto gap = "(" + compare(lt, x, z) + " ==> (!" + compare(lt, z, y) + "))";
        return "(" + compare(first, x, y) + " && " + quantifier("forall", a.type, z, gap) + ")";
    }
    string monotonicity(size_t i, const string& op) {
        const auto& n = l[i];
        const bool restricted = op.ends_with("On");
        const bool reverse = op.starts_with("c:Anti") || op.starts_with("c:StrictAnti");
        const string field = op.starts_with("c:Strict") ? "Strict" : "";
        const auto a = element(n[1]), b = element(n[2]);
        need(c.app(i, op + levels(a.level, b.level), restricted ? 6 : 5));
        const auto inputOrder = c.orderField(n[3], a, "Preorder", field);
        const auto outputOrder = c.orderField(n[4], b, "Preorder", field);
        const auto x = "first" + std::to_string(depth), y = "second" + std::to_string(depth);
        const auto fx = apply(n[5], a, b, x), fy = apply(n[5], a, b, y);
        const auto output = reverse ? compare(outputOrder, fy, fx) : compare(outputOrder, fx, fy);
        auto body = "(" + compare(inputOrder, x, y) + " ==> " + output + ")";
        if (restricted)
            body = "(" + at(n[6], a, y) + " ==> " + body + ")";
        body = quantifier("forall", a.type, y, body);
        if (restricted)
            body = "(" + at(n[6], a, x) + " ==> " + body + ")";
        return quantifier("forall", a.type, x, body);
    }
    string at(size_t i, const Carrier& a, const string& x) {
        spend();
        const auto& n = l[i];
        if (n.kind == "ref")
            return variable(i, a, x, false);
        need(n.kind == "apply" && n.args.size() >= 2);
        const auto op = bare(l.raw(n[0]));
        if (op == "c:Set.Icc" || op == "c:Set.Ico" || op == "c:Set.Ioc" || op == "c:Set.Ioo" || op == "c:Set.Ici" ||
            op == "c:Set.Ioi" || op == "c:Set.Iic" || op == "c:Set.Iio")
            return interval(i, a, x, op);
        if (op == "c:upperBounds" || op == "c:lowerBounds") {
            need(c.app(i, op + "@[" + a.level + "]", 3) && element(n[1]) == a);
            return bound(n[3], a, c.orderField(n[2], a, "LE", ""), x, op == "c:upperBounds");
        }
        if (op == "c:Set.image" || op == "c:Set.preimage" || op == "c:Set.range")
            return image(i, a, x, op);
        if (c.app(i, a.at("Set.univ"), 1) && element(n[1]) == a)
            return "true";
        if (c.app(i, a.at("setOf"), 2) && element(n[1]) == a)
            return variable(n[2], a, x, true);
        const bool insert = c.app(i, a.many("Insert.insert", 2), 5);
        if (insert || c.app(i, a.many("Singleton.singleton", 2), 4)) {
            need(element(n[1]) == a && setType(n[2]) == a &&
                 c.instance(n[3], a, insert ? "Set.instInsert" : "Set.instSingletonSet"));
            const auto eq = "(" + x + " == " + point(n[4], a) + ")";
            return insert ? "(" + eq + " || " + at(n[5], a, x) + ")" : eq;
        }
        need(n.args.size() >= 3 && setType(n[1]) == a);
        if (c.app(i, a.at("EmptyCollection.emptyCollection"), 2) && c.instance(n[2], a, "Set.instEmptyCollection"))
            return "false";
        if (c.app(i, a.at("HasCompl.compl"), 3) && c.instance(n[2], a, "Set.instHasCompl"))
            return "(!" + at(n[3], a, x) + ")";
        const bool join = c.app(i, a.at("Union.union"), 4) && c.instance(n[2], a, "Set.instUnion");
        const bool diff = c.app(i, a.at("SDiff.sdiff"), 4) && c.instance(n[2], a, "Set.instSDiff");
        need(join || diff || (c.app(i, a.at("Inter.inter"), 4) && c.instance(n[2], a, "Set.instInter")));
        const auto left = at(n[3], a, x);
        const auto right = at(n[4], a, x);
        return "(" + left + (join ? " || " : " && ") + (diff ? "(!" + right + ")" : right) + ")";
    }
    // Check both projections of the same order dictionary. Matching the
    // outer Disjoint head would also admit an arbitrary user-defined order.
    string disjoint(size_t i, const Carrier& a, const string& x) {
        const auto& n = l[i];
        need(c.app(i, a.at("Disjoint"), 5));
        auto projection = [&](size_t k, const string& name) {
            need(c.app(k, a.at(name), 2) && l[k][1] == n[1]);
            return l[k][2];
        };
        auto base = projection(n[2], "SemilatticeInf.toPartialOrder");
        base = projection(base, "Lattice.toSemilatticeInf");
        base = projection(base, "DistribLattice.toLattice");
        need(c.instance(base, a, "Set.instDistribLattice"));
        const auto& bot = l[n[3]];
        need(c.app(n[3], a.at("BoundedOrder.toOrderBot"), 3) && bot[1] == n[1] &&
             projection(projection(bot[2], "Preorder.toLE"), "PartialOrder.toPreorder") == n[2] &&
             c.instance(bot[3], a, "Set.instBoundedOrder"));
        auto left = at(n[4], a, x);
        auto right = at(n[5], a, x);
        return quantifier("forall", a.type, x, "(" + left + " ==> (!" + right + "))");
    }
    string mapping(size_t i, const string& op) {
        const auto& n = l[i];
        const auto from = element(n[1]), to = element(n[2]);
        const bool inj = op == "c:Set.InjOn";
        const bool eq = op == "c:Set.EqOn";
        need(c.app(i, op + levels(from.level, to.level), inj ? 4 : 5));
        const auto x = "argument" + std::to_string(depth);
        const auto y = "other" + std::to_string(depth);
        const auto z = "target" + std::to_string(depth);
        const auto fx = apply(n[3], from, to, x);
        const auto sx = at(n[eq ? 5 : 4], from, x);
        auto on = [&](const string& body) {
            return quantifier("forall", from.type, x, "(" + sx + " ==> " + body + ")");
        };
        if (eq)
            return on("(" + fx + " == " + apply(n[4], from, to, x) + ")");
        auto maps = [&] {
            return on(at(n[5], to, fx));
        };
        auto injective = [&] {
            const auto sy = at(n[4], from, y);
            const auto fy = apply(n[3], from, to, y);
            return on(quantifier("forall", from.type, y,
                                 "(" + sy + " ==> ((" + fx + " == " + fy + ") ==> (" + x + " == " + y + ")))"));
        };
        auto surjective = [&] {
            const auto pre = quantifier("exists", from.type, x, "(" + sx + " && (" + fx + " == " + z + "))");
            return quantifier("forall", to.type, z, "(" + at(n[5], to, z) + " ==> " + pre + ")");
        };
        if (inj)
            return injective();
        if (op == "c:Set.MapsTo")
            return maps();
        if (op == "c:Set.SurjOn")
            return surjective();
        need(op == "c:Set.BijOn");
        return "(" + maps() + " && (" + injective() + " && " + surjective() + "))";
    }

  public:
    explicit Predicate(const Collections& collections) : c(collections), l(c.law), depth(c.scope.size()) {}
    string pairAt(size_t i, const Carrier& a, const string& x, const string& y) {
        return relation(i, a, x, y);
    }
    static bool isFinitenessOp(const string& head) {
        return head == "c:Finite" || head == "c:Infinite" || head == "c:Set.Finite" || head == "c:Set.Infinite";
    }
    static bool isRelationProperty(const string& head) {
        return head == "c:Reflexive" || head == "c:Irreflexive" || head == "c:Symmetric" || head == "c:Transitive" ||
               head == "c:Equivalence" || head == "c:IsRefl" || head == "c:IsIrrefl" || head == "c:IsSymm" ||
               head == "c:IsAsymm" || head == "c:IsAntisymm" || head == "c:IsTrans" || head == "c:IsTotal" ||
               head == "c:IsTrichotomous" || head == "c:IsEquiv" || head == "c:IsPreorder" ||
               head == "c:IsStrictOrder" || head == "c:IsStrictTotalOrder" || head == "c:IsPartialOrder" ||
               head == "c:IsLinearOrder" || head == "c:Std.Refl" || head == "c:Std.Irrefl" || head == "c:Std.Symm" ||
               head == "c:Std.Asymm" || head == "c:Std.Antisymm" || head == "c:Std.Total";
    }
    static bool isRelationOp(const string& head) {
        return isRelationProperty(head) || head == "c:AntisymmRel" || head == "c:CompRel" || head == "c:IncompRel" ||
               head == "c:Pairwise" || head == "c:Set.Pairwise" || head == "c:IsChain" || head == "c:IsAntichain" ||
               head == "c:DirectedOn" || head == "c:Set.OrdConnected";
    }
    static bool isMonotoneOp(const string& head) {
        return head == "c:Monotone" || head == "c:Antitone" || head == "c:StrictMono" || head == "c:StrictAnti" ||
               head == "c:MonotoneOn" || head == "c:AntitoneOn" || head == "c:StrictMonoOn" || head == "c:StrictAntiOn";
    }
    static bool isBoundOp(const string& head) {
        return head == "c:IsUpperSet" || head == "c:IsLowerSet" || head == "c:BddAbove" || head == "c:BddBelow" ||
               head == "c:IsGreatest" || head == "c:IsLeast" || head == "c:IsLUB" || head == "c:IsGLB" ||
               head == "c:Maximal" || head == "c:Minimal";
    }
    string observe(size_t i, const string& head) {
        const auto& n = l[i];
        if (isFinitenessOp(head))
            return finiteness(i, head);
        if (head == "c:Nonempty" || head == "c:IsEmpty" || head == "c:Subsingleton" || head == "c:Nontrivial")
            return cardinality(i, head);
        need(n.args.size() >= 3);
        const auto x = "element" + std::to_string(depth);
        if (isRelationOp(head))
            return related(i, head);
        if (isMonotoneOp(head))
            return monotonicity(i, head);
        if (isBoundOp(head))
            return bounds(i, head);
        if (head == "c:CovBy" || head == "c:WCovBy")
            return cover(i, head);
        if (head == "c:Set.LeftInvOn" || head == "c:Set.RightInvOn" || head == "c:Set.InvOn" ||
            head == "c:Function.LeftInverse" || head == "c:Function.RightInverse")
            return inverse(i, head);
        if (head.starts_with("c:Function."))
            return function(i, head);
        if (head == "c:Set.MapsTo" || head == "c:Set.InjOn" || head == "c:Set.SurjOn" || head == "c:Set.BijOn" ||
            head == "c:Set.EqOn")
            return mapping(i, head);
        if (head == "c:Membership.mem") {
            const auto a = element(n[1]);
            need(c.app(i, a.many("Membership.mem", 2), 5) && setType(n[2]) == a &&
                 c.instance(n[3], a, "Set.instMembership"));
            return at(n[4], a, point(n[5], a));
        }
        if (head == "c:Set.Nonempty" || head == "c:Set.Subsingleton" || head == "c:Set.Nontrivial") {
            const auto a = element(n[1]);
            need(c.app(i, head + "@[" + a.level + "]", 2));
            const auto first = at(n[2], a, x);
            if (head == "c:Set.Nonempty")
                return quantifier("exists", a.type, x, first);
            const auto y = "other" + std::to_string(depth);
            const auto second = at(n[2], a, y);
            const bool single = head == "c:Set.Subsingleton";
            const string kind = single ? "forall" : "exists";
            const string link = single ? " ==> " : " && ";
            const auto cmp = "(" + x + (single ? " == " : " != ") + y + ")";
            return quantifier(kind, a.type, x,
                              "(" + first + link + quantifier(kind, a.type, y, "(" + second + link + cmp + ")") + ")");
        }
        const auto a = setType(n[1]);
        if (head == "c:Disjoint")
            return disjoint(i, a, x);
        const bool equality = head == "c:Eq" || head == "c:Ne";
        const bool strict = head == "c:HasSSubset.SSubset";
        if (equality) {
            need(c.app(i, head + "@[" + a.up() + "]", 3));
            if (l[n[2]].kind == "ref" && l[n[3]].kind == "ref")
                return {}; // Existing direct extensionality, including its binder names.
        } else {
            need(c.app(i, a.at(strict ? "HasSSubset.SSubset" : "HasSubset.Subset"), 4) &&
                 c.instance(n[2], a, strict ? "Set.instHasSSubset" : "Set.instHasSubset"));
        }
        const auto left = at(n[equality ? 2 : 3], a, x);
        const auto right = at(n[equality ? 3 : 4], a, x);
        if (i == l.result && left == right && (head == "c:Eq" || head == "c:HasSubset.Subset"))
            throw Gap{"reflexive", i};
        const auto forward =
            quantifier("forall", a.type, x, "(" + left + (equality ? " <==> " : " ==> ") + right + ")");
        if (strict)
            return "(" + forward + " && (!" + quantifier("forall", a.type, x, "(" + right + " ==> " + left + ")") +
                   "))";
        return head == "c:Ne" ? "(!" + forward + ")" : forward;
    }
};

string Collections::relationAt(size_t i, const Carrier& a, const string& x, const string& y) const {
    return Predicate(*this).pairAt(i, a, x, y);
}

string Collections::predicateObservation(size_t i) const {
    const auto& n = law[i];
    if (n.kind != "apply" || n.args.empty())
        return {};
    const auto head = bare(law.raw(n[0]));
    if (head != "c:Eq" && head != "c:Ne" && head != "c:Set.Nonempty" && head != "c:Membership.mem" &&
        head != "c:HasSubset.Subset" && head != "c:HasSSubset.SSubset" && head != "c:Disjoint" &&
        head != "c:Set.Subsingleton" && head != "c:Set.Nontrivial" && head != "c:Set.MapsTo" && head != "c:Set.InjOn" &&
        head != "c:Set.SurjOn" && head != "c:Set.BijOn" && head != "c:Set.EqOn" && head != "c:Set.LeftInvOn" &&
        head != "c:Set.RightInvOn" && head != "c:Set.InvOn" && head != "c:Nonempty" && head != "c:IsEmpty" &&
        head != "c:Subsingleton" && head != "c:Nontrivial" && head != "c:Function.LeftInverse" &&
        head != "c:Function.RightInverse" && head != "c:Function.Injective" && head != "c:Function.Surjective" &&
        head != "c:Function.Bijective" && head != "c:Function.Involutive" && head != "c:Function.IsFixedPt" &&
        head != "c:Function.Commute" && head != "c:Function.Semiconj" && head != "c:CovBy" && head != "c:WCovBy" &&
        !Predicate::isBoundOp(head) && !Predicate::isMonotoneOp(head) && !Predicate::isRelationOp(head) &&
        !Predicate::isFinitenessOp(head))
        return {};
    try {
        return Predicate(*this).observe(i, head);
    } catch (const Unsupported&) {
        return {};
    }
}

string predicates(const Law& l, const Node& n, size_t depth, const Render& type, const Render& term) {
    if (l[n[0]].kind != "symbol")
        return {};
    const auto& id = l.raw(n[0]);
    const auto op = bare(id);
    if (op == id)
        return {};
    const auto arity = n.args.size() - 1;
    const auto suffix = id.substr(op.size());
    const auto x = "element" + std::to_string(depth);
    const auto y = "preimage" + std::to_string(depth);
    const auto ref = [&](size_t i) {
        return l[n[i]].kind == "ref";
    };
    if (arity == 1 && op == "c:Set.univ" && predicate_domain(l, n[1]))
        return quantifier("lambda", type(n[1]), x, "true");
    if (arity == 2 && op == "c:Set.Nonempty" && predicate_domain(l, n[1]) && ref(2))
        return quantifier("exists", type(n[1]), x, term(n[2]) + "(" + x + ")");
    if (arity == 2 && op == "c:setOf" && predicate_domain(l, n[1]) && (ref(2) || l[n[2]].kind == "lambda"))
        return term(n[2]);
    if (arity == 3 && op == "c:Set.range" && ref(3) && predicate_domain(l, n[1]) && predicate_domain(l, n[2])) {
        const auto domain = type(n[2]), range = type(n[1]), fn = term(n[3]);
        return quantifier("lambda", range, x, quantifier("exists", domain, y, "(" + fn + "(" + y + ") == " + x + ")"));
    }
    if (arity == 4 && (op == "c:Set.image" || op == "c:Set.preimage") && ref(3) && ref(4) &&
        predicate_domain(l, n[1]) && predicate_domain(l, n[2])) {
        const auto f = term(n[3]), s = term(n[4]);
        if (op == "c:Set.preimage")
            return quantifier("lambda", type(n[1]), x, s + "(" + f + "(" + x + "))");
        const auto domain = type(n[1]), range = type(n[2]);
        return quantifier(
            "lambda", range, x,
            quantifier("exists", domain, y, "(" + s + "(" + y + ") && (" + f + "(" + y + ") == " + x + "))"));
    }
    // Lean places the collection before the member in Membership.mem.
    const bool two = op == "c:Membership.mem" || op == "c:Singleton.singleton" || op == "c:Insert.insert";
    if (arity < (two ? 3U : 2U))
        return {};
    const auto& carrier = l[n[two ? 2 : 1]];
    const auto& dictionary = l[n[two ? 3 : 2]];
    if (carrier.token != "a:1" || dictionary.token != "a:1" || dictionary[1] != carrier[1] ||
        !l.raw(carrier[0]).starts_with("c:Set@["))
        return {};
    const auto a = carrier[1];
    if (!predicate_domain(l, a))
        return {};
    const auto setLevel = l.raw(carrier[0]).substr(5);
    const auto level = setLevel.substr(2, setLevel.size() - 3);
    if (two) {
        if (n[1] != a || suffix != "@[" + level + "%2C%20" + level + "]")
            return {};
    } else if (suffix != setLevel)
        return {};
    const auto instance = [&](const string& cls) {
        return l.raw(dictionary[0]) == "c:Set.inst" + cls + setLevel;
    };
    if (arity == 5 && op == "c:Membership.mem" && instance("Membership") && ref(4)) {
        const auto s = term(n[4]), item = term(n[5]);
        return s + "(" + item + ")";
    }
    if (arity == 2 && op == "c:EmptyCollection.emptyCollection" && instance("EmptyCollection"))
        return quantifier("lambda", type(a), x, "false");
    if (arity == 3 && op == "c:HasCompl.compl" && instance("HasCompl") && ref(3))
        return quantifier("lambda", type(a), x, "(!" + term(n[3]) + "(" + x + "))");
    if (arity == 4 && op == "c:Singleton.singleton" && instance("SingletonSet")) {
        const auto domain = type(a), v = term(n[4]);
        return quantifier("lambda", domain, x, "(" + x + " == " + v + ")");
    }
    if (arity == 5 && op == "c:Insert.insert" && instance("Insert") && ref(5)) {
        const auto domain = type(a), v = term(n[4]), s = term(n[5]);
        return quantifier("lambda", domain, x, "((" + x + " == " + v + ") || " + s + "(" + x + "))");
    }
    if (arity != 4 || !ref(3) || !ref(4))
        return {};
    const bool subset = op == "c:HasSubset.Subset" && instance("HasSubset");
    const bool inter = op == "c:Inter.inter" && instance("Inter");
    const bool join = op == "c:Union.union" && instance("Union");
    const bool diff = op == "c:SDiff.sdiff" && instance("SDiff");
    if (!subset && !inter && !join && !diff)
        return {};
    const auto domain = type(a);
    const auto first = term(n[3]) + "(" + x + ")", second = term(n[4]) + "(" + x + ")";
    const auto connective = subset ? " ==> " : join ? " || " : " && ";
    return quantifier(subset ? "forall" : "lambda", domain, x,
                      "(" + first + connective + (diff ? "(!" + second + ")" : second) + ")");
}
} // namespace math::general
