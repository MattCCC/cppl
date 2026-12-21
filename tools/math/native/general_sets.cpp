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
        if (n.kind == "ref")
            return c.unary(i, from, to) + "(" + x + ")";
        if (c.app(i, "c:id@[" + from.up() + "]", 1) && element(n[1]) == from && from == to)
            return x;
        need(n.kind == "apply" && n.args.size() == 6);
        const auto mid = element(n[2]);
        need(c.app(i, "c:Function.comp@[" + from.up() + "%2C%20" + mid.up() + "%2C%20" + to.up() + "]", 5) &&
             element(n[1]) == from && element(n[3]) == to);
        return apply(n[4], mid, to, apply(n[5], from, mid, x));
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
    string at(size_t i, const Carrier& a, const string& x) {
        spend();
        const auto& n = l[i];
        if (n.kind == "ref")
            return variable(i, a, x, false);
        need(n.kind == "apply" && n.args.size() >= 2);
        const auto op = bare(l.raw(n[0]));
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
    string observe(size_t i, const string& head) {
        const auto& n = l[i];
        need(n.args.size() >= 3);
        const auto x = "element" + std::to_string(depth);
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

string Collections::setObservation(size_t i) const {
    const auto& n = law[i];
    if (n.kind != "apply" || n.args.empty())
        return {};
    const auto head = bare(law.raw(n[0]));
    if (head != "c:Eq" && head != "c:Ne" && head != "c:Set.Nonempty" && head != "c:Membership.mem" &&
        head != "c:HasSubset.Subset" && head != "c:HasSSubset.SSubset" && head != "c:Disjoint" &&
        head != "c:Set.Subsingleton" && head != "c:Set.Nontrivial" && head != "c:Set.MapsTo" && head != "c:Set.InjOn" &&
        head != "c:Set.SurjOn" && head != "c:Set.BijOn" && head != "c:Set.EqOn")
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
