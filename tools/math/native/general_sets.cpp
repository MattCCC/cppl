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
    string point(size_t i, const Carrier& a) const {
        if (l[i].kind == "ref")
            return c.value(i, a);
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
    string at(size_t i, const Carrier& a, const string& x) {
        need(fuel != 0);
        --fuel;
        const auto& n = l[i];
        if (n.kind == "ref")
            return variable(i, a, x, false);
        need(n.kind == "apply" && n.args.size() >= 2);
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

  public:
    explicit Predicate(const Collections& collections) : c(collections), l(c.law), depth(c.scope.size()) {}
    string observe(size_t i, const string& head) {
        const auto& n = l[i];
        need(n.args.size() >= 3);
        const auto x = "element" + std::to_string(depth);
        if (head == "c:Membership.mem") {
            const auto a = element(n[1]);
            need(c.app(i, a.many("Membership.mem", 2), 5) && setType(n[2]) == a &&
                 c.instance(n[3], a, "Set.instMembership"));
            return at(n[4], a, point(n[5], a));
        }
        if (head == "c:Set.Nonempty") {
            const auto a = element(n[1]);
            need(c.app(i, a.at("Set.Nonempty"), 2));
            return quantifier("exists", a.type, x, at(n[2], a, x));
        }
        const auto a = setType(n[1]);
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
        head != "c:HasSubset.Subset" && head != "c:HasSSubset.SSubset")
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
