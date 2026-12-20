// SPEC: SCHEMA-004, SCHEMA-014, SCHEMA-021, SCHEMA-029, SCHEMA-052.
// Lean Set A is the predicate A -> Prop. No finite carrier is assumed.
// Only the exact dictionaries from Set.Defs and Set.Operations reduce.
#include "general_models.hpp"
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <functional>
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
