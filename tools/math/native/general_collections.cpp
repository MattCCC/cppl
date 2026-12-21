// SPEC: SCHEMA-010,011,023,024,028..031,041..044,049..056.
// Each observation checks its complete application in the pinned D1 tree.
// Unknown applications keep the importer's named dependency, never a guess.
#include "general_collections.hpp"

#include "general.hpp"
#include "io.hpp"
#include "law.hpp"

#include <algorithm>
#include <cstddef>
#include <set>
#include <string>
#include <string_view>
#include <utility>

namespace math::general {
using std::to_string;

void Collections::need(bool condition) {
    if (!condition)
        throw Unsupported{};
}

size_t Collections::domainOf(const Bound& slot) {
    if (!slot.domain)
        throw Unsupported{};
    return *slot.domain;
}

string Collections::Carrier::up() const {
    return level == "0" ? "1" : level + "+1";
}
string Collections::Carrier::at(string_view name) const {
    return "c:" + string(name) + "@[" + level + "]";
}
string Collections::Carrier::many(string_view name, size_t count) const {
    string levels = level;
    for (size_t j = 1; j < count; ++j)
        levels += "%2C%20" + level;
    return "c:" + string(name) + "@[" + levels + "]";
}
size_t Collections::position(size_t ref, size_t depth) const {
    const auto& n = law[ref];
    need(n.kind == "ref" && depth <= scope.size() && n.index() < depth);
    return depth - 1 - n.index();
}
Collections::Carrier Collections::carrier(size_t i, size_t depth) const {
    const auto& raw = law.raw(i);
    if (raw == "c:Nat")
        return {"@N", "0"};
    if (raw == "c:Int")
        return {"@Z", "0"};
    if (raw == "c:Bool")
        return {"bool", "0"};
    const auto& slot = scope[position(i, depth)];
    need(slot.role == "type");
    const auto& domain = law.raw(domainOf(slot));
    if (domain == "u:1")
        return {slot.name, "0"};
    need(domain.starts_with("u:") && domain.size() > 4 && domain.ends_with("+1"));
    return {slot.name, domain.substr(2, domain.size() - 4)};
}
string Collections::value(size_t i, const Carrier& expected) const {
    const auto p = position(i, scope.size());
    const auto& slot = scope[p];
    need(slot.role == "parameter" && slot.domain && carrier(*slot.domain, p) == expected);
    return slot.name;
}
bool Collections::app(size_t i, const string& head, size_t arity) const {
    const auto& n = law[i];
    return n.kind == "apply" && n.args.size() == arity + 1 && law.raw(n[0]) == head;
}
bool Collections::instance(size_t i, const Carrier& a, string_view head) const {
    return app(i, a.at(head), 1) && carrier(law[i][1], scope.size()) == a;
}
string Collections::natural(size_t i, size_t depth) const {
    const auto& n = law[i];
    if (n.kind == "ref") {
        const auto& b = scope[position(i, depth)];
        need(b.role == "parameter" && b.domain && law.raw(*b.domain) == "c:Nat");
        return b.name;
    }
    if (n.token == "c:Nat.zero")
        return "@N(0)";
    if (app(i, "c:OfNat.ofNat@[0]", 3) && law.raw(n[1]) == "c:Nat" && app(n[3], "c:instOfNatNat", 1) &&
        law[n[3]][1] == n[2] && law[n[2]].kind == "number")
        return "@N(" + law.raw(n[2]).substr(2) + ")";
    throw Unsupported{};
}

// A DecidablePred dictionary refers to one particular earlier predicate.
// Compare the resolved slots even when two predicates have the same type.
size_t Collections::predicateOf(size_t domain, size_t depth, const Carrier& a) const {
    need(app(domain, "c:DecidablePred@[" + a.up() + "]", 2) && carrier(law[domain][1], depth) == a);
    const auto p = position(law[domain][2], depth);
    const auto& predicate = scope[p];
    need(predicate.role == "function");
    const auto& signature = law[domainOf(predicate)];
    need(signature.product() && carrier(signature[0], p) == a && law.raw(signature[1]) == "u:0");
    return p;
}

string Collections::domain(const Binder& b, const Render& dependency, const Level& level, Strings& conditions,
                           string& model) const {
    const auto& n = law[b.domain];
    if (b.role == "function" && n.product() && law[n[1]].product() && law.raw(law[n[1]][1]) == "u:0") {
        try {
            const auto a = relationCarrier(b.domain, scope.size());
            model = "binary-relation";
            return "@Fn<" + a.type + "," + a.type + ",@Prop>";
        } catch (const Unsupported&) {
            return {};
        }
    }
    if ((b.role == "instance" || b.role == "parameter") && app(b.domain, "c:Decidable", 1)) {
        // A tail binder below an implication cannot supply a premise at
        // declaration scope. Keep its unresolved source dependency.
        if (std::ranges::any_of(scope, [](const Bound& x) { return x.role == "expects"; }))
            return {};
        try {
            const auto subject = decisionSubject(n[1], scope.size());
            conditions.push_back("(holds(x" + to_string(scope.size()) + ") <==> " + subject + ")");
            model = "decidable-proposition";
            return "bool";
        } catch (const Unsupported&) {
            return {};
        }
    }
    if (b.role == "instance" && n.kind == "apply" && n.args.size() == 3 && bare(law.raw(n[0])) == "c:DecidablePred") {
        try {
            const auto depth = scope.size();
            const auto a = carrier(n[1], depth);
            const auto& p = scope[predicateOf(b.domain, depth, a)];
            const auto x = "argument" + to_string(depth);
            conditions.push_back("forall (" + a.type + " " + x + "){(holds(x" + to_string(depth) + "(" + x +
                                 ")) <==> " + p.name + "(" + x + "))}");
            model = "decidable-predicate";
            return "@Fn<" + a.type + ",bool>";
        } catch (const Unsupported&) {
            return {};
        }
    }
    if (n.kind != "apply" || n.args.size() != 2)
        return {};
    const auto op = bare(law.raw(n[0]));
    if (b.role == "instance" && op == "c:BEq") {
        try {
            const auto a = carrier(n[1], scope.size());
            need(law.raw(n[0]) == a.at("BEq"));
            model = "boolean-comparison";
            return "@Fn<" + a.type + "," + a.type + ",bool>";
        } catch (const Unsupported&) {
            return {};
        }
    }
    if (b.role == "instance" && op == "c:DecidableEq") {
        try {
            const auto a = carrier(n[1], scope.size());
            need(law.raw(n[0]) == "c:DecidableEq@[" + a.up() + "]");
            const auto suffix = to_string(scope.size());
            const auto x = "left" + suffix;
            const auto y = "right" + suffix;
            conditions.push_back("forall (" + a.type + " " + x + ", " + a.type + " " + y + "){(holds(x" + suffix + "(" +
                                 x + ", " + y + ")) <==> (" + x + " == " + y + "))}");
            model = "decidable-equality";
            return "@Fn<" + a.type + "," + a.type + ",bool>";
        } catch (const Unsupported&) {
            return {};
        }
    }
    const bool additive = op == "c:AddCommMonoid";
    if (!additive && op != "c:CommMonoid" && op != "c:Multiset")
        return {};
    Carrier a;
    try {
        a = carrier(n[1], scope.size());
    } catch (const Unsupported&) {
        return {};
    }
    if (op == "c:Multiset" && b.role == "parameter" && law.raw(n[0]) == a.at("Multiset")) {
        // Audit key reflection over the complete binder list. All
        // decision contracts precede the first source premise.
        model = "multiplicities";
        return "@Map<" + a.type + ",@N>";
    }
    if (b.role != "instance" || law.raw(n[0]) != a.at(additive ? "AddCommMonoid" : "CommMonoid"))
        return {};
    // Both structure declarations must be provided explicitly when used.
    // Preserve the actual class, universe and dictionary slot in the index.
    const auto name = dependency(n[0]);
    model = additive ? "add-comm-monoid" : "comm-monoid";
    const auto d = "x" + to_string(scope.size());
    const auto m = d + (additive ? ".add" : ".mul"), e = d + (additive ? ".zero" : ".one");
    const auto p = d + (additive ? ".nsmul" : ".npow");
    const auto x = a.type + " cmA", y = a.type + " cmB", z = a.type + " cmC";
    const auto all = "forall (" + x;
    conditions.push_back(all + ", " + y + ", " + z + "){" + m + "(" + m + "(cmA, cmB), cmC) == " + m + "(cmA, " + m +
                         "(cmB, cmC))}");
    conditions.push_back(all + "){" + m + "(" + e + ", cmA) == cmA}");
    conditions.push_back(all + "){" + m + "(cmA, " + e + ") == cmA}");
    conditions.push_back(all + "){" + p + "(@N(0), cmA) == " + e + "}");
    conditions.push_back("forall (@N cmN, " + x + "){" + p + "((cmN + @N(1)), cmA) == " + m + "(" + p +
                         "(cmN, cmA), cmA)}");
    conditions.push_back(all + ", " + y + "){" + m + "(cmA, cmB) == " + m + "(cmB, cmA)}");
    return "@Instance<" + name + "<" + level(a.level) + ", " + a.type + ">>";
}

string Collections::field(size_t i, const Carrier& a, string_view member) const {
    auto parent = [&](string_view name) {
        need(app(i, a.at(name), 2) && carrier(law[i][1], scope.size()) == a);
        i = law[i][2];
    };
    const bool additive = member == "add" || member == "zero" || member == "nsmul";
    if (member == "nsmul") {
        parent("AddMonoid.toNatSMul");
    } else if (additive) {
        parent(member == "add" ? "AddZero.toAdd" : "AddZero.toZero");
        parent("AddZeroClass.toAddZero");
        parent("AddMonoid.toAddZeroClass");
    } else if (member == "npow") {
        parent("Monoid.toNatPow");
    } else {
        need(member == "mul" || member == "one");
        parent(member == "mul" ? "MulOne.toMul" : "MulOne.toOne");
        parent("MulOneClass.toMulOne");
        parent("Monoid.toMulOneClass");
    }
    parent(additive ? "AddCommMonoid.toAddMonoid" : "CommMonoid.toMonoid");
    const auto p = position(i, scope.size());
    const auto& slot = scope[p];
    need(slot.role == "instance" && slot.model == (additive ? "add-comm-monoid" : "comm-monoid") && slot.domain &&
         app(*slot.domain, a.at(additive ? "AddCommMonoid" : "CommMonoid"), 1) &&
         carrier(law[*slot.domain][1], p) == a);
    return slot.name + "." + string(member);
}

string Collections::projection(const Node& n) const {
    const auto count = n.args.size() - 1;
    const auto& head = law.raw(n[0]);
    if (count != 3 && count != 6)
        return {};
    if (count == 6 && bare(head) == "c:HSMul.hSMul") {
        const auto a = carrier(n[2], scope.size());
        const auto& d = law[n[4]];
        need(head == "c:HSMul.hSMul@[0%2C%20" + a.level + "%2C%20" + a.level + "]" && law.raw(n[1]) == "c:Nat" &&
             n[2] == n[3] && app(n[4], "c:instHSMul@[0%2C%20" + a.level + "]", 3) && d[1] == n[1] && d[2] == n[2]);
        return field(d[3], a, "nsmul");
    }
    const auto a = carrier(n[1], scope.size());
    if (count == 3 && head == a.at("OfNat.ofNat") && law.raw(n[2]) == "n:0" && app(n[3], a.at("Zero.toOfNat0"), 2) &&
        law[n[3]][1] == n[1])
        return field(law[n[3]][2], a, "zero");
    if (count == 3 && head == a.at("OfNat.ofNat") && law.raw(n[2]) == "n:1" && app(n[3], a.at("One.toOfNat1"), 2) &&
        law[n[3]][1] == n[1])
        return field(law[n[3]][2], a, "one");
    if (count != 6 || n[1] != n[3])
        return {};
    const auto& d = law[n[4]];
    if (head == a.many("HAdd.hAdd", 3) && n[1] == n[2] && app(n[4], a.at("instHAdd"), 2) && d[1] == n[1])
        return field(d[2], a, "add");
    if (head == a.many("HMul.hMul", 3) && n[1] == n[2] && app(n[4], a.at("instHMul"), 2) && d[1] == n[1])
        return field(d[2], a, "mul");
    if (head == "c:HPow.hPow@[" + a.level + "%2C%200%2C%20" + a.level + "]" && law.raw(n[2]) == "c:Nat" &&
        app(n[4], "c:instHPow@[" + a.level + "%2C%200]", 3) && d[1] == n[1] && d[2] == n[2])
        return field(d[3], a, "npow");
    return {};
}

// SCHEMA-028,031. A dictionary may follow a map parameter, but its
// reflection contract must precede every observation. An application
// still needs the actual instance at its own source position.
void Collections::requireKeys(const Render& dependency) const {
    std::set<std::pair<string, string>> reflected;
    for (size_t p = 0; p < scope.size(); ++p) {
        const auto& b = scope[p];
        if (b.model != "decidable-equality")
            continue;
        const auto domain = domainOf(b);
        const auto a = carrier(law[domain][1], p);
        need(b.role == "instance" && app(domain, "c:DecidableEq@[" + a.up() + "]", 1));
        reflected.emplace(a.type, a.level);
    }
    for (size_t p = 0; p < scope.size(); ++p) {
        const auto& b = scope[p];
        if (b.model != "multiplicities")
            continue;
        const auto& bagType = law[domainOf(b)];
        const auto a = carrier(bagType[1], p);
        if (law[bagType[1]].kind == "ref" && !reflected.contains({a.type, a.level}))
            dependency(bagType[0]);
    }
}

// No dictionary is selected by type. Even decidable equality must be
// the actual matching binder or the pinned instance on a concrete key.
string Collections::decision(size_t i, const Carrier& a) const {
    const auto& d = law[i];
    if (d.kind == "ref") {
        const auto p = position(i, scope.size());
        const auto& b = scope[p];
        need(b.role == "instance" && b.model == "decidable-equality" && b.domain &&
             app(*b.domain, "c:DecidableEq@[" + a.up() + "]", 1) && carrier(law[*b.domain][1], p) == a);
        return b.name;
    }
    need((a.type == "@N" && d.token == "c:instDecidableEqNat") ||
         (a.type == "@Z" && d.token == "c:Int.instDecidableEq") ||
         (a.type == "bool" && d.token == "c:instDecidableEqBool"));
    return {};
}

// Resolve at the binding site and again at each use. Equal de Bruijn
// offsets across these two sites need not refer to the same proposition.
string Collections::decisionSubject(size_t i, size_t depth) const {
    if (law.raw(i) == "c:True")
        return "true";
    if (law.raw(i) == "c:False")
        return "false";
    const auto& subject = scope[position(i, depth)];
    need(subject.role == "proposition" && law.raw(domainOf(subject)) == "u:0");
    return subject.name;
}

// The proposition and its evidence are distinct D1 applications. Compare
// their arguments at the same depth before projecting the Boolean result.
string Collections::decisionCall(size_t proposition, size_t proof) const {
    const auto& q = law[proposition];
    const auto& d = law[proof];
    const auto depth = scope.size();
    if (d.kind == "ref") {
        const auto p = position(proof, depth);
        const auto& dict = scope[p];
        const auto domain = domainOf(dict);
        need(dict.model == "decidable-proposition" && (dict.role == "instance" || dict.role == "parameter") &&
             app(domain, "c:Decidable", 1) &&
             decisionSubject(law[domain][1], p) == decisionSubject(proposition, depth));
        return dict.name;
    }
    if (d.token == "a:2" && q.token == "a:3") {
        const auto a = carrier(q[1], depth);
        need(app(proposition, "c:Eq@[" + a.up() + "]", 3) && d[1] == q[2] && d[2] == q[3]);
        const auto eq = decision(d[0], a);
        need(!eq.empty());
        return eq + "(" + value(q[2], a) + ", " + value(q[3], a) + ")";
    }
    need(d.token == "a:1" && q.token == "a:1" && d[1] == q[1]);
    const auto p = position(d[0], depth);
    const auto& dict = scope[p];
    const auto domain = domainOf(dict);
    need(dict.role == "instance" && dict.model == "decidable-predicate" && law[domain].token == "a:2");
    const auto a = carrier(law[domain][1], p);
    need(predicateOf(domain, p, a) == position(q[0], depth));
    return dict.name + "(" + value(q[1], a) + ")";
}

string Collections::naturalArm(size_t i) const {
    if (law[i].token == "a:4" && bare(law.raw(law[i][0])) == "c:Multiset.count")
        return observe(i);
    return natural(i, scope.size());
}

string Collections::choiceArm(size_t i, const Carrier& a) const {
    if (a.type == "@N")
        return naturalArm(i);
    if (a.type == "bool" && (law.raw(i) == "c:Bool.true" || law.raw(i) == "c:Bool.false"))
        return law.raw(i) == "c:Bool.true" ? "decide(true)" : "decide(false)";
    return value(i, a);
}

namespace {
string testEquality(const string& decision, const string& x, const string& y) {
    if (decision.empty())
        return "(" + x + " == " + y + ")";
    return "holds(" + decision + "(" + x + ", " + y + "))";
}
} // namespace

// Eliminate a bag only through its count at a particular key. No operation
// can inspect map storage, compare maps or use a key without its guard.
string Collections::bag(size_t i, const Carrier& a, const string& key, size_t depth, size_t& budget,
                        const string& equality) const {
    need(depth < 32 && budget > 0);
    --budget;
    const auto& n = law[i];
    if (n.kind == "ref") {
        const auto pos = position(i, scope.size());
        const auto& slot = scope[pos];
        need(slot.model == "multiplicities" && slot.domain && app(*slot.domain, a.at("Multiset"), 1) &&
             carrier(law[*slot.domain][1], pos) == a);
        const auto pair = slot.name + ", " + key;
        const auto h = "present" + to_string(scope.size());
        return "branch(contains(" + pair + "), " + h + ", at(" + pair + ", " + h + "), @N(0))";
    }
    need(n.kind == "apply");
    auto read = [&](size_t j) {
        return bag(n[j], a, key, depth + 1, budget, equality);
    };
    auto same = [&](size_t j) {
        return carrier(n[j], scope.size()) == a;
    };
    auto represented = [&](size_t j) {
        return instance(n[j], a, "Multiset");
    };
    if (app(i, a.at("EmptyCollection.emptyCollection"), 2) && represented(1) &&
        instance(n[2], a, "Multiset.instEmptyCollection"))
        return "@N(0)";
    if (app(i, a.at("OfNat.ofNat"), 3) && represented(1) && law.raw(n[2]) == "n:0" &&
        app(n[3], a.at("Zero.toOfNat0"), 2) && law[n[3]][1] == n[1] && instance(law[n[3]][2], a, "Multiset.instZero"))
        return "@N(0)";
    if (app(i, a.many("Singleton.singleton", 2), 4) && same(1) && represented(2) &&
        instance(n[3], a, "Multiset.instSingleton"))
        return "(" + testEquality(equality, key, value(n[4], a)) + " ? @N(1) : @N(0))";
    if (app(i, a.at("Multiset.cons"), 3) && same(1)) {
        const auto item = value(n[2], a);
        return "(" + read(3) + " + (" + testEquality(equality, key, item) + " ? @N(1) : @N(0)))";
    }
    if (app(i, a.at("Multiset.replicate"), 3) && same(1))
        return "(" + testEquality(equality, value(n[3], a), key) + " ? " + natural(n[2], scope.size()) + " : @N(0))";
    if (app(i, a.at("Multiset.filter"), 4) && same(1)) {
        const auto d = position(n[3], scope.size());
        const auto& dict = scope[d];
        need(dict.role == "instance" && dict.model == "decidable-predicate" && dict.domain &&
             predicateOf(*dict.domain, d, a) == position(n[2], scope.size()));
        return "(holds(" + dict.name + "(" + key + ")) ? " + read(4) + " : @N(0))";
    }
    if (app(i, a.at("Multiset.dedup"), 3) && same(1)) {
        decision(n[2], a);
        return "((@N(0) < " + read(3) + ") ? @N(1) : @N(0))";
    }
    if (app(i, a.at("Multiset.erase"), 4) && same(1)) {
        const auto eq = decision(n[2], a);
        const auto item = value(n[4], a);
        return "natSub(" + read(3) + ", (" + testEquality(eq, key, item) + " ? @N(1) : @N(0)))";
    }
    if (app(i, a.at("Multiset.ndinsert"), 4) && same(1)) {
        const auto eq = decision(n[2], a);
        const auto item = value(n[3], a);
        const auto count = read(4);
        need(count.size() < 8192);
        return "((" + testEquality(eq, key, item) + " && (" + count + " == @N(0))) ? @N(1) : " + count + ")";
    }
    const bool retain = app(i, a.at("Multiset.ndinter"), 4);
    if (retain || app(i, a.at("Multiset.ndunion"), 4)) {
        need(same(1));
        decision(n[2], a);
        const auto x = read(3), y = read(4);
        if (retain)
            return "((@N(0) < " + y + ") ? " + x + " : @N(0))";
        // ndunion preserves the entire right multiplicity where present.
        // Missing elements from the left contribute just one occurrence.
        need(y.size() < 8192);
        return "((@N(0) < " + y + ") ? " + y + " : ((@N(0) < " + x + ") ? @N(1) : @N(0)))";
    }
    const bool add = app(i, a.many("HAdd.hAdd", 3), 6);
    if (add || app(i, a.many("HSub.hSub", 3), 6)) {
        need(represented(1) && n[1] == n[2] && n[1] == n[3]);
        const auto& lift = law[n[4]];
        need(app(n[4], a.at(add ? "instHAdd" : "instHSub"), 2) && lift[1] == n[1]);
        if (add)
            need(instance(lift[2], a, "Multiset.instAdd"));
        else {
            const auto& sub = law[lift[2]];
            need(app(lift[2], a.at("Multiset.instSub"), 2) && carrier(sub[1], scope.size()) == a);
            decision(sub[2], a);
        }
        const auto x = read(5), y = read(6);
        return add ? "(" + x + " + " + y + ")" : "natSub(" + x + ", " + y + ")";
    }
    if (app(i, "c:HSMul.hSMul@[0%2C%20" + a.level + "%2C%20" + a.level + "]", 6)) {
        const auto& lift = law[n[4]];
        need(law.raw(n[1]) == "c:Nat" && represented(2) && n[2] == n[3] &&
             app(n[4], "c:instHSMul@[0%2C%20" + a.level + "]", 3) && lift[1] == n[1] && lift[2] == n[2]);
        auto d = lift[3];
        for (auto part : {"AddMonoid.toNatSMul", "AddCommMonoid.toAddMonoid", "AddCancelCommMonoid.toAddCommMonoid"}) {
            need(app(d, a.at(part), 2) && law[d][1] == n[2]);
            d = law[d][2];
        }
        need(instance(d, a, "Multiset.instAddCancelCommMonoid"));
        return "(" + natural(n[5], scope.size()) + " * " + read(6) + ")";
    }
    const bool join = app(i, a.at("Union.union"), 4);
    if (join || app(i, a.at("Inter.inter"), 4)) {
        const auto& d = law[n[2]];
        need(represented(1) && app(n[2], a.at(join ? "Multiset.instUnion" : "Multiset.instInter"), 2) &&
             carrier(d[1], scope.size()) == a);
        decision(d[2], a);
        const auto x = read(3), y = read(4);
        // Charge both copies before duplicating a potentially nested term.
        need(x.size() + y.size() < 8192);
        return "((" + x + (join ? " < " : " > ") + y + ") ? " + y + " : " + x + ")";
    }
    throw Unsupported{};
}

string Collections::unary(size_t i, const Carrier& from, const Carrier& to) const {
    const auto p = position(i, scope.size());
    const auto& fn = scope[p];
    need(fn.role == "function");
    const auto& sig = law[domainOf(fn)];
    need(sig.product() && carrier(sig[0], p) == from && law.raw(sig[1]) != "v:0" && carrier(sig[1], p + 1) == to);
    return fn.name;
}

string Collections::observe(size_t i) const {
    const auto& n = law[i];
    const auto& raw = law.raw(n[0]);
    const auto head = bare(raw);
    const auto depth = scope.size();
    size_t budget = 128;
    const auto count = n.args.size() - 1;
    if (head == "c:Multiset.count" && count == 4) {
        const auto a = carrier(n[1], depth);
        need(raw == a.at("Multiset.count"));
        return bag(n[4], a, value(n[3], a), 0, budget, decision(n[2], a));
    }
    if (head == "c:Membership.mem" && count == 5) {
        const auto a = carrier(n[1], depth);
        need(raw == a.many("Membership.mem", 2) && instance(n[2], a, "Multiset") &&
             instance(n[3], a, "Multiset.instMembership"));
        const auto& image = law[n[4]];
        if (image.token == "a:4" && bare(law.raw(image[0])) == "c:Multiset.map") {
            const auto from = carrier(image[1], depth);
            need(image[2] == n[1] && law.raw(image[0]) == "c:Multiset.map@[" + a.level + "%2C%20" + from.level + "]");
            const auto fn = unary(image[3], from, a);
            const auto& y = law[n[5]];
            const auto target =
                y.token == "a:1" && y[0] == image[3] ? fn + "(" + value(y[1], from) + ")" : value(n[5], a);
            const auto x = "preimageKey" + to_string(depth);
            const auto multiplicity = bag(image[4], from, x, 0, budget);
            return "exists (" + from.type + " " + x + "){((@N(0) < " + multiplicity + ") && (" + fn + "(" + x +
                   ") == " + target + "))}";
        }
        return "(@N(0) < " + bag(n[4], a, value(n[5], a), 0, budget) + ")";
    }
    const auto key = "occurrence" + to_string(depth);
    if (head == "c:Multiset.Nodup" && count == 2) {
        const auto a = carrier(n[1], depth);
        need(raw == a.at("Multiset.Nodup"));
        return "forall (" + a.type + " " + key + "){(" + bag(n[2], a, key, 0, budget) + " <= @N(1))}";
    }
    const bool equal = (head == "c:Eq" || head == "c:Ne") && count == 3;
    const bool subset = head == "c:HasSubset.Subset" && count == 4;
    const bool disjoint = head == "c:Disjoint" && count == 5;
    const bool ordered = (head == "c:LE.le" || head == "c:LT.lt") && count == 4;
    if (!equal && !subset && !disjoint && !ordered)
        return {};
    const auto& t = law[n[1]];
    if (t.token != "a:1" || bare(law.raw(t[0])) != "c:Multiset")
        return {};
    const auto a = carrier(t[1], depth);
    need(law.raw(t[0]) == a.at("Multiset"));
    if (equal)
        need(raw == head + "@[" + a.up() + "]");
    else if (subset)
        need(raw == a.at("HasSubset.Subset") && instance(n[2], a, "Multiset.instHasSubset"));
    else if (disjoint)
        need(raw == a.at("Disjoint") && instance(n[2], a, "Multiset.instPartialOrder") &&
             instance(n[3], a, "Multiset.instOrderBot"));
    else {
        const auto& d = law[n[2]];
        need(raw == a.at(head.substr(2)) && app(n[2], a.at(head == "c:LE.le" ? "Preorder.toLE" : "Preorder.toLT"), 2) &&
             d[1] == n[1] && app(d[2], a.at("PartialOrder.toPreorder"), 2) && law[d[2]][1] == n[1] &&
             instance(law[d[2]][2], a, "Multiset.instPartialOrder"));
    }
    const auto x = bag(n[count - 1], a, key, 0, budget), y = bag(n[count], a, key, 0, budget);
    if (i == law.result && x == y && (head == "c:Eq" || head == "c:LE.le" || subset))
        throw Gap{"reflexive", i};
    const auto all = "forall (" + a.type + " " + key + "){";
    if (subset || disjoint)
        return all + "(@N(0) < " + x + ") ==> " + (disjoint ? "!" : "") + "(@N(0) < " + y + ")}";
    if (equal) {
        const auto eq = all + x + " == " + y + "}";
        return head == "c:Eq" ? eq : "(!" + eq + ")";
    }
    const auto le = all + x + " <= " + y + "}";
    return head == "c:LE.le" ? le : "(" + le + " && (!" + all + y + " <= " + x + "}))";
}

string Collections::vectorValue(size_t i, const Carrier& a, const string& length, size_t depth) const {
    need(depth < 32);
    const auto& n = law[i];
    if (n.kind == "ref") {
        const auto pos = position(i, scope.size());
        const auto& slot = scope[pos];
        const auto domain = domainOf(slot);
        need(slot.role == "parameter" && app(domain, a.at("Vector"), 2));
        const auto& type = law[domain];
        need(carrier(type[1], pos) == a && natural(type[2], pos) == length);
        return slot.name;
    }
    need(app(i, a.at("Vector.cast"), 5) && carrier(n[3], scope.size()) == a && natural(n[2], scope.size()) == length);
    const auto from = natural(n[1], scope.size());
    const auto pos = position(n[4], scope.size());
    const auto& witness = scope[pos];
    const auto domain = domainOf(witness);
    need(witness.role == "expects" && app(domain, "c:Eq@[1]", 3));
    const auto& eq = law[domain];
    need(law.raw(eq[1]) == "c:Nat" && natural(eq[2], pos) == from && natural(eq[3], pos) == length);
    return "transport(" + vectorValue(n[5], a, from, depth + 1) + ", " + length + ", " + witness.name + ")";
}

// Validate a mapped read against the original input and output types.
// The same rule applies at an explicit index and at a membership witness.
string Collections::vectorSource(size_t i, size_t type, size_t length, string& map) const {
    const auto depth = scope.size();
    const auto& xs = law[i];
    auto a = carrier(type, depth);
    if (xs.token == "a:5" && bare(law.raw(xs[0])) == "c:Vector.map") {
        const auto from = carrier(xs[1], depth);
        need(xs[2] == type && xs[3] == length &&
             law.raw(xs[0]) == "c:Vector.map@[" + from.level + "%2C%20" + a.level + "]");
        map = unary(xs[4], from, a);
        a = from;
        i = xs[5];
    }
    return vectorValue(i, a, natural(length, depth), 0);
}

string Collections::finiteIndex(size_t i, const string& length) const {
    const auto p = position(i, scope.size());
    const auto& fin = scope[p];
    need(fin.role == "parameter" && fin.domain && app(*fin.domain, "c:Fin", 1) &&
         natural(law[*fin.domain][1], p) == length);
    return "value(" + fin.name + ")";
}

string Collections::indexBound(size_t i, size_t proof, size_t length) const {
    const auto depth = scope.size();
    const auto size = natural(length, depth);
    if (app(i, "c:Fin.val", 2)) {
        // The pinned elaborator widens Fin n to the same n via n <= n.
        // Require the full derivation and the very same index throughout.
        const auto& val = law[i];
        const auto& lt = law[proof];
        need(val[1] == length && app(proof, "c:Fin.val_lt_of_le", 4) && lt[1] == length && lt[2] == length &&
             lt[3] == val[2] && app(lt[4], "c:of_eq_true", 2));
        const auto& eq = law[lt[4]];
        need(app(eq[1], "c:LE.le@[0]", 4) && app(eq[2], "c:Nat.le_refl._simp_1", 1) && law[eq[2]][1] == length);
        const auto& le = law[eq[1]];
        need(law.raw(le[1]) == "c:Nat" && law.raw(le[2]) == "c:instLENat" && le[3] == length && le[4] == length);
        return finiteIndex(val[2], size);
    }
    const auto index = natural(i, depth);
    const auto p = position(proof, depth);
    const auto& h = scope[p];
    const auto domain = domainOf(h);
    need(h.role == "expects" && app(domain, "c:LT.lt@[0]", 4));
    const auto& bound = law[domain];
    need(law.raw(bound[1]) == "c:Nat" && law.raw(bound[2]) == "c:instLTNat" && natural(bound[3], p) == index &&
         natural(bound[4], p) == size);
    return index;
}

// SCHEMA-030,032. Membership has an index witness local to the observation.
// The bound is required even if the value in the inaccessible arm equals
// the target. In particular no position can witness membership at size zero.
string Collections::vectorMember(const Node& n) const {
    const auto depth = scope.size();
    const auto a = carrier(n[1], depth);
    need(law.raw(n[0]) == a.many("Membership.mem", 2));
    const auto& t = law[n[2]];
    const auto& dict = law[n[3]];
    size_t input = n[4];
    size_t length{};
    if (app(n[2], a.at("Vector"), 2)) {
        need(t[1] == n[1] && app(n[3], a.at("Vector.instMembership"), 2) && dict[1] == n[1] && dict[2] == t[2]);
        length = t[2];
    } else {
        const bool list = app(n[2], a.at("List"), 1);
        if (!list && !app(n[2], a.at("Array"), 1))
            return {};
        const auto& view = law[input];
        need(t[1] == n[1] && instance(n[3], a, list ? "List.instMembership" : "Array.instMembership") &&
             app(input, a.at(list ? "Vector.toList" : "Vector.toArray"), 3) && view[1] == n[1]);
        length = view[2];
        input = view[3];
    }
    const auto& xs = law[input];
    string map;
    const auto source = vectorSource(input, n[1], length, map);
    const auto target = n[5];
    const auto& item = law[target];
    const auto y = !map.empty() && item.token == "a:1" && item[0] == xs[4]
                       ? map + "(" + value(item[1], carrier(xs[1], depth)) + ")"
                       : value(target, a);
    const auto j = "position" + to_string(depth);
    const auto h = "inRange" + to_string(depth);
    const auto valid = "(" + j + " < size(" + source + "))";
    auto read = "at(" + source + ", " + j + ", " + h + ")";
    if (!map.empty())
        read = map + "(" + read + ")";
    return "exists (@N " + j + "){(" + valid + " && (branch(" + valid + ", " + h + ", " + read + ", " + y +
           ") == " + y + "))}";
}

// A BEq projection need not be symmetric, reflexive or even related to
// equality. Only an explicit LawfulBEq premise supplies both directions.
string Collections::comparison(size_t dictionary, const Carrier& a) const {
    const auto p = position(dictionary, scope.size());
    const auto& d = scope[p];
    const auto domain = domainOf(d);
    need(d.role == "instance" && d.model == "boolean-comparison" && app(domain, a.at("BEq"), 1) &&
         carrier(law[domain][1], p) == a);
    return d.name;
}

string Collections::comparisonUse(const Node& n) const {
    const auto depth = scope.size();
    const auto& head = law.raw(n[0]);
    need(n.token == "a:4" || n.token == "a:2");
    const auto a = carrier(n[1], depth);
    const auto d = comparison(n[2], a);
    if (n.token == "a:4") {
        need(head == a.at("BEq.beq"));
        return d + "(" + value(n[3], a) + ", " + value(n[4], a) + ")";
    }
    const auto x = "testLeft" + to_string(depth);
    const auto y = "testRight" + to_string(depth);
    const auto prefix = "forall (" + a.type + " " + x;
    if (head == a.at("ReflBEq"))
        return prefix + "){holds(" + d + "(" + x + ", " + x + "))}";
    need(head == a.at("LawfulBEq"));
    return prefix + ", " + a.type + " " + y + "){(holds(" + d + "(" + x + ", " + y + ")) <==> (" + x + " == " + y +
           "))}";
}

// Observe the Boolean result only where the source tests it against a
// literal. Keep the read in the branch that binds its own bound proof.
string Collections::vectorTest(size_t i) const {
    const auto& n = law[i];
    need(app(i, "c:Eq@[1]", 3) && law.raw(n[1]) == "c:Bool");
    const auto& literal = law.raw(n[3]);
    need(literal == "c:Bool.true" || literal == "c:Bool.false");
    const auto& test = law[n[2]];
    need(test.token == "a:4" || test.token == "a:5");
    const auto depth = scope.size();
    const auto a = carrier(test[1], depth);
    const bool contains = app(n[2], a.at("Vector.contains"), 5);
    const bool all = app(n[2], a.at("Vector.all"), 4);
    need(contains || all || app(n[2], a.at("Vector.any"), 4));
    string map;
    const auto source = vectorSource(test[contains ? 4 : 3], test[1], test[2], map);
    const auto j = "position" + to_string(depth);
    const auto h = "inRange" + to_string(depth);
    const auto valid = "(" + j + " < size(" + source + "))";
    auto read = "at(" + source + ", " + j + ", " + h + ")";
    if (!map.empty())
        read = map + "(" + read + ")";
    const auto bit = contains ? comparison(test[3], a) + "(" + value(test[5], a) + ", " + read + ")"
                              : unary(test[4], a, {"bool", "0"}) + "(" + read + ")";
    const auto guarded = "holds(branch(" + valid + ", " + h + ", " + bit + ", decide(false)))";
    const auto quantified =
        string(all ? "forall" : "exists") + " (@N " + j + "){(" + valid + (all ? " ==> " : " && ") + guarded + ")}";
    return literal == "c:Bool.true" ? quantified : "(!" + quantified + ")";
}

string Collections::vector(size_t i, Strings* bounds) const {
    const auto& n = law[i];
    const auto& raw = law.raw(n[0]);
    const auto head = bare(raw);
    const auto depth = scope.size();
    if (head == "c:Membership.mem" && n.args.size() == 6)
        return vectorMember(n);
    if (head == "c:Vector.cast" && n.args.size() == 6)
        return vectorValue(i, carrier(n[3], depth), natural(n[2], depth), 0);
    if ((head == "c:Eq" || head == "c:Ne") && n.args.size() == 4) {
        if (head == "c:Eq" && law.raw(n[1]) == "c:Bool")
            return vectorTest(i);
        const auto& t = law[n[1]];
        if (t.token != "a:1")
            return {};
        const auto op = bare(law.raw(t[0]));
        if (op != "c:List" && op != "c:Array")
            return {};
        const auto a = carrier(t[1], depth);
        need(raw == head + "@[" + a.up() + "]" && law.raw(t[0]) == a.at(op.substr(2)));
        const auto view = a.at(op == "c:List" ? "Vector.toList" : "Vector.toArray");
        const auto& x = law[n[2]];
        const auto& y = law[n[3]];
        need(app(n[2], view, 3) && app(n[3], view, 3) && x[1] == t[1] && y[1] == t[1] && x[2] == y[2]);
        const auto len = natural(x[2], depth);
        const auto left = vectorValue(x[3], a, len, 0), right = vectorValue(y[3], a, len, 0);
        if (head == "c:Eq" && left == right && i == law.result)
            throw Gap{"reflexive", i};
        return "(" + left + (head == "c:Eq" ? " == " : " != ") + right + ")";
    }
    if ((head == "c:Array.size" || head == "c:List.length") && n.args.size() == 3) {
        const auto a = carrier(n[1], depth);
        const auto& s = law[n[2]];
        need(raw == a.at(head.substr(2)) &&
             app(n[2], a.at(head == "c:Array.size" ? "Vector.toArray" : "Vector.toList"), 3) && s[1] == n[1]);
        return "size(" + vectorValue(s[3], a, natural(s[2], depth), 0) + ")";
    }
    if (!bounds || depth != law.binders.size())
        return {};
    string source, index, map;
    if (head == "c:Vector.get" && n.args.size() == 5) {
        const auto a = carrier(n[1], depth);
        need(raw == a.at("Vector.get"));
        source = vectorSource(n[3], n[1], n[2], map);
        index = finiteIndex(n[4], natural(n[2], depth));
    } else if (head == "c:GetElem.getElem" && n.args.size() == 9) {
        const auto a = carrier(n[3], depth);
        const auto& ty = law[n[1]];
        const auto& d = law[n[5]];
        need(raw == "c:GetElem.getElem@[" + a.level + "%2C%200%2C%20" + a.level + "]" && app(n[1], a.at("Vector"), 2) &&
             law.raw(n[2]) == "c:Nat" && ty[1] == n[3] && app(n[5], a.at("Vector.instGetElemNatLt"), 2) &&
             d[1] == ty[1] && d[2] == ty[2]);
        const auto& xs = law[n[4]];
        need(xs.kind == "lambda" && xs[0] == n[1]);
        const auto& idx = law[xs[1]];
        need(idx.kind == "lambda" && idx[0] == n[2] && app(idx[1], "c:LT.lt@[0]", 4));
        const auto& lt = law[idx[1]];
        need(lt[1] == n[2] && law.raw(lt[2]) == "c:instLTNat" && law.raw(lt[3]) == "v:0" && law[ty[2]].kind == "ref" &&
             law[lt[4]].kind == "ref" && law[lt[4]].index() >= 2 && law[lt[4]].index() - 2 == law[ty[2]].index());
        source = vectorSource(n[6], n[3], ty[2], map);
        index = indexBound(n[7], n[8], ty[2]);
    } else {
        return {};
    }
    // The guard is a checked consequence of the Fin or LT binder and the
    // exact size. Keep both original binders. Never hoist out of a lambda.
    const auto bound = " : (" + index + " < size(" + source + "))";
    const auto earlier = std::find_if(bounds->begin(), bounds->end(), [&](const string& fact) {
        return fact.starts_with("vectorBound") && fact.ends_with(bound);
    });
    const auto h = earlier == bounds->end() ? "vectorBound" + to_string(i) : earlier->substr(0, earlier->find(' '));
    if (earlier == bounds->end())
        bounds->push_back(h + bound);
    const auto read = "at(" + source + ", " + index + ", " + h + ")";
    return map.empty() ? read : map + "(" + read + ")";
}

string Collections::expression(size_t i, Set& features, const Render& term, Strings* bounds) const {
    const auto& n = law[i];
    const auto op = bare(law.raw(n[0]));
    try {
        if (op == "c:BEq.beq" || op == "c:ReflBEq" || op == "c:LawfulBEq") {
            const auto result = comparisonUse(n);
            features.insert("comparison-use");
            return result;
        }
        if (op == "c:ite" && n.args.size() == 6) {
            const auto a = carrier(n[1], scope.size());
            need(app(i, "c:ite@[" + a.up() + "]", 5));
            const auto guard = decisionCall(n[2], n[3]);
            const auto yes = choiceArm(n[4], a), no = choiceArm(n[5], a);
            features.insert("decision-choice");
            return "(holds(" + guard + ") ? " + yes + " : " + no + ")";
        }
        if (app(i, "c:Decidable.decide", 2)) {
            const auto bit = decisionCall(n[1], n[2]);
            features.insert("decision-bit");
            return bit;
        }
        if (op == "c:HMul.hMul" || op == "c:HPow.hPow" || op == "c:HAdd.hAdd" || op == "c:HSMul.hSMul" ||
            op == "c:OfNat.ofNat") {
            auto f = projection(n);
            if (!f.empty()) {
                if (n.args.size() == 4) {
                    features.insert("monoid-field");
                    return f;
                }
                if (law[n[5]].kind == "ref")
                    value(n[5], carrier(n[1], scope.size()));
                if (law[n[6]].kind == "ref")
                    value(n[6], carrier(n[2], scope.size()));
                const auto x = term(n[5]), y = term(n[6]);
                features.insert("monoid-field");
                return op == "c:HPow.hPow" ? f + "(" + y + ", " + x + ")" : f + "(" + x + ", " + y + ")";
            }
            return {};
        }
        if (op == "c:Vector.cast" || op == "c:Vector.get" || op == "c:GetElem.getElem" || op == "c:Array.size" ||
            op == "c:List.length" || op == "c:Eq" || op == "c:Ne" || op == "c:Membership.mem") {
            auto text = vector(i, bounds);
            if (!text.empty()) {
                features.insert("vector-observation");
                return text;
            }
        }
        auto text = observe(i);
        if (!text.empty())
            features.insert("bag-observation");
        return text;
    } catch (const Unsupported&) {
        return {};
    }
}
} // namespace math::general
