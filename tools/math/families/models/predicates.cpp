// SPEC: SCHEMA-041..044,052. Only mutate the parsed copy of each pinned D1.
#include "predicates.hpp"

#include "general_collections.hpp"
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using math::check;
using math::general::Bound;
using math::general::Collections;
using std::size_t;
using std::string;
struct Case {
    math::Law law;
    std::vector<Bound> slots;
    math::Strings conditions;
    explicit Case(math::Law input) : law(std::move(input)) {
        for (const auto& b : law.binders) {
            string model;
            if (law[b.domain].kind == "apply" && law.raw(law[b.domain][0]) == "c:Decidable") {
                const auto type = Collections(law, slots).domain(b, {}, {}, conditions, model);
                check(type == "bool" && model == "decidable-proposition", "decision domain");
            }
            slots.push_back({"x" + std::to_string(slots.size()), b.role, model, b.domain});
        }
    }
    size_t find(const string& head) const {
        for (size_t i = 0; i < law.nodes.size(); ++i)
            if (law[i].kind == "apply" && math::bare(law.raw(law[i][0])) == head)
                return i;
        throw std::runtime_error("missing application " + head);
    }
    string observe(size_t i) const {
        return Collections(law, slots).setObservation(i);
    }
    string decision(size_t i) const {
        math::Set features;
        return Collections(law, slots).expression(i, features, {}, nullptr);
    }
    void mutate(size_t root, const string& head, string replacement) {
        auto& token = law.nodes.at(law[find(head)][0]).token;
        check(!observe(root).empty(), "unrecognized original " + head);
        token.swap(replacement);
        check(observe(root).empty(), "accepted mutated " + head);
        token.swap(replacement);
    }
};
} // namespace

void testPredicates(const math::Path& records, const math::Path& roles) {
    std::map<string, string> metadata;
    math::rows(roles, [&](const auto& row) {
        const auto v = math::split(row);
        check(v.size() == 2 && metadata.emplace(v[0], v[1]).second, "invalid set roles");
    });
    const auto count = metadata.size();
    std::map<string, Case> samples;
    math::rows(records, [&](const auto& row) {
        const auto v = math::split(row);
        check(v.size() == 7 && v[0] == "D1" && v[1] == "lean", "invalid set D1");
        const auto& r = metadata.at(v[2]);
        if (v[2] == "Set.union_assoc" || v[2] == "Set.mem_insert_iff" || v[2] == "Set.ssubset_def" ||
            v[2] == "Set.mem_inter_iff" || v[2] == "decide_eq_decide" || v[2] == "decide_true" ||
            v[2] == "Lean.Omega.ite_disjunction")
            samples.try_emplace(v[2], math::lower(v[4], v[1], v[3], r == "-" ? "" : r, "prop"));
        metadata.erase(v[2]);
    });
    check(metadata.empty(), "missing set D1");
    auto& join = samples.at("Set.union_assoc");
    const auto root = join.law.result;
    check(join.observe(root).find("((x1(element4) || x2(element4)) || x3(element4))") != string::npos,
          "nested union lost order");
    join.mutate(root, "c:Eq", "c:Eq@[u]");
    join.mutate(root, "c:Set.instUnion", "c:Set.instInter@[u]");
    join.mutate(root, "c:Union.union", "c:Union.union@[v]");
    join.slots.at(1).domain = join.slots.at(0).domain;
    check(join.observe(root).empty(), "wrong predicate type");
    auto& insert = samples.at("Set.mem_insert_iff");
    const auto mem = insert.law[insert.law.result][1];
    check(insert.observe(mem) == "((x1 == x2) || x3(x1))", "insert or member order");
    insert.mutate(mem, "c:Set.instInsert", "c:Set.instInsert@[0]");
    insert.mutate(mem, "c:Set.instMembership", "c:unknown");
    insert.mutate(mem, "c:Membership.mem", "c:Membership.mem@[u%2C%20v]");
    insert.law.nodes.at(mem).args.pop_back();
    check(insert.observe(mem).empty(), "partial membership");
    auto& inter = samples.at("Set.mem_inter_iff");
    const auto lhs = inter.law[inter.law.result][1];
    check(inter.observe(lhs) == "(x2(x1) && x3(x1))", "intersection at different points");
    inter.mutate(lhs, "c:Set.instInter", "c:Set.instUnion@[u]");
    auto& strict = samples.at("Set.ssubset_def");
    const auto before = strict.find("c:HasSSubset.SSubset");
    check(strict.observe(before).find("&& (!forall") != string::npos, "lost strictness");
    strict.mutate(before, "c:Set.instHasSSubset", "c:Set.instHasSubset@[u]");
    auto& dec = samples.at("decide_eq_decide");
    const auto& eq = dec.law[dec.law[dec.law.result][1]];
    const auto bit = eq[2];
    check(dec.conditions == math::Strings{"(holds(x2) <==> x0)", "(holds(x3) <==> x1)"} && dec.decision(bit) == "x2",
          "decision evidence missing or permuted");
    dec.law.nodes.at(bit).args.at(2) = dec.law[eq[3]][2];
    check(dec.decision(bit).empty(), "wrong proposition for decision");
    auto& truth = samples.at("decide_true");
    check(truth.conditions == math::Strings{"(holds(x0) <==> true)"}, "constant decision");
    auto& ite = samples.at("Lean.Omega.ite_disjunction");
    const auto choice = ite.find("c:ite");
    check(ite.decision(choice) == "(holds(x2) ? x3 : x4)", "typed arms");
    auto& op = ite.law.nodes.at(ite.law[choice][0]).token;
    const auto original = op;
    op = "c:ite@[0]";
    check(ite.decision(choice).empty(), "wrong result universe");
    op = original;
    ite.law.nodes.at(choice).args.at(5) = ite.law[choice][3];
    check(ite.decision(choice).empty(), "ill-typed conditional");
    std::cout << count << " predicate records accounted, mutations passed\n";
}
