// SPEC: SCHEMA-010,011,023,042,052,054,056. All terms come from the pinned
// elaborated corpus. Mutate individual edges, never an accepted source.
#include "general_collections.hpp"
#include "io.hpp"
#include "law.hpp"
#include "predicates.hpp"

#include <algorithm>
#include <cstddef>
#include <exception>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using math::check;
using math::Law;
using math::Set;
using math::Strings;
using math::general::Bound;
using math::general::Collections;
using std::size_t;
using std::string;

struct Example {
    Law law;
    std::vector<Bound> slots;
    Strings guards;
    Strings domains;
    Set dependencies;
    explicit Example(Law l) : law(std::move(l)) {
        const auto dependency = [this](size_t i) {
            const auto symbol = math::bare(law.raw(i)).substr(2);
            dependencies.insert(symbol);
            return symbol;
        };
        for (const auto& b : law.binders) {
            string model;
            // Keep the original level names in the unit test. The complete
            // scan tests their ordinals against the Lean level manifest.
            const auto level = [](const string& u) {
                return u;
            };
            auto domain = Collections(law, slots).domain(b, dependency, level, guards, model);
            domains.push_back(domain);
            if (model == "comm-monoid")
                check(domain.starts_with("@Instance<CommMonoid<"), "missing dictionary");
            if (model == "add-comm-monoid")
                check(domain.starts_with("@Instance<AddCommMonoid<"), "missing additive dictionary");
            if (model == "multiplicities")
                check(domain.starts_with("@Map<"), "missing count map");
            if (model == "decidable-predicate")
                check(domain.starts_with("@Fn<") && domain.ends_with(",bool>"), "missing decision function");
            if (model == "decidable-equality" || model == "boolean-comparison")
                check(domain.starts_with("@Fn<") && std::ranges::count(domain, ',') == 2 && domain.ends_with(",bool>"),
                      "missing binary decision function");
            slots.push_back({"x" + std::to_string(slots.size()), b.role, model, b.domain});
        }
        Collections(law, slots).requireKeys(dependency);
    }
    size_t find(const string& head) const {
        for (size_t i = 0; i < law.nodes.size(); ++i)
            if (law[i].kind == "apply" && math::bare(law.raw(law[i][0])) == head)
                return i;
        throw std::runtime_error("missing application " + head);
    }
    string render(size_t i) {
        Set features;
        return Collections(law, slots).expression(i, features, [&](size_t k) { return law.raw(k); }, &guards);
    }
    void reject(const string& operation, const string& head, const string& replacement) {
        reject(find(operation), head, replacement);
    }
    void reject(size_t i, const string& head, const string& replacement) {
        check(!render(i).empty(), "unrecognized application before mutating " + head);
        auto& token = law.nodes.at(law[find(head)][0]).token;
        const auto saved = token;
        token = replacement;
        check(render(i).empty(), "accepted changed " + head);
        token = saved;
    }
};

// SCHEMA-028,042,052. Only the exact decision on the tested arguments
// can be used as the condition of an ite.
void decisions(const std::map<string, Example>& examples) {
    const auto& add = examples.at("Multiset.count_add");
    check(add.dependencies.empty() && add.guards.size() == 1 && add.slots.at(3).model == "multiplicities" &&
              add.slots.at(4).model == "multiplicities",
          "missing reflected map keys");
    check(examples.at("Multiset.add_comm").dependencies.contains("Multiset"), "invented decidable map keys");
    const auto& late = examples.at("Multiset.Nodup.inter_left");
    check(late.slots.at(1).model == "multiplicities" && late.slots.at(2).model == "decidable-equality" &&
              late.dependencies.empty() && late.guards.size() == 1,
          "decision lost between map parameters");
    auto mutated = add.law;
    mutated.nodes.at(mutated[mutated.binders.at(1).domain][0]).token = "c:DecidableEq@[0]";
    const Example mismatch(std::move(mutated));
    check(mismatch.guards.empty() && mismatch.dependencies.contains("Multiset"), "changed map key universe");
    auto noInstance = add.law;
    noInstance.binders.at(1).role = "parameter";
    check(Example(std::move(noInstance)).dependencies.contains("Multiset"), "arbitrary function allows map lookup");
    for (const string id : {"Multiset.count_singleton", "Multiset.count_replicate", "Multiset.count_cons"}) {
        auto e = examples.at(id);
        check(e.guards == Strings{"forall (x0 left1, x0 right1){(holds(x1(left1, right1)) <==> (left1 == right1))}"},
              "incomplete equality contract");
        const auto ite = e.find("c:ite");
        const auto call = e.render(ite);
        const auto args = id == "Multiset.count_replicate" ? "x3, x2" : "x2, x3";
        check(call.starts_with(string("(holds(x1(") + args + ")) ? ") &&
                  e.render(e.law[e.law.result][2]).find(call) != string::npos,
              "count and decision disagree in " + id);
        e.reject(ite, "c:DecidableEq", "c:DecidableEq@[0]");
        e.reject(ite, "c:ite", "c:ite@[2]");
        auto& comparison = e.law.nodes.at(e.law[ite][2]);
        auto& evidence = e.law.nodes.at(e.law[ite][3]);
        std::swap(evidence.args.at(1), evidence.args.at(2));
        check(e.render(ite).empty(), "reversed decision arguments");
        std::swap(evidence.args.at(1), evidence.args.at(2));
        comparison.args.at(1) = e.law[ite][1];
        check(e.render(ite).empty(), "comparison at another type");
    }
    auto filter = examples.at("Multiset.count_filter");
    const auto ite = filter.find("c:ite");
    check(filter.render(ite).starts_with("(holds(x3(x4)) ? branch(contains(x5, x4)") &&
              filter.render(ite) == filter.render(filter.law[filter.law.result][2]),
          "filtered count and conditional disagree");
    filter.reject(ite, "c:DecidablePred", "c:DecidablePred@[1]");
    auto& d = filter.law.nodes.at(filter.law[ite][3]);
    d.args.at(1) = filter.law[filter.law[ite][2]][0];
    check(filter.render(ite).empty(), "decision on a different argument");
    auto single = examples.at("Multiset.count_singleton_self");
    const auto count = single.find("c:Multiset.count");
    check(single.render(count) == "(holds(x1(x2, x2)) ? @N(1) : @N(0))", "missing explicit equality");
    single.slots.at(1).model.clear();
    check(single.render(count).empty(), "unregistered decision dictionary");

    // In the absence of an upstream instance the decoder cannot invent one.
    auto bare = examples.at("Multiset.replicate_one");
    check(bare.guards.empty() && bare.render(bare.law.result).find("holds(") == string::npos,
          "introduced a decision without a source binder");
    auto coe = examples.at("Multiset.coe_countP");
    const auto lam = coe.law[coe.law[coe.law.result][3]][2];
    check(coe.law[lam].kind == "lambda", "missing predicate lambda");
    coe.slots.push_back({"x4", "parameter", {}, coe.law[lam][0]});
    const auto bit = coe.find("c:Decidable.decide");
    check(coe.render(bit) == "x2(x4)", "lost predicate inside lambda");
    coe.slots.at(2).model.clear();
    check(coe.render(bit).empty(), "arbitrary function used as predicate decision");
}

void vectorTests(const std::map<string, Example>& examples) {
    for (const string id : {"Vector.all_eq_true'", "Vector.all_eq_false'", "Vector.any_eq_true'"}) {
        auto e = examples.at(id);
        const auto lhs = e.law[e.law.result][1];
        const auto text = e.render(lhs);
        const bool all = id.starts_with("Vector.all");
        check(text.starts_with(id == "Vector.all_eq_false'" ? "(!forall"
                               : all                        ? "forall"
                                                            : "exists") &&
                  text.find(all ? " ==> holds(branch(" : " && holds(branch(") != string::npos &&
                  text.find("x2(at(x3, position4, inRange4))") != string::npos && e.guards.empty(),
              "lost Boolean observation or lexical witness in " + id);
        e.reject(lhs, all ? "c:Vector.all" : "c:Vector.any", "c:Vector.any@[0]");
        e.reject(lhs, "c:Vector", "c:Vector@[0]");
        auto& args = e.law.nodes.at(e.law[lhs][2]).args;
        std::swap(args.at(3), args.at(4));
        check(e.render(lhs).empty(), "permuted predicate and vector");
        std::swap(args.at(3), args.at(4));
        e.slots.at(2).role = "parameter";
        check(e.render(lhs).empty(), "ordinary parameter as predicate");
    }
    auto contains = examples.at("Vector.contains_iff_exists_mem_beq");
    const auto test = contains.law[contains.law.result][1];
    check(contains.guards.empty() && contains.render(test).find("x2(x4, at(x3, position5, inRange5))") != string::npos,
          "contains must compare the key first without assuming a lawful equality");
    contains.reject(test, "c:BEq", "c:BEq@[0]");
    contains.reject(test, "c:Vector.contains", "c:Vector.contains@[0]");
    contains.slots.at(2).model = "decidable-equality";
    check(contains.render(test).empty(), "substituted DecidableEq for BEq");
    auto lawful = examples.at("Vector.contains_iff_mem");
    const auto law = lawful.find("c:LawfulBEq");
    lawful.slots.resize(3);
    check(lawful.render(law).find("holds(x2(testLeft3, testRight3)) <==> (testLeft3 == testRight3)") != string::npos,
          "missing comparison reflection");
    lawful.reject(law, "c:LawfulBEq", "c:LawfulBEq@[0]");
    auto reflexive = examples.at("Vector.isEqv_self_beq");
    reflexive.slots.resize(3);
    check(reflexive.render(reflexive.find("c:ReflBEq")) == "forall (x0 testLeft3){holds(x2(testLeft3, testLeft3))}",
          "reflexivity cannot supply equality reflection");
}

void test(std::map<string, Example>& examples) {
    decisions(examples);
    vectorTests(examples);
    auto& plus = examples.at("Multiset.add_comm");
    const auto eq = plus.find("c:Eq");
    const auto body = plus.render(eq);
    check(body.starts_with("forall (x0 occurrence") && body.find("branch(contains(") != string::npos &&
              body.find("at(x1,") != string::npos && body.find(" + ") != string::npos,
          "pointwise addition");
    plus.reject("c:Eq", "c:Multiset.instAdd", "c:Multiset.instSub@[u_1]");
    plus.reject("c:Eq", "c:instHAdd", "c:instHAdd@[0]");
    plus.reject("c:Eq", "c:Eq", "c:Eq@[u_1]");
    std::swap(plus.slots.at(1), plus.slots.at(2));
    check(plus.render(eq).empty(), "binder captured at different depth");
    for (const string id : {"Multiset.mem_ndinsert", "Multiset.mem_ndinter", "Multiset.mem_ndunion"}) {
        auto& e = examples.at(id);
        const auto lhs = e.law[e.law.result][1];
        check(e.render(lhs).find("branch(contains(") != string::npos, "missing " + id);
        e.slots.at(1).domain = e.slots.at(0).domain;
        check(e.render(lhs).empty(), "wrong decision instance in " + id);
    }
    auto& image = examples.at("Multiset.mem_map");
    const auto member = image.law[image.law.result][1];
    check(image.render(member).starts_with("exists (x0 preimageKey"), "map membership");
    const auto map = image.find("c:Multiset.map");
    auto& levels = image.law.nodes.at(image.law[map][0]).token;
    const auto pinned = levels;
    levels = "c:Multiset.map@[u_1%2C%20v]";
    check(image.render(member).empty(), "reversed map universes");
    levels = pinned;
    std::swap(image.law.nodes.at(map).args.at(1), image.law.nodes.at(map).args.at(2));
    check(image.render(member).empty(), "reversed map type arguments");
    for (const auto& [id, head] :
         std::map<string, string>{{"Multiset.count_sub", "c:Multiset.instSub"},
                                  {"Multiset.count_union", "c:Multiset.instUnion"},
                                  {"Multiset.count_inter", "c:Multiset.instInter"},
                                  {"Multiset.count_nsmul", "c:Multiset.instAddCancelCommMonoid"},
                                  {"Multiset.count_erase_self", "c:Multiset.erase"}}) {
        auto& e = examples.at(id);
        const auto count = e.law[e.law.result][2];
        check(!e.render(count).empty(), "missing " + id);
        e.law.nodes.at(e.law[e.find(head)][0]).token = "c:unknown";
        check(e.render(count).empty(), "unvalidated instance " + id);
    }
    auto& count = examples.at("Multiset.count_add");
    count.slots.at(1).role = "parameter";
    check(count.render(count.law[count.law.result][2]).empty(), "ordinary parameter as decision procedure");
    auto& filter = examples.at("Multiset.mem_filter");
    const auto filtered = filter.law[filter.law.result][1];
    check(filter.guards == Strings{"forall (x0 argument2){(holds(x2(argument2)) <==> x1(argument2))}"} &&
              filter.render(filtered).find("holds(x2(x3)) ? branch(contains(x4, x3)") != string::npos,
          "filtered membership loses predicate or count");
    filter.reject(filtered, "c:DecidablePred", "c:DecidablePred@[0]");
    filter.reject(filtered, "c:Multiset.filter", "c:Multiset.filter@[0]");
    filter.slots.at(1).role = "parameter";
    check(filter.render(filtered).empty(), "ordinary value as predicate");
    auto& commute = examples.at("Multiset.filter_comm");
    const auto statement = commute.law.result;
    const auto nested = commute.render(statement);
    check(commute.guards.size() == 2 &&
              nested.find("holds(x2(occurrence6)) ? (holds(x4(occurrence6))") != string::npos &&
              nested.find("holds(x4(occurrence6)) ? (holds(x2(occurrence6))") != string::npos,
          "filter composition lost one of its decisions");
    const auto outer = commute.law[statement][2];
    const auto inner = commute.law[outer][4];
    auto& outside = commute.law.nodes.at(outer).args;
    auto& inside = commute.law.nodes.at(inner).args;
    std::swap(outside.at(3), inside.at(3));
    check(commute.render(statement).empty(), "swapped decisions of the same type");
    std::swap(outside.at(3), inside.at(3));
    std::swap(outside.at(2), inside.at(2));
    check(commute.render(statement).empty(), "swapped predicates of the same type");
    auto& subset = examples.at("Multiset.subset_iff");
    check(subset.render(subset.find("c:HasSubset.Subset")).find(" ==> ") != string::npos, "subset by presence");
    auto& disjoint = examples.at("Multiset.disjoint_left");
    disjoint.reject("c:Disjoint", "c:Multiset.instOrderBot", "c:Multiset.instPartialOrder@[u_1]");
    auto& prod = examples.at("Multiset.prod_add");
    check(prod.domains.at(1) == "@Instance<CommMonoid<u_5, x0>>", "lost multiplicative carrier level");
    const auto& two = examples.at("Multiset.le_prod_nonempty_of_submultiplicative");
    check(two.domains.at(2) == "@Instance<CommMonoid<u_2, x0>>" &&
              two.domains.at(3) == "@Instance<CommMonoid<u_3, x1>>",
          "merged levels of two dictionaries");
    check(prod.guards.size() == 6 && prod.guards.at(3).find("x1.npow(@N(0)") != string::npos, "monoid equations");
    prod.reject("c:HMul.hMul", "c:CommMonoid.toMonoid", "c:Monoid.toSemigroup@[u_5]");
    prod.reject("c:HMul.hMul", "c:instHMul", "c:instHMul@[0]");
    auto& power = examples.at("Multiset.prod_replicate");
    check(power.render(power.find("c:HPow.hPow")) == "x1.npow(v:1, v:0)", "power argument order");
    power.slots.at(1).model.clear();
    check(power.render(power.find("c:HPow.hPow")).empty(), "unrelated dictionary");
    auto& unit = examples.at("Multiset.prod_zero");
    check(unit.render(unit.law[unit.law.result][3]) == "x1.one", "unit projection");
    auto& sum = examples.at("Multiset.sum_cons");
    check(sum.domains.at(1) == "@Instance<AddCommMonoid<u_3, x0>>", "lost additive carrier level");
    check(sum.guards.size() == 6 && sum.guards.at(3).find("x1.nsmul(@N(0), cmA) == x1.zero") != string::npos &&
              sum.guards.at(4).find("x1.add(x1.nsmul(cmN, cmA), cmA)") != string::npos,
          "additive equations");
    const auto add = sum.find("c:HAdd.hAdd");
    check(sum.render(add).starts_with("x1.add(v:1,"), "addition projection");
    sum.reject("c:HAdd.hAdd", "c:AddCommMonoid.toAddMonoid", "c:CommMonoid.toMonoid@[u_3]");
    sum.reject("c:HAdd.hAdd", "c:AddZero.toAdd", "c:AddZero.toZero@[u_3]");
    sum.reject("c:HAdd.hAdd", "c:instHAdd", "c:instHAdd@[0]");
    sum.slots.at(1).model = "comm-monoid";
    check(sum.render(add).empty(), "multiplicative dictionary for addition");
    auto& scale = examples.at("Multiset.sum_replicate");
    const auto smul = scale.find("c:HSMul.hSMul");
    check(scale.render(smul) == "x1.nsmul(v:1, v:0)", "natural scalar argument order");
    scale.reject("c:HSMul.hSMul", "c:AddMonoid.toNatSMul", "c:Monoid.toNatPow@[u_3]");
    scale.reject("c:HSMul.hSMul", "c:instHSMul", "c:instHSMul@[u_3%2C%200]");
    auto& scalarArgs = scale.law.nodes.at(smul).args;
    std::swap(scalarArgs.at(5), scalarArgs.at(6));
    check(scale.render(smul).empty(), "reversed natural scalar and carrier arguments");
    std::swap(scalarArgs.at(5), scalarArgs.at(6));
    scale.slots.at(1).role = "parameter";
    check(scale.render(smul).empty(), "ordinary parameter as additive dictionary");
    auto& zero = examples.at("Multiset.sum_zero");
    const auto neutral = zero.law[zero.law.result][3];
    check(zero.render(neutral) == "x1.zero", "zero projection");
    zero.law.nodes.at(zero.law[neutral][2]).token = "n:1";
    check(zero.render(neutral).empty(), "nonzero additive identity");
    auto& len = examples.at("Vector.length_toList");
    check(len.render(len.find("c:List.length")) == "size(x2)", "size");
    len.reject("c:List.length", "c:Vector.toList", "c:Vector.toList@[0]");
    for (const string id : {"Vector.mem_map", "Vector.mem_toArray_iff", "Vector.mem_toList_iff", "Vector.mem_cast"}) {
        auto& e = examples.at(id);
        const auto lhs = e.law[e.law.result][1];
        const auto text = e.render(lhs);
        check(text.starts_with("exists (@N position") && text.find(" && (branch(") != string::npos &&
                  text.find("inRange") != string::npos,
              "missing guarded observation " + id);
        if (id == "Vector.mem_map")
            check(text.find("x4(at(x5, position6, inRange6))") != string::npos, "lost map argument");
        if (id == "Vector.mem_cast")
            check(text.find("at(transport(x4, x2, x5)") != string::npos, "lost transport");
        const auto instance = e.law[lhs][3];
        auto& head = e.law.nodes.at(e.law[instance][0]).token;
        const auto saved = head;
        head = "c:unknown";
        check(e.render(lhs).empty(), "unknown vector membership " + id);
        head = saved;
    }
    auto& mapped = examples.at("Vector.mem_map");
    const auto memberIndex = mapped.law[mapped.law.result][1];
    auto& mapArgs = mapped.law.nodes.at(mapped.law[memberIndex][4]).args;
    std::swap(mapArgs.at(1), mapArgs.at(2));
    check(mapped.render(memberIndex).empty(), "reversed vector map carriers");
    std::swap(mapArgs.at(1), mapArgs.at(2));
    mapped.law.nodes.at(mapped.law[memberIndex][3]).args.at(2) = mapArgs.at(1);
    check(mapped.render(memberIndex).empty(), "changed membership length");
    auto& cast = examples.at("Vector.toArray_cast");
    check(cast.render(cast.find("c:Vector.cast")) == "transport(x3, x2, x4)", "transport witness");
    const auto domain = cast.slots.at(4).domain;
    if (!domain)
        throw std::runtime_error("missing equality domain");
    auto& witness = cast.law.nodes.at(*domain).args;
    std::swap(witness.at(2), witness.at(3));
    check(cast.render(cast.find("c:Vector.cast")).empty(), "reversed equality");
    auto& get = examples.at("Vector.get_eq_getElem");
    const auto getId = get.find("c:Vector.get");
    check(get.render(getId).starts_with("at(x2, value(x3), vectorBound") && get.guards.size() == 1 &&
              get.guards.front().ends_with("(value(x3) < size(x2))"),
          "dependent bound");
    const auto getElem = get.find("c:GetElem.getElem");
    check(get.render(getElem) == get.render(getId) && get.guards.size() == 1, "same finite index and bound");
    get.reject(getElem, "c:Fin.val_lt_of_le", "c:unknown");
    get.reject(getElem, "c:Nat.le_refl._simp_1", "c:unknown");
    get.reject(getElem, "c:LE.le", "c:LE.le@[1]");
    const auto lt = get.find("c:Fin.val_lt_of_le");
    auto& witnessIndex = get.law.nodes.at(lt).args.at(3);
    witnessIndex = get.law[lt][1];
    check(get.render(getElem).empty(), "proof for a different finite index");
    get.slots.at(3).domain = get.slots.at(1).domain;
    check(get.render(getId).empty(), "wrong index type");
    for (const string id : {"Vector.get_map", "Vector.getElem_map"}) {
        auto& e = examples.at(id);
        const auto lhs = e.law[e.law.result][2], rhs = e.law[e.law.result][3];
        const auto read = e.render(lhs);
        check(read.starts_with("x4(at(") && read == "x4(" + e.render(e.law[rhs][1]) + ")" && e.guards.size() == 1,
              "mapping preserves the index and its witness in " + id);
        e.reject(lhs, "c:Vector.map", "c:Vector.map@[u_2%2C%20u_1]");
        const auto source = e.find("c:Vector.map");
        auto& args = e.law.nodes.at(source).args;
        std::swap(args.at(1), args.at(2));
        check(e.render(lhs).empty(), "wrong mapped read result type");
        std::swap(args.at(1), args.at(2));
        args.at(3) = args.at(5);
        check(e.render(lhs).empty(), "wrong mapped read length");
    }
    auto& access = examples.at("Vector.getElem_cast");
    const auto k = access.law[access.law.result][2];
    check(access.render(k).starts_with("at(transport("), "bound on transported vector");
    access.law.nodes.at(access.law[access.find("c:Vector.instGetElemNatLt")][0]).token = "c:unknown";
    check(access.render(k).empty(), "unrelated access dictionary");
}
} // namespace

int main(int argc, char** argv) {
    try {
        check(argc == 5, "expected D1 and roles for collections and sets");
        std::map<string, string> roles;
        math::rows(argv[2], [&](const auto& row) {
            const auto v = math::split(row);
            check(v.size() == 2 && roles.emplace(v[0], v[1]).second, "invalid roles");
        });
        std::map<string, Example> cases;
        math::rows(argv[1], [&](const auto& row) {
            const auto v = math::split(row);
            check(v.size() == 7 && v[0] == "D1" && v[1] == "lean", "invalid D1");
            const auto& r = roles.at(v[2]);
            auto law = math::lower(v[4], v[1], v[3], r == "-" ? "" : r, "prop");
            check(cases.try_emplace(v[2], std::move(law)).second, "duplicate");
        });
        check(cases.size() == 2718 && cases.size() == roles.size(), "incomplete input");
        test(cases);
        testPredicates(argv[3], argv[4]);
        std::cout << cases.size() << " D1 records, model checks and mutations passed\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
