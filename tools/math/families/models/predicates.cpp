// SPEC: SCHEMA-041..044,052. Only mutate the parsed copy of each pinned D1.
#include "predicates.hpp"

#include "general.hpp"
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
    math::Strings fields;
    explicit Case(math::Law input) : law(std::move(input)) {
        for (const auto& b : law.binders) {
            auto model = Collections(law, slots).orderBinder(b, fields, conditions);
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
        const Collections model(law, slots);
        auto order = model.orderObservation(i);
        if (!order.empty())
            return order;
        return model.predicateObservation(i);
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
            v[2] == "Lean.Omega.ite_disjunction" || v[2] == "Set.disjoint_iff" || v[2] == "Set.bijOn_id" ||
            v[2] == "Set.subsingleton_or_nontrivial" || v[2] == "Set.image_comp" || v[2] == "Set.preimage_compl" ||
            v[2] == "Set.image_subset_iff" || v[2] == "Set.invOn_id" || v[2] == "Set.injective_iff_injOn_univ" ||
            v[2] == "Set.nontrivial_univ_iff" || v[2] == "Set.subsingleton_univ_iff" || v[2] == "Fin.le_of_injective" ||
            v[2] == "Fin.pos'" || v[2] == "Function.Commute.symm" || v[2] == "le_refl" || v[2] == "le_of_lt" ||
            v[2] == "le_antisymm" || v[2] == "inf_le_left" || v[2] == "sup_comm" || v[2] == "inf_sup_self" ||
            v[2] == "ge_iff_le" || v[2] == "Set.Ioc_subset_Icc_self" || v[2] == "Set.Icc_inter_Icc" ||
            v[2] == "bddAbove_Icc" || v[2] == "covBy_iff_wcovBy_and_lt" || v[2] == "isGLB_upperBounds" ||
            v[2] == "isUpperSet_Ici" || v[2] == "Maximal.prop" || v[2] == "Monotone.comp" ||
            v[2] == "StrictAnti.antitone" || v[2] == "StrictMonoOn.mono")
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
    auto& sep = samples.at("Set.disjoint_iff");
    const auto separated = sep.find("c:Disjoint");
    check(sep.observe(separated) == "forall (x0 element3){(x1(element3) ==> (!x2(element3)))}", "set disjointness");
    sep.mutate(separated, "c:Preorder.toLE", "c:Preorder.toLT@[u]");
    sep.mutate(separated, "c:Set.instBoundedOrder", "c:Set.instBoundedOrder@[v]");
    sep.mutate(separated, "c:SemilatticeInf.toPartialOrder", "c:SemilatticeSup.toPartialOrder@[u]");
    auto& composition = samples.at("Set.image_comp");
    const auto image = composition.law.result;
    check(composition.observe(image).find("x3(x4(source") != string::npos, "function composition order");
    composition.mutate(image, "c:Function.comp", "c:Function.comp@[u_1%2C%20u_2%2C%20u_3]");
    composition.mutate(image, "c:Set.image", "c:Set.image@[0%2C%200]");
    auto& operands = composition.law.nodes.at(composition.find("c:Function.comp")).args;
    std::swap(operands.at(4), operands.at(5));
    check(composition.observe(image).empty(), "composed unrelated functions");
    auto& pre = samples.at("Set.preimage_compl");
    bool reflexive = false;
    try {
        pre.observe(pre.law.result);
    } catch (const math::general::Gap& gap) {
        reflexive = gap.reason == "reflexive" && gap.node == pre.law.result;
    }
    check(reflexive, "counted definitional equality as a new candidate");
    auto& inclusion = samples.at("Set.image_subset_iff");
    check(inclusion.observe(inclusion.law[inclusion.law.result][1]).find("exists (x0 source") != string::npos,
          "image without a preimage witness");
    const auto backward = inclusion.law[inclusion.law.result][2];
    check(inclusion.observe(backward).find("x3(x4(element5))") != string::npos, "preimage direction");
    inclusion.mutate(backward, "c:Set.preimage", "c:Set.preimage@[u_2%2C%20u_1]");
    auto& bij = samples.at("Set.bijOn_id");
    const auto observed = bij.observe(bij.law.result);
    check(observed.find("exists (x0 argument") != string::npos && observed.find("forall (x0 other") != string::npos,
          "bijectivity lost surjectivity or injectivity");
    bij.mutate(bij.law.result, "c:id", "c:id@[u_1]");
    auto& cardinality = samples.at("Set.subsingleton_or_nontrivial");
    check(cardinality.observe(cardinality.find("c:Set.Subsingleton")).find(" == ") != string::npos &&
              cardinality.observe(cardinality.find("c:Set.Nontrivial")).find(" != ") != string::npos,
          "distinctness of witnesses");
    auto& inv = samples.at("Set.invOn_id");
    check(inv.observe(inv.law.result).find(" && forall") != string::npos, "lost inverse direction");
    inv.mutate(inv.law.result, "c:Set.InvOn", "c:Set.LeftInvOn@[u_1%2C%20u_1]");
    auto& inj = samples.at("Set.injective_iff_injOn_univ");
    const auto injective = inj.find("c:Function.Injective");
    check(inj.observe(injective).find("x2(argument3) == x2(other3)") != string::npos, "injectivity premises");
    inj.mutate(injective, "c:Function.Injective", "c:Function.Injective@[u_1%2C%20u_2]");
    auto& multiple = samples.at("Set.nontrivial_univ_iff");
    const auto many = multiple.find("c:Nontrivial");
    check(multiple.observe(many).starts_with("exists (x0 member1){exists"), "missing distinct pair");
    multiple.mutate(many, "c:Nontrivial", "c:Nontrivial@[u+1]");
    auto& single = samples.at("Set.subsingleton_univ_iff");
    single.mutate(single.find("c:Subsingleton"), "c:Subsingleton", "c:Subsingleton@[u]");
    auto& fin = samples.at("Fin.le_of_injective");
    const auto premise = fin.law.binders.back().domain;
    fin.slots.pop_back();
    check(fin.observe(premise).starts_with("forall (@Fin<x0> argument3){forall (@Fin<x0> other3)"),
          "finite domain bounds");
    std::swap(fin.law.nodes.at(premise).args.at(1), fin.law.nodes.at(premise).args.at(2));
    check(fin.observe(premise).empty(), "swapped finite domains");
    auto& positive = samples.at("Fin.pos'");
    positive.slots.pop_back();
    check(positive.observe(positive.law.binders.back().domain) == "exists (@Fin<x0> member1){true}",
          "assumed nonempty finite domain");
    auto& commute = samples.at("Function.Commute.symm");
    check(commute.observe(commute.law.result).find("x2(x1(argument4)) == x1(x2(argument4))") != string::npos,
          "wrong composition order");
    commute.mutate(commute.law.result, "c:Function.Commute", "c:Function.Semiconj@[u_1%2C%20u_1]");
    auto& primitive = samples.at("ge_iff_le");
    check(primitive.fields == math::Strings{"@Fn<x0,x0,@Prop> x1"} && primitive.conditions.empty(),
          "unlawful assumptions on LE");
    check(primitive.observe(primitive.find("c:GE.ge")) == "x1(x3, x2)", "GE order");
    auto& order = samples.at("le_refl");
    check(order.conditions.size() == 3 && order.fields.size() == 2 && order.observe(order.law.result) == "x1(x2, x2)",
          "preorder assumptions");
    order.mutate(order.law.result, "c:Preorder.toLE", "c:Preorder.toLT@[u_1]");
    order.mutate(order.law.result, "c:Preorder", "c:PartialOrder@[u_1]");
    order.mutate(order.law.result, "c:LE.le", "c:LE.le@[v]");
    auto& lt = samples.at("le_of_lt");
    lt.slots.pop_back();
    check(lt.observe(lt.law.binders.back().domain) == "x1Strict(x2, x3)" &&
              lt.conditions.back().find("(!x1(orderB1, orderA1))") != string::npos,
          "strict order projection");
    const auto& partial = samples.at("le_antisymm");
    check(partial.conditions.size() == 4 && partial.conditions.back().find("orderA1 == orderB1") != string::npos,
          "missing antisymmetry");
    auto& lower = samples.at("inf_le_left");
    check(lower.conditions.size() == 7 && lower.observe(lower.law.result) == "x1(x1Meet(x2, x3), x2)",
          "meet is a lower bound");
    lower.mutate(lower.law.result, "c:PartialOrder.toPreorder", "c:unknown");
    auto& upper = samples.at("sup_comm");
    const auto sup = upper.law[upper.law.result][2];
    check(upper.fields.size() == 3 && upper.conditions.size() == 7 && upper.observe(sup) == "x1Join(x2, x3)",
          "join operation");
    upper.mutate(sup, "c:SemilatticeSup.toMax", "c:SemilatticeInf.toMin@[u]");
    auto& lattice = samples.at("inf_sup_self");
    const auto meet = lattice.law[lattice.law.result][2];
    check(lattice.fields.size() == 4 && lattice.conditions.size() == 10 &&
              lattice.observe(meet) == "x1Meet(x2, x1Join(x2, x3))",
          "lattice operation order");
    lattice.mutate(meet, "c:Lattice.toSemilatticeInf", "c:Lattice.toSemilatticeSup@[u]");
    lattice.mutate(meet, "c:Max.max", "c:Min.min@[u]");
    lattice.law.nodes.at(meet).args.at(4) = lattice.law[meet][2];
    check(lattice.observe(meet).empty(), "dictionary as operand");
    auto& interval = samples.at("Set.Ioc_subset_Icc_self");
    check(interval.observe(interval.law.result).find("x1Strict(x2, element4) && x1(element4, x3)") != string::npos,
          "open left endpoint");
    interval.mutate(interval.law.result, "c:Set.Ioc", "c:Set.Ioc@[v]");
    interval.mutate(interval.law.result, "c:Set.Icc", "c:Set.Ici@[u_1]");
    auto& overlap = samples.at("Set.Icc_inter_Icc");
    const auto combined = overlap.observe(overlap.law.result);
    check(combined.find("x1Join(") != string::npos && combined.find("x1Meet(") != string::npos, "lattice endpoints");
    auto& bounded = samples.at("bddAbove_Icc");
    check(bounded.observe(bounded.law.result).starts_with("exists (x0 candidate4){forall (x0 boundMember"),
          "missing upper bound witness");
    bounded.mutate(bounded.law.result, "c:Preorder.toLE", "c:Preorder.toLT@[u_1]");
    auto& covers = samples.at("covBy_iff_wcovBy_and_lt");
    const auto strong = covers.find("c:CovBy"), weak = covers.find("c:WCovBy");
    check(covers.observe(strong).starts_with("(x1Strict(x2, x3) && forall") &&
              covers.observe(weak).starts_with("(x1(x2, x3) && forall"),
          "incorrect weak cover");
    covers.mutate(strong, "c:Preorder.toLT", "c:Preorder.toLE@[u_1]");
    auto& bounds = samples.at("isGLB_upperBounds");
    const auto glb = bounds.find("c:IsGLB");
    check(bounds.observe(glb).find("x1(candidate4, x3)") != string::npos, "greatest lower bound direction");
    bounds.mutate(glb, "c:upperBounds", "c:upperBounds@[0]");
    auto& closed = samples.at("isUpperSet_Ici");
    check(closed.observe(closed.law.result).find("x1(candidate3, neighbor3)") != string::npos, "upward closure");
    auto& maximal = samples.at("Maximal.prop");
    maximal.slots.pop_back();
    check(maximal.observe(maximal.find("c:Maximal")).find("x1(x3, candidate4) ==> x1(candidate4, x3)") != string::npos,
          "maximality cannot require a greatest element");
    auto& mono = samples.at("Monotone.comp");
    check(mono.observe(mono.law.result).find("x5(x6(x7(first10)), x6(x7(second10)))") != string::npos,
          "mixed monotone dictionaries");
    mono.mutate(mono.law.result, "c:Function.comp", "c:Function.comp@[u+1%2C%20w+1%2C%20v+1]");
    auto& anti = samples.at("StrictAnti.antitone");
    check(anti.observe(anti.law.result).find("x3(x4(second6), x4(first6))") != string::npos, "antitone reversal");
    anti.mutate(anti.law.result, "c:PartialOrder.toPreorder", "c:unknown");
    auto& restricted = samples.at("StrictMonoOn.mono");
    const auto text = restricted.observe(restricted.law.result);
    check(text.find("x3(first9)") != string::npos && text.find("x3(second9)") != string::npos &&
              text.find("x5Strict(first9, second9)") != string::npos,
          "lost monotone domain or strictness");
    auto& arguments = restricted.law.nodes.at(restricted.law.result).args;
    std::swap(arguments.at(3), arguments.at(4));
    check(restricted.observe(restricted.law.result).empty(), "reversed monotone dictionaries");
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
