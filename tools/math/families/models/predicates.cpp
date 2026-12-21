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
            if (b.role == "function" && law[b.domain].product() && law[law[b.domain][1]].product()) {
                const auto type = Collections(law, slots).domain(b, {}, {}, conditions, model);
                check((type == "@Fn<x0,x0,@Prop>" || type == "@Fn<x1,x1,@Prop>") && model == "binary-relation",
                      "binary relation domain");
            }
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
        auto list = model.sequenceObservation(i);
        if (!list.empty())
            return list;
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
            v[2] == "StrictAnti.antitone" || v[2] == "StrictMonoOn.mono" || v[2] == "AntisymmRel.symm" ||
            v[2] == "IsChain.mono" || v[2] == "IsAntichain.subset" || v[2] == "Set.ordConnected_Icc" ||
            v[2] == "directedOn_of_inf_mem" || v[2] == "LT.lt.not_incompRel" || v[2] == "Symmetric.iff" ||
            v[2] == "Set.Pairwise.eq" || v[2] == "inf_sup_left" || v[2] == "instIsPartialOrderGe" ||
            v[2] == "instIsStrictOrderLt" || v[2] == "IsTrans.swap" || v[2] == "AntisymmRel.eq" ||
            v[2] == "Equivalence.comap" || v[2] == "Std.le_antisymm" || v[2] == "Set.finite_empty" ||
            v[2] == "Set.Finite.union" || v[2] == "Set.Infinite.mono" || v[2] == "Set.finite_univ_iff" ||
            v[2] == "Set.infinite_univ_iff" || v[2] == "List.mem_append" || v[2] == "List.mem_cons" ||
            v[2] == "List.mem_map" || v[2] == "List.reverse_inj" || v[2] == "List.not_mem_nil" ||
            v[2] == "List.Disjoint.symm" || v[2] == "List.Subset.trans" || v[2] == "List.pairwise_cons" ||
            v[2] == "List.IsChain.imp" || v[2] == "List.nodup_iff_pairwise_ne" || v[2] == "List.length_map" ||
            v[2] == "List.length_append")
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
    auto& mutual = samples.at("AntisymmRel.symm");
    check(mutual.observe(mutual.law.result) == "(x3(x2, x1) && x3(x1, x2))", "mutual relation");
    mutual.mutate(mutual.law.result, "c:AntisymmRel", "c:AntisymmRel@[0]");
    const auto& relation = mutual.law[mutual.law.binders.at(3).domain];
    mutual.law.nodes.at(relation[1]).args.at(0) = relation[0];
    check(mutual.observe(mutual.law.result).empty(), "unshifted second argument");
    auto& chain = samples.at("IsChain.mono");
    check(
        chain.observe(chain.law.result).find("(first6 != second6) ==> (x1(first6, second6) || x1(second6, first6))") !=
            string::npos,
        "lost comparability");
    chain.slots.at(1).model.clear();
    check(chain.observe(chain.law.result).empty(), "unchecked relation slot");
    auto& antichain = samples.at("IsAntichain.subset");
    check(antichain.observe(antichain.law.result).find("(first6 != second6) ==> (!x1(first6, second6))") !=
              string::npos,
          "lost antichain restriction");
    auto& pairwise = samples.at("Set.Pairwise.eq");
    pairwise.slots.resize(5);
    const auto pairs = pairwise.find("c:Set.Pairwise");
    check(pairwise.observe(pairs).find("x2(first5)") != string::npos, "pairwise set order");
    auto& pairArgs = pairwise.law.nodes.at(pairs).args;
    std::swap(pairArgs.at(2), pairArgs.at(3));
    check(pairwise.observe(pairs).empty(), "swapped relation and set");
    auto& symm = samples.at("Symmetric.iff");
    const auto call = symm.law[symm.law.result][1];
    const Collections binary(symm.law, symm.slots);
    check(binary.relationCall(call, {}) == "x1(x3, x4)", "binary call arity");
    symm.law.nodes.at(call).args.at(1) = symm.law[call][0];
    check(binary.relationCall(call, {}).empty(), "relation as its own argument");
    symm.slots.resize(2);
    symm.mutate(symm.find("c:Symmetric"), "c:Symmetric", "c:Symmetric@[u_1]");
    auto& directed = samples.at("directedOn_of_inf_mem");
    check(directed.observe(directed.law.result).find("x2(third4) && (x1(third4, first4) && x1(third4, second4))") !=
              string::npos,
          "directed witness with reversed order");
    directed.mutate(directed.law.result, "c:GE.ge", "c:GE.ge@[v]");
    auto& ge = directed.law.nodes.at(directed.find("c:GE.ge")).args;
    ge.at(4) = ge.at(3);
    check(directed.observe(directed.law.result).empty(), "duplicated eta operand");
    auto& incomparable = samples.at("LT.lt.not_incompRel");
    check(incomparable.observe(incomparable.find("c:IncompRel")) == "((!x3(x1, x2)) && (!x3(x2, x1)))",
          "incomparability requires both negations");
    auto& connected = samples.at("Set.ordConnected_Icc");
    check(connected.observe(connected.law.result).find("x1(first4, third4) ==> (x1(third4, second4)") != string::npos,
          "closed interval containment");
    connected.mutate(connected.law.result, "c:Set.OrdConnected", "c:Set.OrdConnected@[0]");
    auto& distrib = samples.at("inf_sup_left");
    const auto distribLeft = distrib.law[distrib.law.result][2];
    check(distrib.fields.size() == 4 && distrib.conditions.size() == 11 &&
              distrib.conditions.back().ends_with("x1Join(orderA1, x1Meet(orderB1, orderC1)))}") &&
              distrib.observe(distribLeft) == "x1Meet(x2, x1Join(x3, x4))",
          "distributivity premise and projections");
    distrib.mutate(distribLeft, "c:DistribLattice.toLattice", "c:Lattice.toSemilatticeInf@[u]");
    auto& pullback = samples.at("Equivalence.comap");
    const auto equiv = pullback.observe(pullback.law.result);
    check(equiv.find("x2(x4(first5), x4(first5))") != string::npos &&
              equiv.find("x2(x4(second5), x4(first5))") != string::npos &&
              equiv.find("x2(x4(first5), x4(third5))") != string::npos,
          "equivalence pullback");
    pullback.mutate(pullback.law.result, "c:Function.onFun", "c:Function.onFun@[u_2+1%2C%20u_1+1%2C%201]");
    auto& onArgs = pullback.law.nodes.at(pullback.find("c:Function.onFun")).args;
    std::swap(onArgs.at(4), onArgs.at(5));
    check(pullback.observe(pullback.law.result).empty(), "relation in a unary argument");
    auto& swapped = samples.at("IsTrans.swap");
    check(swapped.observe(swapped.law.result)
                  .find("x1(second3, first3) ==> (x1(third3, second3) ==> x1(third3, first3))") != string::npos,
          "swapped transitive legs");
    swapped.mutate(swapped.law.result, "c:Function.swap", "c:Function.swap@[u+1%2C%20u+1%2C%200]");
    const auto& swap = swapped.law[swapped.find("c:Function.swap")];
    swapped.law.nodes.at(swapped.law[swap[3]][1]).args.at(1) = swap[1];
    check(swapped.observe(swapped.law.result).empty(), "non-propositional result family");
    auto& partialClass = samples.at("instIsPartialOrderGe");
    const auto property = partialClass.observe(partialClass.law.result);
    check(property.find("x1(first2, first2)") != string::npos && property.find("x1(third2, first2)") != string::npos &&
              property.find("x1(second2, first2) ==> (x1(first2, second2) ==> (first2 == second2))") != string::npos,
          "partial order inherited premises");
    partialClass.mutate(partialClass.law.result, "c:IsPartialOrder", "c:IsPartialOrder@[u]");
    auto& strictClass = samples.at("instIsStrictOrderLt");
    const auto strictProperty = strictClass.observe(strictClass.law.result);
    check(strictProperty.find("(!x1Strict(first2, first2))") != string::npos &&
              strictProperty.find("x1Strict(first2, third2)") != string::npos,
          "irreflexivity and transitivity");
    strictClass.mutate(strictClass.law.result, "c:Preorder.toLT", "c:Preorder.toLE@[u]");
    auto& antiRel = samples.at("AntisymmRel.eq");
    antiRel.slots.resize(5);
    const auto assumed = antiRel.find("c:IsAntisymm");
    check(antiRel.observe(assumed).find("x3(second5, first5) ==> (first5 == second5)") != string::npos,
          "antisymmetry keeps equality");
    antiRel.mutate(assumed, "c:IsAntisymm", "c:IsAntisymm@[u_1]");
    auto& standard = samples.at("Std.le_antisymm");
    standard.slots.resize(2);
    standard.mutate(standard.find("c:Std.Antisymm"), "c:Std.Antisymm", "c:Std.Antisymm@[u]");
    auto& emptySupport = samples.at("Set.finite_empty");
    const auto emptyWitness = emptySupport.observe(emptySupport.law.result);
    check(
        emptyWitness.starts_with("exists (@Seq<x0> enumeration1){forall (x0 member1){(false <==> exists (@N ") &&
            emptyWitness.find("(position1 < size(enumeration1)) && (branch((position1 < size(enumeration1)), inRange1, "
                              "at(enumeration1, position1, inRange1), member1) == member1)") != string::npos,
        "finite support requires a guarded position");
    emptySupport.mutate(emptySupport.law.result, "c:Set.instEmptyCollection", "c:Set.instEmptyCollection@[0]");
    auto& unionSupport = samples.at("Set.Finite.union");
    check(unionSupport.observe(unionSupport.law.result).find("((x1(member5) || x2(member5)) <==> exists") !=
              string::npos,
          "support of a union requires both directions");
    unionSupport.mutate(unionSupport.law.result, "c:Set.instUnion", "c:unknown");
    auto& infiniteSupport = samples.at("Set.Infinite.mono");
    check(infiniteSupport.observe(infiniteSupport.law.result).starts_with("(!exists (@Seq<x0> "), "infinite set");
    infiniteSupport.mutate(infiniteSupport.law.result, "c:Set.Infinite", "c:Set.Infinite@[u+1]");
    auto& finiteType = samples.at("Set.finite_univ_iff");
    const auto whole = finiteType.find("c:Finite");
    check(finiteType.observe(whole).starts_with("exists (@Seq<x0> enumeration1){forall (x0 member1){exists"),
          "finite carrier must cover every member");
    finiteType.mutate(whole, "c:Finite", "c:Finite@[u]");
    auto& infiniteType = samples.at("Set.infinite_univ_iff");
    const auto never = infiniteType.find("c:Infinite");
    check(infiniteType.observe(never).starts_with("(!exists (@Seq<x0> "), "infinite carrier");
    infiniteType.mutate(never, "c:Infinite", "c:Infinite@[u]");
    auto& appended = samples.at("List.mem_append");
    const auto inAppend = appended.law[appended.law.result][1];
    const auto occurrence = appended.observe(inAppend);
    check(occurrence.find("size(x2) <= positionList4") != string::npos &&
              occurrence.find("at(x3, natSub(positionList4, size(x2)), readable4)") != string::npos,
          "concatenation uses the left length as offset");
    appended.mutate(inAppend, "c:instHAppendOfAppend", "c:unknown");
    appended.mutate(inAppend, "c:List.instMembership", "c:List.instMembership@[u_2]");
    appended.mutate(inAppend, "c:List.instAppend", "c:List.instAppend@[0]");
    const auto listDomain = appended.law.binders.at(2).domain;
    const Collections ordered(appended.law, appended.slots);
    // The domain is scoped before slot 2, not at the conclusion.
    check(ordered.sequenceType(listDomain).empty(), "stale list carrier offset");
    appended.slots.resize(2);
    check(ordered.sequenceType(listDomain) == "@Seq<x0>", "missing parametric list domain");
    auto& cons = samples.at("List.mem_cons");
    const auto inCons = cons.law[cons.law.result][1];
    const auto inTail = cons.observe(inCons);
    check(inTail.find("(positionList4 == @N(0)) && (x3 == x1)") != string::npos &&
              inTail.find("(@N(0) < positionList4)") != string::npos &&
              inTail.find("at(x2, natSub(positionList4, @N(1)), readable4)") != string::npos,
          "cons positions");
    cons.mutate(inCons, "c:List.cons", "c:List.cons@[0]");
    auto& nil = samples.at("List.not_mem_nil");
    check(nil.observe(nil.find("c:Membership.mem")) == "exists (@N positionList2){false}", "empty list position");
    auto& mapped = samples.at("List.mem_map");
    const auto inMap = mapped.law[mapped.law.result][1];
    check(mapped.observe(inMap).find("x3(preimageList") != string::npos, "missing map witness");
    mapped.mutate(inMap, "c:List.map", "c:List.map@[u_2%2C%20u_1]");
    auto& mapArgs = mapped.law.nodes.at(mapped.find("c:List.map")).args;
    std::swap(mapArgs.at(3), mapArgs.at(4));
    check(mapped.observe(inMap).empty(), "sequence used as unary map");
    auto& reverse = samples.at("List.reverse_inj");
    const auto reverseEq = reverse.law[reverse.law.result][1];
    const auto reversed = reverse.observe(reverseEq);
    check(reversed.find("natSub(natSub(size(x1), @N(1)), positionList3)") != string::npos &&
              reversed.find("(positionList3 < size(x2))") != string::npos,
          "reversal preserves position and bounds");
    reverse.mutate(reverseEq, "c:List.reverse", "c:unknown");
    auto& disjointLists = samples.at("List.Disjoint.symm");
    check(disjointLists.observe(disjointLists.law.result).find(" ==> (!exists (@N ") != string::npos,
          "disjoint list support");
    auto& subsetLists = samples.at("List.Subset.trans");
    subsetLists.mutate(subsetLists.law.result, "c:List.instHasSubset", "c:Set.instHasSubset@[u_1]");
    auto& pairsList = samples.at("List.pairwise_cons");
    const auto pairsHead = pairsList.law[pairsList.law.result][1];
    check(pairsList.observe(pairsHead).find("(earlier4 < later4)") != string::npos, "ordered pairs required");
    pairsList.mutate(pairsHead, "c:List.Pairwise", "c:List.Pairwise@[0]");
    auto& adjacent = samples.at("List.IsChain.imp");
    const auto neighbors = adjacent.observe(adjacent.law.result);
    check(neighbors.find("at(x3, (earlier6 + @N(1)), readable6)") != string::npos &&
              neighbors.find("x2(leftList6, rightList6)") != string::npos,
          "chain compares adjacent positions");
    adjacent.mutate(adjacent.law.result, "c:List.IsChain", "c:List.IsChain@[0]");
    auto& unique = samples.at("List.nodup_iff_pairwise_ne");
    const auto& equivalence = unique.law[unique.law.result];
    check(unique.observe(equivalence[1]) == unique.observe(equivalence[2]) &&
              unique.observe(equivalence[1]).find("leftList2 != rightList2") != string::npos,
          "nodup compares values");
    unique.mutate(equivalence[2], "c:Ne", "c:Ne@[u_1]");
    auto& lengthMap = samples.at("List.length_map");
    const auto length = lengthMap.law[lengthMap.law.result][2];
    check(lengthMap.observe(length) == "size(x2)", "length of mapped list");
    lengthMap.mutate(length, "c:List.map", "c:List.map@[0%2C%200]");
    auto& lengthAppend = samples.at("List.length_append");
    check(lengthAppend.observe(lengthAppend.law[lengthAppend.law.result][2]) == "(size(x1) + size(x2))",
          "append length");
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
