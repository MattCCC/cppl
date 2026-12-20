// SPEC: SCHEMA-028, SCHEMA-037, SCHEMA-042, SCHEMA-052.
// Resolve only exact applications of the pinned Lean instances. A custom
// dictionary is a dependency even if the operation has the same spelling.
#include "general_models.hpp"

#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <string>

namespace math::general {
std::optional<Model> operation(const Law& law, const Node& n) {
    const auto& head = law.raw(n[0]);
    const auto count = n.args.size() - 1;
    if (count == 2) {
        static const std::map<string, string> infix{{"c:Nat.add", "+"}, {"c:Nat.mul", "*"}, {"c:Nat.le", "<="},
                                                    {"c:Nat.lt", "<"},  {"c:Int.add", "+"}, {"c:Int.mul", "*"},
                                                    {"c:Int.sub", "-"}, {"c:Int.le", "<="}, {"c:Int.lt", "<"}};
        if (infix.contains(head))
            return Model{Op::Infix, infix.at(head), n[1], n[2]};
        static const std::map<string, string> native{{"c:Nat.sub", "natSub"},     {"c:Nat.mod", "natMod"},
                                                     {"c:Nat.div", "natDiv"},     {"c:Int.ediv", "euclidDiv"},
                                                     {"c:Int.emod", "euclidMod"}, {"c:Int.tdiv", "truncDiv"},
                                                     {"c:Int.tmod", "truncMod"}};
        if (native.contains(head))
            return Model{Op::Call, native.at(head), n[1], n[2]};
        if (head == "c:Fin.val")
            return Model{Op::Unary, "value", n[2]};
        if (head == "c:List.length@[0]")
            return Model{Op::Unary, "size", n[2]};
    }
    if (count == 0)
        return {};
    const auto& carrier = law.raw(n[1]);
    const bool natural = carrier == "c:Nat";
    const bool integer = carrier == "c:Int";
    if (count == 3 && head == "c:OfNat.ofNat@[0]" && (natural || integer)) {
        const auto& d = law[n[3]];
        if (law[n[2]].kind == "number" && d.token == "a:1" && d[1] == n[2] &&
            law.raw(d[0]) == (natural ? "c:instOfNatNat" : "c:instOfNat"))
            return Model{Op::Literal, natural ? "@N" : "@Z", n[2]};
    }
    if (count == 3 && integer) {
        if (head == "c:Neg.neg@[0]" && law.raw(n[2]) == "c:Int.instNegInt")
            return Model{Op::Negation, "-", n[3]};
        if (head == "c:Nat.cast@[0]" && law.raw(n[2]) == "c:instNatCastInt")
            return Model{Op::Unary, "toInt", n[3]};
    }
    if (count == 4 && (head == "c:LE.le@[0]" || head == "c:LT.lt@[0]")) {
        const auto cls = head.substr(2, 2);
        const string sign = cls == "LE" ? "<=" : "<";
        if ((integer || natural) && law.raw(n[2]) == (natural ? "c:inst" + cls + "Nat" : "c:Int.inst" + cls + "Int"))
            return Model{Op::Infix, sign, n[3], n[4]};
        const auto& ty = law[n[1]];
        const auto& d = law[n[2]];
        if (ty.token == "a:1" && d.token == "a:1" && law.raw(ty[0]) == "c:Fin" &&
            law.raw(d[0]) == "c:inst" + cls + "Fin" && ty[1] == d[1])
            return Model{Op::ProjectOrder, sign, n[3], n[4]};
    }
    if (count != 6 || (!natural && !integer) || n[1] != n[2] || n[2] != n[3])
        return {};
    const auto& dict = law[n[4]];
    if (dict.token != "a:2" || dict[1] != n[1])
        return {};
    static const std::map<string, string> operators{
        {"Add", "+"}, {"Sub", "-"}, {"Mul", "*"}, {"Div", "Div"}, {"Mod", "Mod"}};
    for (const auto& [cls, op] : operators) {
        if (head != "c:H" + cls + ".h" + cls + "@[0%2C%200%2C%200]")
            continue;
        const bool div = cls == "Div" || cls == "Mod";
        const string expected = integer ? "c:Int.inst" + cls : div ? "c:Nat.inst" + cls : "c:inst" + cls + "Nat";
        if (law.raw(dict[0]) != "c:instH" + cls + "@[0]" || law.raw(dict[2]) != expected)
            return {};
        if (div)
            return Model{Op::Call, (natural ? "nat" : "euclid") + op, n[5], n[6]};
        if (natural && cls == "Sub")
            return Model{Op::Call, "natSub", n[5], n[6]};
        return Model{Op::Infix, op, n[5], n[6]};
    }
    return {};
}
} // namespace math::general
