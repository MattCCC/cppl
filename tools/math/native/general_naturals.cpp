// SPEC: SCHEMA-028, SCHEMA-037, SCHEMA-044, SCHEMA-050..053.
// Source correspondences in ../ports/GeneralModels.lean. These total
// functions have exact, single-valued graphs, including at zero.
#include "general.hpp"
#include "general_models.hpp"
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <functional>
#include <string>
#include <tuple>

namespace math::general {
namespace {
string divides(const string& d, const string& n) {
    return "(natMod(" + n + ", " + d + ") == @N(0))";
}
string both(const string& a, const string& b) {
    return "(" + a + " && " + b + ")";
}
string forall(const string& id, const string& prop) {
    return "forall (@N " + id + "){" + prop + "}";
}
string abs_graph(const string& z, const string& x, bool clamp) {
    return "(toInt(" + z + ") == ((" + x + " < @Z(0)) ? " + (clamp ? "@Z(0)" : "(-" + x + ")") + " : " + x + "))";
}
} // namespace

string Observations::introduce(const string& operation, const string& a, const string& b) {
    const auto key = std::make_tuple(operation, a, b);
    if (const auto it = names.find(key); it != names.end())
        return it->second;
    const auto id = "model" + std::to_string(scope) + "v" + std::to_string(names.size());
    const auto d = id + "d";
    string body;
    if (operation == "gcd") {
        const auto all = forall(d, "(" + both(divides(d, a), divides(d, b)) + " ==> " + divides(d, id) + ")");
        body = both(divides(id, a), both(divides(id, b), all));
    } else if (operation == "lcm") {
        const auto all = forall(d, "(" + both(divides(a, d), divides(b, d)) + " ==> " + divides(id, d) + ")");
        body = both(divides(a, id), both(divides(b, id), all));
    } else if (operation == "sqrt") {
        const auto next = "(" + id + " + @N(1))";
        body = both("((" + id + " * " + id + ") <= " + a + ")", "(" + a + " < (" + next + " * " + next + "))");
    } else {
        check(operation == "natAbs" || operation == "toNat", "unrecognised natural result");
        body = abs_graph(id, a, operation == "toNat");
    }
    names.emplace(key, id);
    prefixes.push_back("exists (@N " + id + "){(" + body + " && ");
    return id;
}

string Observations::wrap(string prop, size_t index) const {
    // Bind operands before their consumers, in the same lexical context.
    for (auto it = prefixes.rbegin(); it != prefixes.rend(); ++it) {
        if (it->size() + prop.size() + 2 > 262144)
            throw Gap{"expansion-limit", index};
        prop = *it + prop + ")}";
    }
    return prop;
}

string additional(const Law& law, const Node& n, size_t level, Observations* graph,
                  const std::function<string(size_t)>& term) {
    const auto& op = law.raw(n[0]);
    const auto count = n.args.size() - 1;
    const auto d = "divisor" + std::to_string(level);
    if (count == 1) {
        if (op == "c:Nat.Prime") {
            const auto x = term(n[1]);
            return both("(@N(2) <= " + x + ")",
                        forall(d, "(" + divides(d, x) + " ==> ((" + d + " == @N(1)) || (" + d + " == " + x + ")))"));
        }
        if (op == "c:Nat.div2")
            return "natDiv(" + term(n[1]) + ", @N(2))";
        if (op == "c:Nat.bodd")
            return "decide((natMod(" + term(n[1]) + ", @N(2)) == @N(1)))";
        if (op == "c:Bool.toNat")
            return "(holds(" + term(n[1]) + ") ? @N(1) : @N(0))";
        if (op == "c:Int.negOfNat")
            return "(-toInt(" + term(n[1]) + "))";
        if (graph && (op == "c:Nat.sqrt" || op == "c:Int.natAbs" || op == "c:Int.toNat"))
            return graph->introduce(op.substr(6), term(n[1]));
    }
    if (count == 2) {
        if (graph && (op == "c:Nat.gcd" || op == "c:Int.gcd" || op == "c:Nat.lcm" || op == "c:Int.lcm")) {
            auto a = term(n[1]), b = term(n[2]);
            if (op.starts_with("c:Int.")) {
                a = graph->introduce("natAbs", a);
                b = graph->introduce("natAbs", b);
            }
            return graph->introduce(op.substr(6), a, b);
        }
        if (op == "c:Nat.Coprime") {
            const auto a = term(n[1]), b = term(n[2]);
            return forall(d, "(" + both(divides(d, a), divides(d, b)) + " ==> (" + d + " == @N(1)))");
        }
        if (op == "c:Int.bdiv") {
            const auto x = term(n[1]), m = term(n[2]);
            const auto q = "euclidDiv(" + x + ", toInt(" + m + "))";
            return "((" + m + " == @N(0)) ? @Z(0) : ((euclidMod(" + x + ", toInt(" + m + ")) < toInt(natDiv((" + m +
                   " + @N(1)), @N(2)))) ? " + q + " : (" + q + " + @Z(1))))";
        }
        if (op == "c:Int.subNatNat" || op == "c:Nat.avg" || op == "c:Nat.dist" || op == "c:Nat.bit" ||
            op == "c:Bool.xor" || op == "c:Xor'" || op == "c:Nat.beq" || op == "c:Nat.ble" || op == "c:Nat.blt") {
            const auto a = term(n[1]), b = term(n[2]);
            if (op == "c:Int.subNatNat")
                return "(toInt(" + a + ") - toInt(" + b + "))";
            if (op == "c:Nat.avg")
                return "natDiv((" + a + " + " + b + "), @N(2))";
            if (op == "c:Nat.dist")
                return "(natSub(" + a + ", " + b + ") + natSub(" + b + ", " + a + "))";
            if (op == "c:Nat.bit")
                return "(holds(" + a + ") ? ((@N(2) * " + b + ") + @N(1)) : (@N(2) * " + b + "))";
            if (op == "c:Xor'")
                return "(" + both(a, "(!" + b + ")") + " || " + both(b, "(!" + a + ")") + ")";
            const auto sign = op == "c:Bool.xor"  ? " != "
                              : op == "c:Nat.beq" ? " == "
                              : op == "c:Nat.ble" ? " <= "
                                                  : " < ";
            return "decide((" + a + sign + b + "))";
        }
    }
    if (count == 3 && op == "c:Bool.atLeastTwo") {
        const auto a = "holds(" + term(n[1]) + ")", b = "holds(" + term(n[2]) + ")", c = "holds(" + term(n[3]) + ")";
        return "decide((" + both(a, b) + " || " + both(a, c) + " || " + both(b, c) + "))";
    }
    if (count != 4)
        return {};
    const auto& type = law.raw(n[1]);
    const auto& dict = law.raw(n[2]);
    const bool nat = type == "c:Nat";
    if (!nat && type != "c:Int")
        return {};
    if (op == "c:Dvd.dvd@[0]" && dict == (nat ? "c:Nat.instDvd" : "c:Int.instDvd")) {
        const auto a = term(n[3]), b = term(n[4]);
        return nat ? divides(a, b) : "(euclidMod(" + b + ", " + a + ") == @Z(0))";
    }
    const bool min = op == "c:Min.min@[0]" && dict == (nat ? "c:instMinNat" : "c:Int.instMin");
    const bool max = op == "c:Max.max@[0]" && dict == (nat ? "c:Nat.instMax" : "c:Int.instMax");
    if (min || max) {
        const auto a = term(n[3]), b = term(n[4]);
        return "((" + a + " <= " + b + ") ? " + (min ? a : b) + " : " + (min ? b : a) + ")";
    }
    return {};
}
} // namespace math::general
