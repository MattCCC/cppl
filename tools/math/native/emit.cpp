// Conservative direct substitutions for ordinary Law syntax. Preserve
// unresolved subterms as links to the original DAG, including instances.
#include "io.hpp"
#include "law.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
namespace math {
namespace {
using std::to_string;
const string nat = "@N", integer = "@Z", boolean = "bool", prop = "Prop";
using Ops = std::map<string, string>;
const Ops carriers{{"c:Nat", nat},
                   {"c:Int", integer},
                   {"c:Bool", boolean},
                   {"i:Corelib.Init.Datatypes.nat:0", nat},
                   {"i:Corelib.Numbers.BinNums.Z:0", integer},
                   {"i:Corelib.Init.Datatypes.bool:0", boolean}};
const Ops logicOps{{"c:Iff", "<==>"}, {"c:Corelib.Init.Logic.iff", "<==>"}, {"c:And", "&&"},
                   {"c:Or", "||"},    {"i:Corelib.Init.Logic.and:0", "&&"}, {"i:Corelib.Init.Logic.or:0", "||"}};
const Ops booleanOps{{"c:Bool.and", "&&"},
                     {"c:Bool.or", "||"},
                     {"c:Bool.xor", "!="},
                     {"c:Corelib.Init.Datatypes.andb", "&&"},
                     {"c:Corelib.Init.Datatypes.orb", "||"},
                     {"c:Corelib.Init.Datatypes.xorb", "!="}};
const std::map<string, std::pair<string, string>> symbols{{"c:True", {"true", prop}},
                                                          {"c:False", {"false", prop}},
                                                          {"c:Bool.true", {"true", boolean}},
                                                          {"c:Bool.false", {"false", boolean}},
                                                          {"i:Corelib.Init.Logic.True:0", {"true", prop}},
                                                          {"i:Corelib.Init.Logic.False:0", {"false", prop}},
                                                          {"k:Corelib.Init.Datatypes.bool:0:1", {"true", boolean}},
                                                          {"k:Corelib.Init.Datatypes.bool:0:2", {"false", boolean}},
                                                          {"k:Corelib.Init.Datatypes.nat:0:1", {"@N(0)", nat}},
                                                          {"k:Corelib.Numbers.BinNums.Z:0:1", {"@Z(0)", integer}}};
const auto native = [] {
    std::map<string, std::tuple<string, string, string>> out;
    for (const auto& [prefix, ty] :
         Ops{{"Stdlib.Arith.PeanoNat.Nat", nat}, {"Stdlib.ZArith.BinInt.Z", integer}, {"Nat", nat}, {"Int", integer}}) {
        for (const auto& [name, op] :
             Ops{{"add", "+"}, {"mul", "*"}, {"sub", "-"}, {"le", "<="}, {"lt", "<"}, {"ge", ">="}, {"gt", ">"}}) {
            if (name == "sub" && ty == nat)
                continue;
            out.emplace("c:" + prefix + "." + name,
                        std::tuple{op, ty, op.find_first_of("<>") != string::npos ? prop : ty});
        }
    }
    out["i:Corelib.Init.Peano.le:0"] = {"<=", nat, prop};
    out["c:Corelib.Init.Peano.lt"] = {"<", nat, prop};
    return out;
}();
const Set logic{"eq", "ne", "and", "or",         "not",    "iff",         "exists", "lt",
                "le", "gt", "ge",  "membership", "subset", "permutation", "sorted", "wellFounded"};
const Set operators{"add", "mul", "sub", "div", "mod", "lt", "le", "ge", "gt", "eq", "ne", "pow", "membership"};
const Set partial{"div", "mod", "tdiv", "tmod", "sub", "index"};
const Ops arithmetic{{"Add", "+"}, {"Mul", "*"}, {"Sub", "-"}, {"Div", "/"}, {"Mod", "%"}};
const Ops order{{"LE", "<="}, {"LT", "<"}, {"GE", ">="}, {"GT", ">"}};
string escaped(const string& name) {
    string out;
    for (char c : name) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9'))
            out += c;
        else
            out += "_" + hex(string_view(&c, 1));
    }
    return out;
}
string bin(const string& l, const string& op, const string& r) {
    return "(" + l + " " + op + " " + r + ")";
}
string seq(const string& ty) {
    return "@Seq<" + ty + ">";
}
string hole(size_t id) {
    return "{{" + to_string(id) + "}}";
}
class Emitter {
    const Law& law;
    struct Binding {
        string ty, id;
    };
    std::vector<Binding> env;
    Set missing;
    Strings guards;
    const string& raw(size_t i) const {
        return law.raw(i);
    }
    string type(size_t i) const {
        auto& n = law[i];
        if (n.token == "a:1" && (raw(n[0]) == "c:List@[0]" || raw(n[0]) == "i:Corelib.Init.Datatypes.list:0")) {
            if (auto it = carriers.find(raw(n[1])); it != carriers.end())
                return seq(it->second);
        }
        auto it = carriers.find(n.token);
        return it == carriers.end() ? string{} : it->second;
    }
    bool has(const string& p) const {
        return std::find(guards.begin(), guards.end(), p) != guards.end();
    }
    bool nonzero(const string& text, const string& ty) const {
        string zero = ty + "(0)";
        return (text.starts_with(ty + "(") && text.size() > 4 && text[3] != '0' &&
                text.find_first_not_of("0123456789", 3) == text.size() - 1 && text.back() == ')') ||
               has(bin(text, "!=", zero)) || has(bin(zero, "!=", text)) || has(bin(zero, "<", text)) ||
               has(bin(text, "<", zero));
    }
    string unresolved(size_t i, const string& why) {
        missing.insert(why);
        return hole(i);
    }
    string symbolic(size_t i, size_t depth) {
        const auto& n = law[i];
        if (depth > 100)
            return unresolved(i, "depth");
        if (n.kind == "ref") {
            if (n.index() < env.size()) {
                auto& b = env[env.size() - 1 - n.index()];
                if (!b.id.empty())
                    return b.id;
            }
            return unresolved(i, "dependent-reference");
        }
        if (n.kind == "number")
            return n.token.substr(2);
        if (auto ty = type(i); !ty.empty())
            return ty;
        if (auto s = symbols.find(n.token); s != symbols.end())
            return s->second.first;
        if (n.kind != "apply")
            return hole(i);
        auto slot = [&](size_t j) {
            return symbolic(n[j], depth + 1);
        };
        auto count = n.args.size();
        if (count >= 3 && operators.contains(n.tag))
            return bin(slot(count - 2), "{{" + n.tag + ":" + to_string(i) + "}}", slot(count - 1));
        Strings args;
        for (size_t j = 1; j < count; ++j)
            args.push_back(slot(j));
        return slot(0) + "(" + join(args, ", ") + ")";
    }
    string render(size_t i, const string& wanted, size_t depth = 0) {
        const auto& n = law[i];
        const auto& t = n.token;
        const auto& tag = n.tag;
        const size_t count = n.args.size();
        auto sub = [&](size_t j, const string& ty) {
            return render(n[j], ty, depth + 1);
        };
        auto stuck = [&](const string& why) {
            if (n.kind != "apply" || depth > 100)
                return unresolved(i, why);
            missing.insert(why);
            auto slot = [&](size_t j) {
                return symbolic(n[j], depth + 1);
            };
            if ((tag == "eq" || tag == "ne") && count == 4)
                return bin(slot(2), "{{" + tag + ":" + to_string(i) + "}}", slot(3));
            Strings args;
            for (size_t j = 1; j < count; ++j)
                args.push_back(slot(j));
            return slot(0) + "(" + join(args, ", ") + ")";
        };
        if (depth > 100)
            return stuck("depth");
        if (n.kind == "ref") {
            if (n.index() < env.size()) {
                auto& b = env[env.size() - 1 - n.index()];
                if (!wanted.empty() && b.ty == wanted)
                    return b.id;
            }
            return stuck("dependent-reference");
        }
        if (auto s = symbols.find(t); s != symbols.end() && s->second.second == wanted)
            return s->second.first;
        if (n.product()) {
            const auto domain = type(n[0]), id = "x" + to_string(env.size());
            bool premise = domain.empty() && (logic.contains(law[n[0]].tag) ||
                                              (symbols.contains(raw(n[0])) && symbols.at(raw(n[0])).second == prop));
            const string left = premise ? sub(0, prop) : "";
            env.push_back({domain, id});
            auto right = sub(1, prop);
            env.pop_back();
            if (wanted != prop)
                return stuck("function-type");
            if (premise)
                return bin(left, "==>", right);
            return "(forall (" + (domain.empty() ? unresolved(n[0], "binder-domain") : domain) + " " + id + ") { " +
                   right + " })";
        }
        if (n.kind != "apply")
            return stuck(n.kind == "opaque" ? "extraction" : n.kind);
        const auto& f = raw(n[0]);
        if (wanted == prop) {
            if ((f == "c:Exists@[1]" || f == "i:Corelib.Init.Logic.ex:0") && count == 3 && !type(n[1]).empty() &&
                law[n[2]].kind == "lambda" && law[n[2]][0] == n[1]) {
                const auto id = "x" + to_string(env.size()), ty = type(n[1]);
                env.push_back({ty, id});
                auto body = render(law[n[2]][1], prop, depth + 1);
                env.pop_back();
                return "(exists (" + ty + " " + id + ") { " + body + " })";
            }
            if (count == 3 && logicOps.contains(f))
                return bin(sub(1, prop), logicOps.at(f), sub(2, prop));
            if ((f == "c:Not" || f == "c:Corelib.Init.Logic.not") && count == 2)
                return "(!" + sub(1, prop) + ")";
            if ((f == "c:Eq@[1]" || f == "c:Ne@[1]" || f == "i:Corelib.Init.Logic.eq:0") && count == 4 &&
                !type(n[1]).empty()) {
                const auto ty = type(n[1]);
                return bin(sub(2, ty), tag == "ne" ? "!=" : "==", sub(3, ty));
            }
            if (count == 5 && (type(n[1]) == nat || type(n[1]) == integer)) {
                auto ty = type(n[1]);
                const string inst = ty == nat ? "c:inst" : "c:Int.inst";
                for (const auto& [cls, op] : order) {
                    const auto method = cls == "LE" ? "le" : cls == "LT" ? "lt" : cls == "GT" ? "gt" : "ge";
                    if (f == "c:" + cls + "." + method + "@[0]" && raw(n[2]) == inst + cls + raw(n[1]).substr(2))
                        return bin(sub(3, ty), op, sub(4, ty));
                }
            }
        }
        if (wanted == boolean) {
            if (booleanOps.contains(f) && count == 3)
                return bin(sub(1, boolean), booleanOps.at(f), sub(2, boolean));
            if ((f == "c:Bool.not" || f == "c:Corelib.Init.Datatypes.negb") && count == 2)
                return "(!" + sub(1, boolean) + ")";
        }
        if (count == 3 && native.contains(f)) {
            const auto& [op, ty, out] = native.at(f);
            if (out == wanted)
                return bin(sub(1, ty), op, sub(2, ty));
        }
        if (wanted == nat) {
            if ((f == "c:Nat.succ" || f == "k:Corelib.Init.Datatypes.nat:0:2") && count == 2)
                return bin(sub(1, nat), "+", "@N(1)");
            if ((f == "c:List.length@[0]" || f == "c:Corelib.Init.Datatypes.length") && count == 3 &&
                carriers.contains(raw(n[1])))
                return "size(" + sub(2, seq(type(n[1]))) + ")";
        }
        if (wanted == integer) {
            if (f == "c:Neg.neg@[0]" && count == 4 && type(n[1]) == integer && raw(n[2]) == "c:Int.instNegInt")
                return "(-" + sub(3, integer) + ")";
            if (f == "c:Stdlib.ZArith.BinInt.Z.opp" && count == 2)
                return "(-" + sub(1, integer) + ")";
            if (f == "c:Stdlib.ZArith.BinInt.Z.of_nat" && count == 2)
                return "@Z(" + sub(1, nat) + ")";
            if ((f == "c:Int.tdiv" || f == "c:Int.tmod") && count == 3) {
                auto rhs = sub(2, integer);
                if (!nonzero(rhs, integer))
                    return stuck("definedness-" + tag);
                return bin(sub(1, integer), f == "c:Int.tdiv" ? "/" : "%", rhs);
            }
        }
        if (wanted == nat || wanted == integer) {
            if (f == "c:OfNat.ofNat@[0]" && count == 4 && type(n[1]) == wanted && law[n[2]].kind == "number" &&
                raw(n[3]) == "a:1" && raw(law[n[3]][0]) == (wanted == nat ? "c:instOfNatNat" : "c:instOfNat") &&
                law[n[3]][1] == n[2])
                return wanted + "(" + raw(n[2]).substr(2) + ")";
            if (count == 7 && type(n[1]) == wanted && n[1] == n[2] && n[2] == n[3] && raw(n[4]) == "a:2") {
                auto& inst = law[n[4]];
                for (const auto& [op, sign] : arithmetic) {
                    if (f != "c:H" + op + ".h" + op + "@[0%2C%200%2C%200]")
                        continue;
                    bool div = op == "Div" || op == "Mod";
                    auto natDict = div ? "c:Nat.inst" + op : "c:inst" + op + "Nat";
                    if (raw(inst[0]) != "c:instH" + op + "@[0]" || inst[1] != n[1] ||
                        raw(inst[2]) != (wanted == nat ? natDict : "c:Int.inst" + op))
                        return stuck("instance");
                    auto lhs = sub(5, wanted), rhs = sub(6, wanted);
                    if (op == "Sub" && wanted == nat && !has(bin(rhs, "<=", lhs)) && !has(bin(rhs, "<", lhs)) &&
                        rhs != "@N(0)")
                        return stuck("natural-subtraction");
                    if (div && (wanted != nat || !nonzero(rhs, nat)))
                        return stuck("definedness-" + tag);
                    return bin(lhs, sign, rhs);
                }
            }
            if (f == "c:Nat.cast@[0]" && wanted == integer && count == 4 && type(n[1]) == integer &&
                raw(n[2]) == "c:instNatCastInt")
                return "@Z(" + sub(3, nat) + ")";
        }
        if (partial.contains(tag))
            return stuck("definedness-" + tag);
        return stuck(tag == "foreign" || tag == "-" ? "application" : tag);
    }

  public:
    explicit Emitter(const Law& l) : law(l) {}
    Draft run(const Record& r) {
        if (law.sort == "data")
            return {"", {"data"}};
        Strings params;
        for (const auto& b : law.binders) {
            const auto id = "x" + to_string(env.size()), ty = type(b.domain);
            if (b.role == "expects")
                guards.push_back(render(b.domain, prop));
            else
                params.push_back(
                    (ty.empty() ? unresolved(b.domain, b.role == "parameter" ? "binder-domain" : b.role) : ty) + " " +
                    id);
            env.push_back({ty, b.role == "expects" ? "" : id});
        }
        if (r.source != "lean" && r.origin == "external")
            missing.insert("external");
        const auto goal = render(law.result, prop);
        auto text = "law math_port_" + r.source + "_" + escaped(r.name) + "(" + join(params, ", ") + ")" +
                    (guards.empty() ? "" : " expects (" + join(guards, " && ") + ")") + " proves (" + goal + ");";
        return {std::move(text), std::move(missing)};
    }
};
} // namespace
Draft emit(const Record& r) {
    return Emitter(r.law).run(r);
}
} // namespace math
