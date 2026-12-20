// Typed specialization from the elaborated declaration DAG. Source names
// are retained as keys and cannot inject tokens into a mathematical unit.
#include "schema.hpp"

#include "io.hpp"
#include "law.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace math {
namespace {
using std::to_string;
const string prop = "@Prop", nat = "@N", integer = "@Z";
const std::map<string, string> carriers{{"c:Int", integer},
                                        {"c:Nat", nat},
                                        {"c:Bool", "bool"},
                                        {"i:Corelib.Init.Datatypes.nat:0", nat},
                                        {"i:Corelib.Numbers.BinNums.Z:0", integer},
                                        {"i:Corelib.Init.Datatypes.bool:0", "bool"}};
const std::map<string, std::pair<string, string>> constants{{"c:True", {"true", prop}},
                                                            {"c:False", {"false", prop}},
                                                            {"i:Corelib.Init.Logic.True:0", {"true", prop}},
                                                            {"i:Corelib.Init.Logic.False:0", {"false", prop}},
                                                            {"k:Corelib.Init.Datatypes.nat:0:1", {"@N(0)", nat}},
                                                            {"k:Corelib.Numbers.BinNums.Z:0:1", {"@Z(0)", integer}}};
const std::map<string, string> logic{{"c:And", "&&"},
                                     {"c:Or", "||"},
                                     {"c:Iff", "<->"},
                                     {"i:Corelib.Init.Logic.and:0", "&&"},
                                     {"i:Corelib.Init.Logic.or:0", "||"},
                                     {"c:Corelib.Init.Logic.iff", "<->"}};
const Set eq{"c:Eq", "c:Ne", "i:Corelib.Init.Logic.eq:0"};
const std::map<string, string> structures{
    {"c:LE", "le"}, {"c:LT", "lt"}, {"c:Add", "add"}, {"c:Mul", "mul"}, {"c:Sub", "sub"}};
const std::map<string, string> tags{
    {"c:Ordering.lt", "Smaller"}, {"c:Ordering.eq", "Same"}, {"c:Ordering.gt", "Greater"}};
const string ordering = "MathOrdering", enumDecl = "@inductive MathOrdering { Smaller; Same; Greater; }";
const std::map<string, string> order{{"c:LE.le", "<="}, {"c:LT.lt", "<"}, {"c:GE.ge", ">="}, {"c:GT.gt", ">"}};
const std::map<string, string> scalarOps{{"Add", "+"}, {"Mul", "*"}, {"Sub", "-"}};
bool identifier(const string& s) {
    constexpr string_view letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_";
    return !s.empty() && letters.find(s[0]) != string_view::npos &&
           s.find_first_not_of(string(letters) + "0123456789") == string::npos;
}
[[noreturn]] void block(const string& reason, size_t id) {
    throw Translation{"translation", reason, to_string(id)};
}
[[noreturn]] void model(const string& reason, size_t id) {
    throw Translation{"model", reason, to_string(id)};
}
struct Binding {
    string role{}, id{}, ty{}, index{}, projection{}, field{}, carrier{}, output{};
    Strings inputs{};
};
class Schema {
    const Law& law;
    size_t phase;
    std::vector<Binding> env;
    Strings params, guards, actual, prefix, levelOrder;
    Set features;
    std::map<string, int> levels;
    size_t budget = 12000, depth = 0;
    bool open = false, dynamic = false;
    struct Frame {
        Schema& s;
        explicit Frame(Schema& schema, size_t id) : s(schema) {
            if (!s.budget || s.depth >= 64)
                throw Translation{"limit", "depth-or-size", to_string(id)};
            --s.budget;
            ++s.depth;
        }
        ~Frame() {
            --s.depth;
        }
    };
    void add(const string& decl) {
        if (std::find(prefix.begin(), prefix.end(), decl) == prefix.end())
            prefix.push_back(decl);
    }
    const string& raw(size_t i) const {
        return law.raw(i);
    }
    string base(size_t i) const {
        return bare(raw(i));
    }
    string token(size_t i) const {
        return base(i).substr(2);
    }
    Binding resolve(size_t i) const {
        auto offset = law[i].index();
        if (offset >= env.size())
            block("scope", i);
        return env[env.size() - 1 - offset];
    }
    template <class F> string local(Binding value, F fn) {
        env.push_back(std::move(value));
        auto out = fn();
        env.pop_back();
        return out;
    }
    void assign(const string& key, int n, size_t i) {
        if (!levels.contains(key))
            levelOrder.push_back(key);
        else if (levels.at(key) != n)
            block("universe-constraint", i);
        levels[key] = n;
    }
    void universe(size_t i) {
        auto level = raw(i).substr(2);
        if (raw(i) == "x:sort")
            block("rocq-sort", i);
        if (level == "1")
            return;
        bool succ = level.ends_with("+1");
        if (succ)
            level.resize(level.size() - 2);
        if (law[i].kind != "sort" || !identifier(level))
            block("level-expression", i);
        assign(level, succ ? 0 : 1, i);
    }
    string type(size_t i) {
        Frame frame(*this, i);
        const auto& n = law[i];
        if (n.kind == "ref") {
            auto ref = resolve(i);
            if (ref.role == "type")
                return ref.id;
            block("dependent-type", i);
        }
        if (carriers.contains(n.token))
            return carriers.at(n.token);
        if (phase >= 2 && n.kind == "apply") {
            const auto cls = base(n[0]);
            if (cls == "c:Fin" && n.args.size() == 2) {
                features.insert("finite-index");
                return "@Fin<" + render(n[1], nat) + ">";
            }
            if ((cls == "c:Sigma" || cls == "c:Subtype") && n.args.size() == 3 && law[n[2]].kind == "lambda" &&
                law[n[2]][0] == n[1]) {
                const auto ty = type(n[1]);
                if (ty != nat && ty != integer && ty != "bool" && !ty.starts_with('x'))
                    block("non-scalar-component", i);
                bool subtype = cls == "c:Subtype";
                features.insert(subtype ? "subtype" : "dependent-pair");
                auto body = law[n[2]][1];
                auto text = local({{}, "component", ty}, [&] { return subtype ? render(body, prop) : type(body); });
                return (subtype ? "@Subtype(" : "@Sigma(") + ty + " component){" + text + "}";
            }
        }
        if (phase >= 1 && n.token == "c:Ordering") {
            features.insert("enum");
            add(enumDecl);
            return ordering;
        }
        if (phase >= 1 && n.kind == "apply" && n.args.size() == 2 && law[n[0]].kind == "ref") {
            auto family = resolve(n[0]);
            if (!family.index.empty()) {
                const auto index = family.index == nat ? render(n[1], nat) : type(n[1]);
                return family.id + "(" + index + ")";
            }
        }
        if (n.token == "u:0" || n.token == "u:Prop")
            return prop;
        if (n.kind == "apply" && n.args.size() == 2 &&
            (base(n[0]) == "c:List" || base(n[0]) == "i:Corelib.Init.Datatypes.list:0"))
            return "@Seq<" + type(n[1]) + ">";
        if (n.product()) {
            const auto domain = type(n[0]);
            auto codomain = local({"local", {}, domain}, [&] { return type(n[1]); });
            return "@Fn<" + domain + "," + codomain + ">";
        }
        model("domain-" + token(n.kind == "apply" ? n[0] : i), i);
    }
    string function(size_t i, Binding& fn) {
        Frame frame(*this, i);
        auto& n = law[i];
        if (!n.product())
            return type(i);
        auto domain = type(n[0]);
        fn.inputs.push_back(domain);
        return local({"local", {}, domain}, [&] { return function(n[1], fn); });
    }
    void parameter(const Binder& b) {
        const auto& role = b.role;
        const auto i = b.domain;
        const auto& n = law[i];
        Binding v{role, "x" + to_string(env.size())};
        if (role == "expects")
            guards.push_back(v.id + " : " + render(i, prop));
        else {
            if (role == "type") {
                universe(i);
                v.ty = "@Type";
                actual.push_back(integer);
            } else if (role == "function") {
                if (phase >= 1 && n.product() && law[n[1]].kind == "sort" && raw(n[1]) != "u:0" &&
                    raw(n[1]) != "u:Prop") {
                    universe(n[1]);
                    if (law[n[0]].kind == "sort") {
                        universe(n[0]);
                        v.index = "@Type";
                    } else if (type(n[0]) == nat)
                        v.index = nat;
                    else
                        block("family-index", n[0]);
                    features.insert("family");
                    v.ty = "@Family<" + v.index + ">";
                } else {
                    v.output = function(i, v);
                    if (v.inputs.empty())
                        block("not-function", i);
                    v.ty = "@Fn<" + join(v.inputs, ",") + "," + v.output + ">";
                }
                open = true;
            } else if (role == "proposition") {
                v.ty = prop;
                open = true;
            } else if (role == "instance") {
                const auto op = n.args.empty() ? "" : base(n[0]);
                if (n.kind != "apply" || !structures.contains(op) || n.args.size() != 2)
                    model("instance-" + (op.empty() ? "" : op.substr(2)), i);
                const auto structure = "Dictionary" + op.substr(2);
                bool relation = op == "c:LE" || op == "c:LT";
                v.carrier = type(n[1]);
                v.field = structures.at(op);
                v.projection = op + "." + v.field;
                v.output = relation ? prop : v.carrier;
                v.ty = "@Instance<" + structure + "<" + v.carrier + ">>";
                add("@structure " + structure + "(@Type T) { @Fn<T,T," + (relation ? prop : "T") + "> " + v.field +
                    "; }");
                open = true;
            } else if (role == "parameter") {
                v.ty = type(i);
                dynamic = true;
            } else
                block("unknown-role", i);
            if (role != "parameter" && dynamic && !(phase >= 2 && role == "function" && v.index.empty()))
                block("interleaved-static", i);
            params.push_back(v.ty + " " + v.id);
        }
        env.push_back(std::move(v));
        features.insert(role);
    }
    bool premise(size_t i) const {
        const auto& n = law[i];
        if (n.kind == "ref")
            return resolve(i).ty == prop;
        if (constants.contains(n.token))
            return constants.at(n.token).second == prop;
        if (n.kind != "apply")
            return false;
        const auto op = base(n[0]);
        return logic.contains(op) || eq.contains(op) || op == "c:Not" ||
               (law[n[0]].kind == "ref" && resolve(n[0]).output == prop);
    }
    string render(size_t i, const string& wanted) {
        Frame frame(*this, i);
        const auto& n = law[i];
        auto demand = [&](string text, const string& ty) {
            if (ty != wanted)
                block("type-mismatch", i);
            if (text.size() > 65536)
                throw Translation{"limit", "schema-size", to_string(i)};
            return text;
        };
        auto binary = [&](size_t l, const string& op, size_t r, const string& ty, const string& out = prop) {
            auto lhs = render(l, ty);
            auto rhs = render(r, ty);
            return demand("(" + lhs + " " + op + " " + rhs + ")", out);
        };
        if (n.kind == "ref") {
            const auto v = resolve(i);
            if (v.role == "expects")
                block("evidence-use", i);
            return demand(v.id, v.ty);
        }
        if (auto it = constants.find(n.token); it != constants.end())
            return demand(it->second.first, it->second.second);
        if (phase >= 3 && (n.token == "c:Bool.true" || n.token == "c:Bool.false"))
            return demand("decide(" + n.token.substr(7) + ")", "bool");
        if (phase >= 1 && tags.contains(n.token)) {
            add(enumDecl);
            features.insert("enum");
            return demand(tags.at(n.token), ordering);
        }
        if (phase >= 1 && n.kind == "let") {
            auto ty = type(n[0]), value = render(n[1], ty);
            features.insert("let");
            return local({{}, value, ty}, [&] { return render(n[2], wanted); });
        }
        const auto id = "x" + to_string(env.size());
        if (n.product()) {
            if (wanted != prop)
                block("unsaturated-product", i);
            if (premise(n[0])) {
                const auto p = render(n[0], prop);
                return "(" + p + " -> " + local({"expects"}, [&] { return render(n[1], prop); }) + ")";
            }
            auto ty = type(n[0]);
            return "(forall (" + ty + " " + id + ") { " + local({{}, id, ty}, [&] { return render(n[1], prop); }) +
                   " })";
        }
        if (n.kind != "apply")
            model(n.kind + "-" + token(i), i);
        const size_t count = n.args.size() - 1;
        if (law[n[0]].kind == "ref") {
            auto v = resolve(n[0]);
            if (v.inputs.empty() || v.inputs.size() != count)
                block("variable-arity", i);
            Strings args;
            for (size_t j = 0; j < count; ++j)
                args.push_back(render(n[j + 1], v.inputs[j]));
            return demand(v.id + "(" + join(args, ", ") + ")", v.output);
        }
        const auto op = base(n[0]);
        if (phase >= 3) {
            if (op == "c:OfNat.ofNat" && count == 3 && law[n[2]].kind == "number" && law[n[3]].kind == "apply" &&
                law[n[3]].args.size() == 2 && law[n[3]][1] == n[2]) {
                auto ty = type(n[1]);
                const auto& inst = raw(law[n[3]][0]);
                if ((ty == nat && inst == "c:instOfNatNat") || (ty == integer && inst == "c:instOfNat"))
                    return demand(ty + "(" + raw(n[2]).substr(2) + ")", ty);
            }
            if (op == "c:Neg.neg" && count == 3 && raw(n[1]) == "c:Int" && raw(n[2]) == "c:Int.instNegInt")
                return demand("(-" + render(n[3], integer) + ")", integer);
            if (count == 6 && n[1] == n[2] && n[2] == n[3] && law[n[4]].token == "a:2" && law[n[4]][1] == n[1]) {
                const auto& dict = law[n[4]];
                for (const auto& [cls, sign] : scalarOps) {
                    if (raw(n[0]) != "c:H" + cls + ".h" + cls + "@[0%2C%200%2C%200]")
                        continue;
                    const auto ty = type(n[1]);
                    if ((ty != nat && ty != integer) || raw(dict[0]) != "c:instH" + cls + "@[0]" ||
                        raw(dict[2]) != (ty == nat ? "c:inst" + cls + "Nat" : "c:Int.inst" + cls))
                        block("scalar-instance", i);
                    if (ty == nat && cls == "Sub")
                        model("truncated-subtraction", i);
                    features.insert("scalar-instance");
                    return binary(n[5], sign, n[6], ty, ty);
                }
            }
        }
        if (phase >= 2) {
            if (op == "c:Fin.val" && count == 2) {
                const auto ty = "@Fin<" + render(n[1], nat) + ">";
                return demand("value(" + render(n[2], ty) + ")", nat);
            }
            if (op == "c:Subtype.val" && count == 3 && law[n[2]].kind == "lambda" && law[n[2]][0] == n[1]) {
                auto ty = type(n[1]);
                auto condition = local({{}, "component", ty}, [&] { return render(law[n[2]][1], prop); });
                return demand("value(" + render(n[3], "@Subtype(" + ty + " component){" + condition + "}") + ")", ty);
            }
            if (op == "c:HEq" && count == 4) {
                auto ty = type(n[1]);
                if (type(n[3]) != ty)
                    block("heterogeneous-carrier", i);
                features.insert("heq");
                auto x = render(n[2], ty);
                return demand("heq(" + x + ", " + render(n[4], ty) + ")", prop);
            }
            if (op == "c:ULift.down" && count == 2 && law[n[2]].token == "a:2" && law[n[2]][1] == n[1] &&
                raw(law[n[2]][0]) == "c:ULift.up" + raw(n[0]).substr(op.size())) {
                auto ty = type(n[1]);
                auto pair = raw(n[0]).substr(op.size());
                auto sep = pair.find("%2C%20");
                if (sep == string::npos || !pair.starts_with("@[") || !pair.ends_with(']'))
                    block("lift-levels", i);
                string v = pair.substr(2, sep - 2), u = pair.substr(sep + 6, pair.size() - sep - 7);
                if (!identifier(v) || u.empty() || v == u || (u != "0" && (!levels.contains(u) || levels.at(u) != 0)) ||
                    (levels.contains(v) && levels.at(v) != 1))
                    block("lift-levels", i);
                assign(v, 1, i);
                features.insert("lift");
                return demand("down(up(" + render(law[n[2]][2], ty) + ",0,1),0,1)", ty);
            }
            if ((op == "c:Int.ofNat" && count == 1) ||
                (op == "c:Nat.cast" && count == 3 && type(n[1]) == integer && raw(n[2]) == "c:instNatCastInt")) {
                features.insert("nat-cast");
                return demand("toInt(" + render(n[count], nat) + ")", integer);
            }
            if (count == 4 && (op == "c:LE.le" || op == "c:LT.lt") && law[n[1]].kind == "apply" &&
                raw(law[n[1]][0]) == "c:Fin" && law[n[2]].token == "a:1" &&
                raw(law[n[2]][0]) == "c:inst" + op.substr(2, 2) + "Fin" && law[n[1]][1] == law[n[2]][1]) {
                auto ty = type(n[1]);
                auto left = render(n[3], ty);
                return demand("(value(" + left + ") " + order.at(op) + " value(" + render(n[4], ty) + "))", prop);
            }
        }
        if (phase >= 1 && op == "c:id" && count == 2) {
            add("@def identity(@Type A,A x) : A = x;");
            features.insert("definition");
            auto ty = type(n[1]);
            return demand("identity(" + ty + ", " + render(n[2], ty) + ")", ty);
        }
        if (phase >= 1 && op == "c:Ordering.swap" && count == 1) {
            add(enumDecl);
            add("@def reverseOrder(MathOrdering x) : MathOrdering = match (x){ Smaller => Greater, Same => Same, "
                "Greater => Smaller };");
            features.insert("match");
            return demand("reverseOrder(" + render(n[1], ordering) + ")", ordering);
        }
        if (eq.contains(op) && count == 3) {
            auto ty = type(n[1]);
            if (ty == prop || ty.starts_with("@Fn<"))
                block("extensional-equality", i);
            const string sign = op == "c:Ne" ? "!=" : "==";
            if (ty.starts_with("@Fin<") || ty.starts_with("@Subtype(")) {
                auto x = render(n[2], ty);
                return demand("(value(" + x + ") " + sign + " value(" + render(n[3], ty) + "))", prop);
            }
            return binary(n[2], sign, n[3], ty);
        }
        if (logic.contains(op) && count == 2)
            return binary(n[1], logic.at(op), n[2], prop);
        if ((op == "c:Not" || op == "c:Corelib.Init.Logic.not") && count == 1)
            return demand("(!" + render(n[1], prop) + ")", prop);
        if ((op == "c:Exists" || op == "i:Corelib.Init.Logic.ex:0") && count == 2 && law[n[2]].kind == "lambda" &&
            law[n[2]][0] == n[1]) {
            auto ty = type(n[1]);
            return demand("(exists (" + ty + " " + id + ") { " +
                              local({{}, id, ty}, [&] { return render(law[n[2]][1], prop); }) + " })",
                          prop);
        }
        if ((op == "c:List.length" || op == "c:Corelib.Init.Datatypes.length") && count == 2)
            return demand("size(" + render(n[2], "@Seq<" + type(n[1]) + ">") + ")", nat);
        if ((op == "c:Nat.succ" || op == "k:Corelib.Init.Datatypes.nat:0:2") && count == 1)
            return demand("(" + render(n[1], nat) + " + @N(1))", nat);
        if (count == 4 && law[n[2]].kind == "ref") {
            auto v = resolve(n[2]);
            if (v.projection == op && type(n[1]) == v.carrier) {
                auto left = render(n[3], v.carrier);
                return demand(v.id + "." + v.field + "(" + left + ", " + render(n[4], v.carrier) + ")", v.output);
            }
        }
        if (count == 4 && order.contains(op)) {
            const auto ty = type(n[1]), cls = op.substr(2, 2);
            const string instance = ty == nat       ? "c:inst" + cls + "Nat"
                                    : ty == integer ? "c:Int.inst" + cls + "Int"
                                                    : "";
            if (!instance.empty() && raw(n[2]) == instance)
                return binary(n[3], order.at(op), n[4], ty);
        }
        model("operation-" + token(n[0]), i);
    }

  public:
    Schema(const Law& l, size_t p) : law(l), phase(p) {}
    Translation run(const Record& record) {
        for (auto& binder : law.binders)
            parameter(binder);
        auto goal = render(law.result, prop);
        const auto key = record.source + "_" + hex(record.name), id = "scope" + key;
        prefix.push_back("law " + id + "(" + join(params, ", ") + ")" +
                         (guards.empty() ? "" : " expects (" + join(guards, ", ") + ")") + " proves (" + goal + ");");
        string text = join(prefix, " ");
        if (!open)
            text += " @instantiate " + id + "(" + join(actual, ", ") + ") as math_schema_" + key + ";";
        if (text.size() > 65536)
            throw Translation{"limit", "schema-size", to_string(law.result)};
        Strings mapping;
        for (auto& key : levelOrder)
            mapping.push_back(key + "=" + to_string(levels.at(key)));
        const auto stage = open ? "open" : !actual.empty() || !levels.empty() ? "specialization" : "concrete";
        return {stage, "-", "-", std::move(text), join(features, ","), csv(mapping)};
    }
};
} // namespace
Translation schema(const Record& r, size_t phase) {
    try {
        return Schema(r.law, phase).run(r);
    } catch (const Translation& reason) {
        return reason;
    }
}
} // namespace math
