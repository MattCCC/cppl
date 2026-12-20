// Typed specialization from the elaborated declaration DAG. Source names
// are retained as keys and cannot inject tokens into a mathematical unit.
#include "schema.hpp"

#include "commands.hpp"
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
// Positive values are represented by their strictly positive magnitude.
// Restrict the projection to first-order parameters and constructor trees.
const string positive = "@Subtype(@N magnitude){@N(0)<magnitude}";
const string bin = "c:Stdlib.NArith.BinNat.N.", pos = "c:Stdlib.PArith.BinPos.Pos.", zed = "c:Stdlib.ZArith.BinInt.Z.";
const string nums = "k:Corelib.Numbers.BinNums.", coreNat = "c:Stdlib.Arith.PeanoNat.Nat.";
const Set divides{bin + "divide", coreNat + "divide", zed + "divide"};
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
// Exact heads in the pinned environments. Floor division (Rocq Z.div)
// cannot be dispatched as either Euclidean or truncating division.
struct ScalarOp {
    string symbol, domain;
    bool relation = false;
};
const std::map<string, ScalarOp> operations = [] {
    std::map<string, ScalarOp> table;
    auto register_ops = [&](const string& prefix, const string& domain, const std::map<string, string>& operators) {
        for (const auto& [suffix, symbol] : operators)
            table.emplace(prefix + suffix, ScalarOp{symbol, domain});
    };
    const string z = zed;
    register_ops(bin, nat, {{"add", "+"}, {"mul", "*"}, {"sub", "natSub"}, {"div", "natDiv"}, {"modulo", "natMod"}});
    register_ops(pos, positive, {{"add", "+"}, {"mul", "*"}});
    register_ops("c:mathcomp.boot.ssrnat.", nat, {{"addn", "+"}, {"muln", "*"}, {"subn", "natSub"}});
    register_ops("c:mathcomp.boot.div.", nat, {{"divn", "natDiv"}, {"modn", "natMod"}});
    for (const string prefix : {"c:Nat.", "c:Corelib.Init.Nat.", "c:Stdlib.Arith.PeanoNat.Nat."})
        register_ops(prefix, nat,
                     {{"add", "+"},
                      {"mul", "*"},
                      {"sub", "natSub"},
                      {"div", "natDiv"},
                      {prefix == "c:Nat." ? "mod" : "modulo", "natMod"}});
    register_ops(z, integer, {{"add", "+"}, {"mul", "*"}, {"sub", "-"}, {"quot", "truncDiv"}, {"rem", "truncMod"}});
    register_ops("c:Int.", integer,
                 {{"add", "+"},
                  {"mul", "*"},
                  {"sub", "-"},
                  {"tdiv", "truncDiv"},
                  {"tmod", "truncMod"},
                  {"ediv", "euclidDiv"},
                  {"emod", "euclidMod"}});
    for (auto& [name, symbol] : std::map<string, string>{{"le", "<="}, {"lt", "<"}, {"ge", ">="}, {"gt", ">"}}) {
        table.emplace(z + name, ScalarOp{symbol, integer, true});
        table.emplace(bin + name, ScalarOp{symbol, nat, true});
        table.emplace(pos + name, ScalarOp{symbol, positive, true});
        table.emplace(name == "le" ? "i:Corelib.Init.Peano.le:0" : "c:Corelib.Init.Peano." + name,
                      ScalarOp{symbol, nat, true});
    }
    return table;
}();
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
// D1 preserves Lean level parameter spellings. Accept subscript digits and
// primes as part of a name only, never a compound max/imax or arithmetic
// expression. Level names are metadata and never emitted as C++L identifiers.
bool level_name(string_view text) {
    if (text.empty())
        return false;
    bool initial = true;
    for (size_t i = 0; i < text.size(); ++i) {
        const auto c = static_cast<unsigned char>(text[i]);
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_' ||
            (!initial && ((c >= '0' && c <= '9') || c == '\''))) {
            initial = false;
            continue;
        }
        if (initial || i + 2 >= text.size() || c != 0xe2 || static_cast<unsigned char>(text[i + 1]) != 0x82)
            return false;
        const auto digit = static_cast<unsigned char>(text[i + 2]);
        if (digit < 0x80 || digit > 0x89)
            return false;
        i += 2;
    }
    return true;
}
string positive_alias(const string& head) {
    for (const string_view prefix :
         {"c:Stdlib.PArith.POrderedType.Positive_as_OT.", "c:Stdlib.PArith.POrderedType.Positive_as_DT."}) {
        if (head.starts_with(prefix)) {
            const auto operation = head.substr(prefix.size());
            static const Set aliases{"le",  "lt",   "min",     "max", "succ", "add", "mul",
                                     "sub", "pred", "compare", "leb", "ltb",  "eqb", "divide"};
            if (aliases.contains(operation))
                return pos + operation;
        }
    }
    return head;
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
        if (law[i].kind != "sort" || !(phase >= 5 ? level_name(level) : identifier(level)))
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
        if (phase >= 4 && n.token == "i:Corelib.Numbers.BinNums.N:0") {
            features.insert("binary-natural");
            return nat;
        }
        if (phase >= 4 && n.token == "i:Corelib.Numbers.BinNums.positive:0") {
            features.insert("positive");
            return positive;
        }
        if (carriers.contains(n.token))
            return carriers.at(n.token);
        if (phase >= 2 && n.kind == "apply") {
            const auto cls = base(n[0]);
            if (phase >= 4 && cls == "c:Finset" && n.args.size() == 2) {
                const auto element = type(n[1]);
                if (element != nat && element != integer && element != "bool" && !element.starts_with('x'))
                    model("finset-element", i);
                features.insert("finite-set");
                return "@Set<" + element + ">";
            }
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
        if (phase >= 5 && n.token == "i:Corelib.Init.Datatypes.comparison:0") {
            features.insert("comparison");
            add(enumDecl);
            return ordering;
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
        const auto op = phase >= 5 ? positive_alias(base(n[0])) : base(n[0]);
        if (phase >= 5 && (op == pos + "divide" || op == bin + "Even" || op == bin + "Odd" || op == zed + "Even" ||
                           op == zed + "Odd" || op == coreNat + "Even" || op == coreNat + "Odd"))
            return true;
        if (phase >= 4 && divides.contains(op))
            return true;
        if (phase >= 4 && ((operations.contains(op) && operations.at(op).relation) || op == "c:Membership.mem" ||
                           op == "c:Corelib.Init.Datatypes.is_true" || op == "c:Corelib.Init.Logic.not"))
            return true;
        return logic.contains(op) || eq.contains(op) || op == "c:Not" ||
               (law[n[0]].kind == "ref" && resolve(n[0]).output == prop);
    }
    // SCHEMA-029, SCHEMA-037, SCHEMA-044. Match fully qualified native
    // constants and exact arities. No name suffix or inferred instance
    // selects a model. See ScalarModels in ports/rocq-bridges.sh.
    string scalar(size_t i, const string& op, const string& wanted) {
        const auto& n = law[i];
        const auto count = n.args.size() - 1;
        const auto emit = [&](string text, const string& ty, const string& feature) {
            if (wanted != ty)
                block("type-mismatch", i);
            if (text.size() > 65536)
                throw Translation{"limit", "schema-size", to_string(i)};
            features.insert(feature);
            return text;
        };
        if (count == 1 && op == "c:Corelib.Init.Datatypes.CompOpp") {
            add(enumDecl);
            add("@def reverseOrder(MathOrdering x) : MathOrdering = match (x){ Smaller => Greater, Same => Same, "
                "Greater => Smaller };");
            return emit("reverseOrder(" + render(n[1], ordering) + ")", ordering, "comparison");
        }
        if (count == 1 && op == zed + "of_N")
            return emit("toInt(" + render(n[1], nat) + ")", integer, "binary-cast");
        if (count == 1 && (op == pos + "of_nat" || op == pos + "of_succ_nat")) {
            const auto v = render(n[1], nat);
            return emit(op == pos + "of_nat" ? "((" + v + " == @N(0)) ? @N(1) : " + v + ")" : "(" + v + " + @N(1))",
                        positive, "positive-cast");
        }
        if (count == 1 && op == pos + "pred_N")
            return emit("natSub(" + render(n[1], positive) + ", @N(1))", nat, "positive-cast");
        if (count == 2 && (op == zed + "div" || op == zed + "modulo")) {
            const auto a = render(n[1], integer), b = render(n[2], integer);
            const bool div = op == zed + "div";
            const string fn = div ? "euclidDiv" : "euclidMod";
            const auto normal = fn + "(" + a + ", " + b + ")";
            auto negative = fn + "((-" + a + "), (-" + b + "))";
            if (!div)
                negative = "(-" + negative + ")";
            return emit("((" + b + " < @Z(0)) ? " + negative + " : " + normal + ")", integer, "floor-division");
        }
        const string ssr = "c:mathcomp.boot.ssrnat.";
        if (count == 1 && op == ssr + "uphalf")
            return emit("natDiv((" + render(n[1], nat) + " + @N(1)), @N(2))", nat, "ssr-half");
        static const std::map<string, string> domains{{bin, nat},
                                                      {pos, positive},
                                                      {coreNat, nat},
                                                      {zed, integer},
                                                      {"c:Corelib.Init.Nat.", nat},
                                                      {"c:mathcomp.boot.ssrnat.", nat}};
        const auto dot = op.rfind('.');
        if (dot == string::npos)
            return {};
        const auto prefix = op.substr(0, dot + 1);
        auto it = domains.find(prefix);
        if (it == domains.end())
            return {};
        const auto& ty = it->second;
        const auto name = op.substr(dot + 1);
        if (prefix == ssr && name != "odd" && name != "double" && name != "half")
            return {};
        const string num = ty == integer ? integer : nat;
        if (count == 1) {
            if (name == "Even" || name == "Odd" || name == "even" || name == "odd") {
                if (ty == positive)
                    return {};
                const bool odd = name == "Odd" || name == "odd", boolean = name == "even" || name == "odd";
                const string fn = ty == integer ? "euclidMod" : "natMod";
                const auto test =
                    "(" + fn + "(" + render(n[1], ty) + ", " + num + "(2)) == " + num + (odd ? "(1))" : "(0))");
                return emit(boolean ? "decide(" + test + ")" : test, boolean ? "bool" : prop, "parity");
            }
            if ((name == "div2" && ty != positive) || (prefix == ssr && name == "half"))
                return emit((ty == integer ? "euclidDiv(" : "natDiv(") + render(n[1], ty) + ", " + num + "(2))", ty,
                            "half");
            if (name == "succ")
                return emit("(" + render(n[1], ty) + " + " + num + "(1))", ty, "successor");
            if (name == "pred" && ty == positive) {
                const auto v = render(n[1], ty);
                return emit("((" + v + " <= @N(1)) ? @N(1) : natSub(" + v + ", @N(1)))", ty, "positive-pred");
            }
            if (name == "pred" && ty == integer)
                return emit("(" + render(n[1], ty) + " - @Z(1))", ty, "predecessor");
            if (name == "double" || name == "succ_double") {
                auto twice = "(" + num + "(2) * " + render(n[1], ty) + ")";
                return emit(name == "double" ? twice : "(" + twice + " + " + num + "(1))", ty, "double");
            }
            if (name == "square") {
                const auto a = render(n[1], ty);
                return emit("(" + a + " * " + a + ")", ty, "square");
            }
            if (op == zed + "abs") {
                const auto a = render(n[1], ty);
                return emit("((" + a + " < @Z(0)) ? (-" + a + ") : " + a + ")", ty, "integer-abs");
            }
        }
        if (count != 2)
            return {};
        static const std::map<string, string> comparisons{
            {"eqb", "=="}, {"ltb", "<"}, {"leb", "<="}, {"gtb", ">"}, {"geb", ">="}};
        if (name == "compare" || name == "max" || name == "min" || comparisons.contains(name)) {
            const auto a = render(n[1], ty), b = render(n[2], ty);
            if (name == "compare") {
                add(enumDecl);
                return emit("((" + a + " < " + b + ") ? Smaller : ((" + a + " == " + b + ") ? Same : Greater))",
                            ordering, "comparison");
            }
            if (name == "min" || name == "max")
                return emit("((" + a + (name == "min" ? " <= " : " >= ") + b + ") ? " + a + " : " + b + ")", ty,
                            "extrema");
            return emit("decide((" + a + " " + comparisons.at(name) + " " + b + "))", "bool", "boolean-order");
        }
        if (op == pos + "divide") {
            auto divisor = render(n[1], positive), dividend = render(n[2], positive);
            return emit("(natMod(" + dividend + ", " + divisor + ") == @N(0))", prop, "positive-divide");
        }
        return {};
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
            if (v.ty == positive) {
                if (v.role != "parameter")
                    model("positive-scope", i);
                return demand("value(" + v.id + ")", v.ty);
            }
            return demand(v.id, v.ty);
        }
        if (phase >= 4) {
            if (n.token == nums + "N:0:1")
                return demand("@N(0)", nat);
            if (n.token == nums + "positive:0:3")
                return demand("@N(1)", positive);
            if (n.token == "k:Corelib.Init.Datatypes.bool:0:1")
                return demand("decide(true)", "bool");
            if (n.token == "k:Corelib.Init.Datatypes.bool:0:2")
                return demand("decide(false)", "bool");
        }
        if (auto it = constants.find(n.token); it != constants.end())
            return demand(it->second.first, it->second.second);
        if (phase >= 3 && (n.token == "c:Bool.true" || n.token == "c:Bool.false"))
            return demand("decide(" + n.token.substr(7) + ")", "bool");
        if (phase >= 5 && n.token.starts_with("k:Corelib.Init.Datatypes.comparison:0:")) {
            static const std::map<string, string> comparison{{"k:Corelib.Init.Datatypes.comparison:0:1", "Same"},
                                                             {"k:Corelib.Init.Datatypes.comparison:0:2", "Smaller"},
                                                             {"k:Corelib.Init.Datatypes.comparison:0:3", "Greater"}};
            if (!comparison.contains(n.token))
                model("comparison-tag", i);
            add(enumDecl);
            features.insert("comparison");
            return demand(comparison.at(n.token), ordering);
        }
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
                return "(" + p + (phase >= 5 ? " ==> " : " -> ") +
                       local({"expects"}, [&] { return render(n[1], prop); }) + ")";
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
        const auto op = phase >= 5 ? positive_alias(base(n[0])) : base(n[0]);
        if (phase >= 5 && op.starts_with("c:")) {
            auto result = scalar(i, op, wanted);
            if (!result.empty())
                return result;
        }
        if (phase >= 4) {
            auto invoke = [&](const string& fn, const string& domain, size_t l, size_t r) {
                features.insert("total-arithmetic");
                auto left = render(l, domain);
                return demand(fn + "(" + left + ", " + render(r, domain) + ")", domain);
            };
            if (count == 1) {
                if (op == nums + "positive:0:1" || op == nums + "positive:0:2") {
                    auto twice = "(@N(2) * " + render(n[1], positive) + ")";
                    return demand(op.ends_with(":1") ? "(" + twice + " + @N(1))" : twice, positive);
                }
                if (op == nums + "N:0:2" || op == pos + "to_nat")
                    return demand(render(n[1], positive), nat);
                if (op == nums + "Z:0:2" || op == nums + "Z:0:3") {
                    auto value = "toInt(" + render(n[1], positive) + ")";
                    return demand(op.ends_with(":2") ? value : "(-" + value + ")", integer);
                }
                if (op == bin + "of_nat" || op == bin + "to_nat")
                    return demand(render(n[1], nat), nat);
                if (op == bin + "succ" || op == pos + "succ") {
                    auto domain = op == bin + "succ" ? nat : positive;
                    return demand("(" + render(n[1], domain) + " + @N(1))", domain);
                }
                if (op == bin + "pred" || op == coreNat + "pred")
                    return demand("natSub(" + render(n[1], nat) + ", @N(1))", nat);
            }
            if (count == 2 && op == pos + "sub") {
                auto x = render(n[1], positive), y = render(n[2], positive);
                return demand("((" + x + " <= " + y + ") ? @N(1) : natSub(" + x + ", " + y + "))", positive);
            }
            if (count == 2 && (divides.contains(op) || op == "c:mathcomp.boot.div.dvdn")) {
                const bool signed_value = op == zed + "divide";
                const auto domain = signed_value ? integer : nat;
                const auto divisor = render(n[1], domain), dividend = render(n[2], domain);
                const string fn = signed_value ? "truncMod" : "natMod";
                const auto test = "(" + fn + "(" + dividend + ", " + divisor + ") == " + domain + "(0))";
                features.insert("divisibility");
                if (op == "c:mathcomp.boot.div.dvdn")
                    return demand("decide(" + test + ")", "bool");
                return demand(test, prop);
            }
            if (count == 2 && operations.contains(op)) {
                const auto& spec = operations.at(op);
                if (spec.symbol.starts_with("nat") || spec.symbol.starts_with("trunc") ||
                    spec.symbol.starts_with("euclid"))
                    return invoke(spec.symbol, spec.domain, n[1], n[2]);
                features.insert("scalar-operation");
                return binary(n[1], spec.symbol, n[2], spec.domain, spec.relation ? prop : spec.domain);
            }
            if (count == 1 && op == "c:Corelib.Init.Datatypes.is_true") {
                features.insert("boolean-proposition");
                return demand("holds(" + render(n[1], "bool") + ")", prop);
            }
            if (count == 2 && op == "c:mathcomp.boot.ssrnat.leq") {
                features.insert("ssrnat-order");
                auto left = render(n[1], nat);
                return demand("decide((" + left + " <= " + render(n[2], nat) + "))", "bool");
            }
            if (count == 1 && (op == "c:Stdlib.ZArith.BinInt.Z.of_nat" || op == "c:Stdlib.ZArith.BinInt.Z.opp")) {
                const bool cast = op.ends_with("of_nat");
                return demand(cast ? "toInt(" + render(n[1], nat) + ")" : "(-" + render(n[1], integer) + ")", integer);
            }
            if (count == 5 && op == "c:Membership.mem") {
                auto& set = law[n[2]];
                auto& instance = law[n[3]];
                if (set.token != "a:1" || base(set[0]) != "c:Finset" || set[1] != n[1] || instance.token != "a:1" ||
                    base(instance[0]) != "c:Finset.instMembership" || instance[1] != n[1])
                    model("membership-instance", i);
                const auto collection = render(n[4], type(n[2]));
                return demand("contains(" + collection + ", " + render(n[5], type(n[1])) + ")", prop);
            }
            if (count == 6 && (op == "c:HDiv.hDiv" || op == "c:HMod.hMod" || op == "c:HSub.hSub")) {
                const string cls = op.substr(3, 3);
                const auto& dict = law[n[4]];
                const bool natural = raw(n[1]) == "c:Nat";
                if ((natural || raw(n[1]) == "c:Int") && (natural || cls != "Sub")) {
                    const string prefix =
                        natural ? (cls == "Sub" ? "c:instSubNat" : "c:Nat.inst" + cls) : "c:Int.inst" + cls;
                    if (n[1] != n[2] || n[1] != n[3] || raw(n[0]) != op + "@[0%2C%200%2C%200]" || dict.token != "a:2" ||
                        dict[1] != n[1] || raw(dict[0]) != "c:instH" + cls + "@[0]" || raw(dict[2]) != prefix)
                        block("scalar-instance", i);
                    features.insert("scalar-instance");
                    return invoke((natural ? "nat" : "euclid") + cls, natural ? nat : integer, n[5], n[6]);
                }
            }
        }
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
            if (ty == positive)
                return binary(n[2], sign, n[3], ty);
            if (ty.starts_with("@Fin<") || ty.starts_with("@Subtype(")) {
                auto x = render(n[2], ty);
                return demand("(value(" + x + ") " + sign + " value(" + render(n[3], ty) + "))", prop);
            }
            return binary(n[2], sign, n[3], ty);
        }
        if (logic.contains(op) && count == 2)
            return binary(n[1], phase >= 5 && logic.at(op) == "<->" ? "<==>" : logic.at(op), n[2], prop);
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
// Exercise real, isolated D1 records. Never submit the mutations for proof.
void check_models(const Strings& args) {
    check(args.size() == 1, "check-models DIR");
    auto read = [&](const string& name, string_view origin = "lean") {
        auto path = Path(args.front()) / name;
        auto r = parse_record(contents(path / "records"));
        check(r.name == name && r.source == origin && r.original() + "\n" == contents(path / "original"),
              "wrong test input " + name);
        return r;
    };
    auto expect = [](const Record& r, const string& part) {
        auto t = schema(r, 5);
        check(t.complete() && t.text.find(part) != string::npos,
              r.name + " " + t.stage + " " + t.reason + " missing " + part);
    };
    auto corrupt = [](Record r, string_view from, const string& to) {
        bool changed = false;
        for (auto& n : r.law.nodes)
            if (bare(n.token) == from) {
                n.token = to;
                changed = true;
            }
        auto t = schema(r, 5);
        check(changed && !t.complete() && t.stage != "open", "accepted model mutation " + r.name);
    };
    auto natural = read("Nat.mod_zero");
    expect(natural, "natMod(x0, @N(0))");
    corrupt(natural, "c:Nat.instMod", "c:Int.instMod");
    corrupt(natural, "c:instHMod", "c:instHDiv@[0]");
    auto integer_rem = read("Int.tmod_zero");
    expect(integer_rem, "truncMod(x0, @Z(0))");
    corrupt(integer_rem, "c:Int.tmod", "c:Nat.mod");
    auto finset = read("Finset.ext");
    expect(finset, "@Set<x0>");
    expect(finset, "contains(x1, ");
    corrupt(finset, "c:Finset.instMembership", "c:Set.instMembership");
    corrupt(finset, "c:Finset", "c:Set");
    auto parity = read("Stdlib.Arith.PeanoNat.Nat.Odd_succ_succ", "stdlib");
    expect(parity, " <==> (natMod(x0, @N(2)) == @N(1))");
    corrupt(parity, coreNat + "Odd", zed + "Odd");
    corrupt(parity, coreNat + "Odd", coreNat + "compare");
    auto positive_max = read("Stdlib.PArith.POrderedType.Positive_as_DT.max_le_iff", "stdlib");
    expect(positive_max, positive);
    expect(positive_max, "((value(x0) >= value(x1)) ? value(x0) : value(x1))");
    corrupt(positive_max, "c:Stdlib.PArith.POrderedType.Positive_as_DT.max", "c:Other.Positive_as_DT.max");
    auto floor = read("Stdlib.ZArith.BinInt.Z.div2_div", "stdlib");
    expect(floor, "euclidDiv(x0, @Z(2))");
    expect(floor, "< @Z(0)) ? euclidDiv((-x0), (-");
    corrupt(floor, zed + "div", bin + "div");
    auto half = read("mathcomp.boot.ssrnat.odd_uphalfK", "mathcomp");
    expect(half, "holds(decide((natMod(x0, @N(2)) == @N(1))))");
    expect(half, "natDiv((x0 + @N(1)), @N(2))");
    corrupt(half, "c:mathcomp.boot.ssrnat.uphalf", "c:Other.uphalf");
    check(level_name("u'") && level_name("u\xe2\x82\x80") && !level_name("u+1") && !level_name("max(u,v)") &&
              !level_name("\xe2\x82\x80"),
          "invalid level recognition");
}
} // namespace math
