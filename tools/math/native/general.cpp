// SPEC: SCHEMA-001..006, SCHEMA-041..048, SCHEMA-052..053.
// Translate the original dependent telescope. Unresolved declarations
// remain named references with exact universe and argument information.
#include "general.hpp"

#include "general_collections.hpp"
#include "general_models.hpp"
#include "io.hpp"
#include "law.hpp"

#include <algorithm>
#include <cstddef>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace math::general {
using std::to_string;

// Reversible, ASCII, no reserved double underscores. Don't conflate
// namespace boundaries, underscores, apostrophes or UTF-8 bytes.
string identifier(string_view name) {
    string result;
    for (char c : name) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9'))
            result += c;
        else if (c == '.')
            result += "_d";
        else if (c == '_')
            result += "_s";
        else
            result += "_x" + hex(string(1, c));
    }
    return result;
}
namespace {
bool numeral(string_view s) {
    return !s.empty() && s.find_first_not_of("0123456789") == string_view::npos;
}
class Translator {
    const Law& law;
    const Symbols& symbols;
    std::map<string, string> parameters;
    std::vector<Bound> scope;
    Target result;
    Strings conditions;
    bool direct_goal{};
    Observations* active{};
    string proposition(size_t index) {
        Observations graph{scope.size()};
        auto* prior = active;
        active = &graph;
        auto body = term(index);
        active = prior;
        if (!graph.prefixes.empty())
            mark("natural-graph");
        return graph.wrap(std::move(body), index);
    }
    std::map<size_t, char> products;
    // The D1 DAG interns equal syntax. Do not lose a difference in sort
    // between uses of that syntax in two different binder contexts.
    void attach(string_view codes) {
        size_t cursor = 0;
        std::vector<size_t> stack{law.result};
        for (auto it = law.binders.rbegin(); it != law.binders.rend(); ++it)
            stack.push_back(it->domain);
        while (!stack.empty()) {
            const auto i = stack.back();
            stack.pop_back();
            const auto& n = law[i];
            if (n.product() || n.kind == "lambda") {
                check(cursor < codes.size(), "incomplete product classifications");
                const auto role = codes[cursor++];
                const string_view allowed = n.product() ? "fhqd" : "lap";
                check(allowed.find(role) != string_view::npos, "unexpected product classification");
                auto [it, inserted] = products.emplace(i, role);
                if (!inserted && it->second != role)
                    throw Gap{"context-dependent-product", i};
            }
            stack.insert(stack.end(), n.args.rbegin(), n.args.rend());
        }
        check(cursor == codes.size(), "unused product classifications");
    }
    size_t depth{}, fuel{65536};
    struct Frame {
        Translator& owner;
        Frame(Translator& t, size_t i) : owner(t) {
            if (++t.depth > 64 || t.fuel == 0)
                throw Gap{"expansion-limit", i};
            --t.fuel;
        }
        ~Frame() {
            --owner.depth;
        }
    };
    void mark(const string& s) {
        result.features.insert(s);
    }
    string fresh() const {
        return "x" + to_string(scope.size());
    }
    const Bound& resolve(size_t i) {
        const auto offset = law[i].index();
        check(offset < scope.size(), "out-of-scope D1 variable");
        const auto& b = scope[scope.size() - 1 - offset];
        if (b.role == "expects")
            throw Gap{"proof-reference", i};
        if (b.model == "binary-relation")
            throw Gap{"unsaturated-relation", i};
        // A raw count map or Boolean decision function cannot stand in for
        // the source object at an operation with no checked observation.
        if (b.model == "multiplicities" || b.model == "decidable-predicate" || b.model == "decidable-equality" ||
            b.model == "boolean-comparison" || b.model == "decidable-proposition" || b.model.starts_with("order:")) {
            if (!b.domain)
                throw Gap{"missing-model-domain", i};
            reference(law[*b.domain][0]);
        }
        return b;
    }
    bool uses(size_t i, size_t offset = 0) {
        Frame frame(*this, i);
        const auto& node = law[i];
        if (node.kind == "ref")
            return node.index() == offset;
        for (size_t j = 0; j < node.args.size(); ++j)
            if (uses(node[j], offset + (node.binds() && j + 1 == node.args.size())))
                return true;
        return false;
    }
    string sort(size_t i) const {
        const auto raw = law.raw(i).substr(2);
        if (raw == "0")
            return "@Prop";
        if (numeral(raw))
            return "@Type<" + to_string(number(raw) - 1) + ">";
        const auto at = raw.rfind('+');
        if (at == string::npos || !parameters.contains(raw.substr(0, at)) || !numeral(raw.substr(at + 1)))
            throw Gap{"sort-polymorphism", i};
        const auto add = number(raw.substr(at + 1));
        if (!add)
            throw Gap{"sort-polymorphism", i};
        return "@Type<" + parameters.at(raw.substr(0, at)) + (add > 1 ? "+" + to_string(add - 1) : "") + ">";
    }
    // A reference names one exact universe application. The same
    // declaration at two different levels cannot silently share a name.
    string reference(size_t i) {
        const auto& raw = law.raw(i);
        const auto head = bare(raw);
        const auto key = head.substr(2);
        auto it = symbols.find(key);
        check(it != symbols.end(), "missing formal signature " + key);
        if (it->second.safety != "safe")
            throw Gap{"unsafe-source", i};
        string alias = "Lean" + identifier(key);
        size_t count = 0;
        if (raw != head) {
            check(raw.ends_with(']') && raw.size() > head.size() + 3, "malformed universe arguments");
            const auto body = raw.substr(head.size() + 2, raw.size() - head.size() - 3);
            size_t start = 0;
            for (;;) {
                const auto next = body.find("%2C%20", start);
                const auto level = body.substr(start, next - start);
                ++count;
                auto plus = level.rfind('+');
                const auto name = level.substr(0, plus);
                if (numeral(level))
                    alias += "_L" + level;
                else if (parameters.contains(name)) {
                    alias += "_L" + parameters.at(name);
                    if (plus != string::npos) {
                        auto shift = level.substr(plus + 1);
                        if (!numeral(shift))
                            throw Gap{"universe-assignment", i};
                        alias += "p" + shift;
                    }
                } else
                    throw Gap{"universe-assignment", i};
                if (next == string::npos)
                    break;
                start = next + 6;
            }
        }
        check(count == it->second.levels, "universe arity " + raw);
        auto [p, inserted] = result.dependencies.emplace(alias, Reference{raw, it->second.category});
        check(inserted || p->second.token == raw, "reference collision");
        return alias;
    }
    string type(size_t i, bool instance = false) {
        Frame frame(*this, i);
        const auto& n = law[i];
        if (n.kind == "sort")
            return sort(i);
        if (n.kind == "ref")
            return resolve(i).name;
        if (n.kind == "symbol") {
            if (n.token == "c:Nat")
                return "@N";
            if (n.token == "c:Int")
                return "@Z";
            if (n.token == "c:Bool")
                return "bool";
            return reference(i);
        }
        if (n.product()) {
            if (products.at(i) != 'f')
                throw Gap{"proof-domain", i};
            const auto domain = type(n[0]);
            const auto binder = fresh();
            const auto dependent = uses(n[1]);
            scope.push_back({binder, "parameter"});
            const auto range = type(n[1]);
            scope.pop_back();
            if (dependent) {
                mark("dependent-function");
                return "@Pi(" + domain + " " + binder + "){" + range + "}";
            }
            mark("function");
            return "@Fn<" + domain + "," + range + ">";
        }
        if (n.kind == "apply") {
            const auto& fn = law[n[0]];
            const auto head = bare(fn.token);
            if (const auto model = binary_model(law, n); !model.empty()) {
                mark(model == "c:Vector"   ? "sized-vector"
                     : model == "c:Matrix" ? "matrix"
                     : model == "c:SetRel" ? "set-relation"
                                           : "operation-field");
                return binary_type(
                    n, model, [this](size_t k) { return type(k); }, [this](size_t k) { return term(k); });
            }
            if (n.args.size() == 3 && head == "c:Prod") {
                mark("product");
                const auto a = type(n[1]), b = type(n[2]);
                return "@Sigma(" + a + " component" + to_string(scope.size()) + "){" + b + "}";
            }
            if (n.args.size() == 3 && (head == "c:Sigma" || head == "c:Subtype") && law[n[2]].kind == "lambda" &&
                law[n[2]][0] == n[1]) {
                const bool pair = head == "c:Sigma";
                if (products.at(n[2]) != (pair ? 'a' : 'l'))
                    throw Gap{"family-sort", n[2]};
                const auto domain = type(n[1]), id = fresh();
                scope.push_back({id, "parameter"});
                const auto body = pair ? type(law[n[2]][1]) : term(law[n[2]][1]);
                scope.pop_back();
                mark(pair ? "dependent-pair" : "subtype");
                return string(pair ? "@Sigma(" : "@Subtype(") + domain + " " + id + "){" + body + "}";
            }
            if (head == "c:Set.Elem" && n.args.size() == 3 && predicate_domain(law, n[1]) && law[n[2]].kind == "ref") {
                mark("predicate-subtype");
                const auto domain = type(n[1]), set = resolve(n[2]).name, id = fresh();
                return "@Subtype(" + domain + " " + id + "){" + set + "(" + id + ")}";
            }
            if (n.args.size() != 2)
                throw Gap{"multi-index-type", i};
            if (fn.kind == "ref")
                return resolve(n[0]).name + "(" + term(n[1]) + ")";
            if (fn.kind != "symbol")
                throw Gap{"type-head", i};
            if (head == "c:Set" && predicate_domain(law, n[1])) {
                mark("predicate-set");
                return "@Fn<" + type(n[1]) + ",@Prop>";
            }
            if (head == "c:List" && predicate_domain(law, n[1])) {
                const auto seq = Collections(law, scope).sequenceType(i);
                if (seq.empty())
                    throw Gap{"list-carrier", i};
                mark("sequence");
                return seq;
            }
            if (fn.token == "c:List@[0]") {
                mark("sequence");
                return "@Seq<" + type(n[1]) + ">";
            }
            if (fn.token == "c:Fin") {
                mark("fin");
                return "@Fin<" + term(n[1]) + ">";
            }
            const auto name = reference(n[0]);
            if (instance && result.dependencies.at(name).kind == "class") {
                mark("instance");
                return "@Instance<" + name + "<" + type(n[1]) + ">>";
            }
            return name + "(" + term(n[1]) + ")";
        }
        throw Gap{"type-" + n.kind, i};
    }
    string scalar(const Node& n, const string& op) {
        const auto count = n.args.size() - 1;
        if (count == 1) {
            if (op == "c:Nat.pred")
                return "natSub(" + term(n[1]) + ", @N(1))";
            if (op == "c:Int.negSucc")
                return "(-toInt((" + term(n[1]) + " + @N(1))))";
            if (op == "c:Int.sign") {
                const auto a = term(n[1]);
                return "((" + a + " < @Z(0)) ? (-@Z(1)) : ((" + a + " == @Z(0)) ? @Z(0) : @Z(1)))";
            }
            if (op == "c:Bool.not")
                return "decide(!holds(" + term(n[1]) + "))";
        }
        if (count == 2 && (op == "c:Bool.and" || op == "c:Bool.or")) {
            auto a = term(n[1]), b = term(n[2]);
            return "decide((holds(" + a + ")" + (op == "c:Bool.and" ? " && " : " || ") + "holds(" + b + ")))";
        }
        if (count == 2 && (op == "c:Int.fdiv" || op == "c:Int.fmod")) {
            const bool div = op == "c:Int.fdiv";
            const string fn = div ? "euclidDiv" : "euclidMod";
            const auto a = term(n[1]), b = term(n[2]);
            auto negative = fn + "((-" + a + "), (-" + b + "))";
            if (!div)
                negative = "(-" + negative + ")";
            return "((" + b + " < @Z(0)) ? " + negative + " : " + fn + "(" + a + ", " + b + "))";
        }
        if (count == 2 && op == "c:Int.bmod") {
            const auto x = term(n[1]), m = term(n[2]);
            const auto r = "euclidMod(" + x + ", toInt(" + m + "))";
            return "((" + r + " < toInt(natDiv((" + m + " + @N(1)), @N(2)))) ? " + r + " : (" + r + " - toInt(" + m +
                   ")))";
        }
        if (count == 3 && (op == "c:Nat.ModEq" || op == "c:Int.ModEq")) {
            const string fn = op == "c:Nat.ModEq" ? "natMod" : "euclidMod";
            const auto m = term(n[1]), a = term(n[2]), b = term(n[3]);
            return "(" + fn + "(" + a + ", " + m + ") == " + fn + "(" + b + ", " + m + "))";
        }
        return {};
    }
    string application(size_t i) {
        const auto& n = law[i];
        const auto& f = law[n[0]];
        const auto op = bare(f.token);
        if (f.kind == "ref") {
            auto call = Collections(law, scope).relationCall(i, [this](size_t k) { return term(k); });
            if (!call.empty())
                return call;
        }
        if (auto text = Collections(law, scope).orderObservation(i); !text.empty()) {
            mark("order-field");
            return text;
        }
        if (auto text = Collections(law, scope).sequenceObservation(i); !text.empty()) {
            mark("sequence-observation");
            return text;
        }
        if (auto text = Collections(law, scope).predicateObservation(i); !text.empty()) {
            if (op.starts_with("c:Function."))
                mark("function-property");
            else if (op == "c:Nonempty" || op == "c:IsEmpty" || op == "c:Subsingleton" || op == "c:Nontrivial")
                mark("carrier-property");
            else
                mark("predicate-set");
            if (op == "c:Eq" || op == "c:Ne")
                mark("set-extensionality");
            return text;
        }
        if (auto text =
                Collections(law, scope)
                    .expression(
                        i, result.features, [this](size_t k) { return term(k); }, direct_goal ? &conditions : nullptr);
            !text.empty())
            return text;
        if (const auto field = binary_projection(law, n)) {
            const auto binding = resolve(field->function);
            if (binding.model == field->model) {
                mark("field-use");
                const auto a = term(field->left), b = term(field->right);
                return binding.name + "(" + a + ", " + b + ")";
            }
        }
        const auto count = n.args.size() - 1;
        auto pair = [&](size_t a, const string& token) {
            auto left = term(n[a]), right = term(n[a + 1]);
            if (i == law.result && left == right && (token == "==" || token == "<==>" || token == "<="))
                throw Gap{"reflexive", i};
            return "(" + left + " " + token + " " + right + ")";
        };
        if ((op == "c:Eq" || op == "c:Ne") && count == 3) {
            // The explicit carrier and universes remain in the D1 node.
            const auto carrier = type(n[1]);
            const string sign = op == "c:Eq" ? "==" : "!=";
            // These are equivalences in the source environment. The
            // independent target proof does not acquire extensionality.
            if (carrier == "@Prop" && f.token == op + "@[1]") {
                mark("prop-extensionality");
                auto body = pair(2, "<==>");
                return op == "c:Eq" ? body : "(!" + body + ")";
            }
            const auto& domain = law[n[1]];
            if (domain.token == "a:1" && bare(law.raw(domain[0])) == "c:Set" && predicate_domain(law, domain[1]) &&
                law[n[2]].kind == "ref" && law[n[3]].kind == "ref") {
                mark("set-extensionality");
                const auto a = term(n[2]), b = term(n[3]), x = fresh();
                if (a == b && i == law.result && op == "c:Eq")
                    throw Gap{"reflexive", i};
                auto body =
                    "forall (" + type(domain[1]) + " " + x + "){(" + a + "(" + x + ") <==> " + b + "(" + x + "))}";
                return op == "c:Eq" ? body : "(!" + body + ")";
            }
            if (carrier.starts_with("@Fin<") || carrier.starts_with("@Subtype(")) {
                auto a = term(n[2]), b = term(n[3]);
                if (a == b && i == law.result && op == "c:Eq")
                    throw Gap{"reflexive", i};
                mark("projected-equality");
                return "(value(" + a + ") " + sign + " value(" + b + "))";
            }
            const bool bag = domain.token == "a:1" && bare(law.raw(domain[0])) == "c:Multiset";
            if (!bag && !carrier.starts_with("@Fn<") && !carrier.starts_with("@Pi(") && !carrier.starts_with("@Type") &&
                !carrier.starts_with("@Instance<") && !carrier.starts_with("@Sigma(") && carrier != "@Prop") {
                mark("equality");
                return pair(2, sign);
            }
            // Keep the remaining higher-order equalities explicit.
            mark("extensionality");
        }
        if (auto expression = scalar(n, op); !expression.empty()) {
            mark("scalar");
            return expression;
        }
        // Never hoist an observation across a dependent binder or a
        // lambda. Its operands must remain in their originating scope.
        auto* local = active && active->scope == scope.size() ? active : nullptr;
        if (auto expression = additional(law, n, scope.size(), local, [this](size_t k) { return term(k); });
            !expression.empty()) {
            mark("general-model");
            return expression;
        }
        if (auto expression = predicates(
                law, n, scope.size(), [this](size_t k) { return type(k); }, [this](size_t k) { return term(k); });
            !expression.empty()) {
            mark("predicate-set");
            return expression;
        }
        if (count == 3 && (op == "c:Prod.fst" || op == "c:Prod.snd")) {
            mark("product-projection");
            return string(op == "c:Prod.fst" ? "fst(" : "snd(") + term(n[3]) + ")";
        }
        if (count == 3 && (op == "c:Subtype.val" || op == "c:Sigma.fst" || op == "c:Sigma.snd") &&
            law[n[2]].kind == "lambda" && law[n[2]][0] == n[1] &&
            products.at(n[2]) == (op == "c:Subtype.val" ? 'l' : 'a')) {
            mark("dependent-projection");
            return string(op == "c:Subtype.val" ? "value(" : op == "c:Sigma.fst" ? "fst(" : "snd(") + term(n[3]) + ")";
        }
        if (op == "c:Not" && count == 1)
            return "(!" + term(n[1]) + ")";
        if (op == "c:And" && count == 2)
            return pair(1, "&&");
        if (op == "c:Or" && count == 2)
            return pair(1, "||");
        if (op == "c:Iff" && count == 2)
            return pair(1, "<==>");
        if (op == "c:Exists" && count == 2 && law[n[2]].kind == "lambda" && law[n[2]][0] == n[1]) {
            if (products.at(n[2]) != 'l')
                throw Gap{"existential-domain", i};
            mark("existential");
            return abstraction(n[2], "exists");
        }
        if (auto match = operation(law, n)) {
            const auto& m = *match;
            mark("operation");
            if (m.op == Op::Literal)
                return m.name + "(" + law.raw(m.left).substr(2) + ")";
            auto left = term(m.left);
            if (m.op == Op::Unary)
                return m.name + "(" + left + ")";
            if (m.op == Op::Negation)
                return "(-" + left + ")";
            auto right = term(m.right);
            if (m.op == Op::Call)
                return m.name + "(" + left + ", " + right + ")";
            if (m.op == Op::ProjectOrder) {
                left = "value(" + left + ")";
                right = "value(" + right + ")";
            }
            return "(" + left + " " + m.name + " " + right + ")";
        }
        if (op == "c:Nat.succ" && count == 1)
            return "(" + term(n[1]) + " + @N(1))";
        if (op == "c:Int.ofNat" && count == 1)
            return "toInt(" + term(n[1]) + ")";
        if (op == "c:Int.neg" && count == 1)
            return "(-" + term(n[1]) + ")";
        if (f.kind != "ref" && f.kind != "symbol")
            throw Gap{"application-head-" + f.kind, i};
        const auto fn = f.kind == "ref" ? resolve(n[0]).name : reference(n[0]);
        Strings args;
        for (size_t j = 1; j < n.args.size(); ++j)
            args.push_back(term(n[j]));
        return fn + "(" + join(args, ", ") + ")";
    }
    string abstraction(size_t i, const string& prefix) {
        const auto& n = law[i];
        const auto domain = type(n[0]);
        const auto id = fresh();
        scope.push_back({id, "parameter", {}, n[0]});
        auto body = prefix == "family"                         ? type(n[1])
                    : prefix == "exists" || prefix == "forall" ? proposition(n[1])
                                                               : term(n[1]);
        scope.pop_back();
        return prefix + " (" + domain + " " + id + "){" + body + "}";
    }
    string term(size_t i) {
        Frame frame(*this, i);
        auto text = expression(i);
        if (text.size() > 262144)
            throw Gap{"expansion-limit", i};
        return text;
    }
    string expression(size_t i) {
        const auto& n = law[i];
        if (n.kind == "ref")
            return resolve(i).name;
        if (n.kind == "sort")
            return sort(i);
        if (n.kind == "number")
            return "@N(" + n.token.substr(2) + ")";
        if (n.kind == "symbol") {
            if (n.token == "c:True")
                return "true";
            if (n.token == "c:False")
                return "false";
            if (n.token == "c:Bool.true")
                return "decide(true)";
            if (n.token == "c:Bool.false")
                return "decide(false)";
            if (n.token == "c:Nat.zero")
                return "@N(0)";
            return type(i);
        }
        if (n.kind == "apply") {
            const auto op = bare(law.raw(n[0]));
            if (!binary_model(law, n).empty())
                return type(i);
            if ((n.token == "a:1" && (law.raw(n[0]) == "c:Fin" || law.raw(n[0]) == "c:List@[0]" ||
                                      (op == "c:List" && predicate_domain(law, n[1])) ||
                                      (op == "c:Set" && predicate_domain(law, n[1])))) ||
                (n.token == "a:2" && op == "c:Set.Elem" && predicate_domain(law, n[1]) && law[n[2]].kind == "ref") ||
                (n.token == "a:2" && (op == "c:Prod" || op == "c:Sigma" || op == "c:Subtype")))
                return type(i);
            return application(i);
        }
        if (n.kind == "lambda") {
            if (products.at(i) == 'p')
                throw Gap{"proof-lambda", i};
            const string kind = products.at(i) == 'a' ? "family" : "lambda";
            mark(kind);
            return abstraction(i, kind);
        }
        if (n.product()) {
            const auto role = products.at(i);
            if (role == 'f')
                return type(i);
            if (role == 'd')
                throw Gap{"proof-domain", i};
            if (role == 'q') {
                mark("universal");
                return abstraction(i, "forall");
            }
            mark("implication");
            const auto premise = term(n[0]);
            scope.push_back({fresh(), "expects"});
            const auto body = term(n[1]);
            scope.pop_back();
            return "(" + premise + " ==> " + body + ")";
        }
        throw Gap{"term-" + n.kind, i};
    }
    string binder(size_t index) {
        const auto& b = law.binders.at(index);
        const auto name = fresh();
        auto model = binary_model(law, law[b.domain]);
        const auto level = [this, &b](const string& u) {
            if (u == "0")
                return u;
            const auto param = parameters.find(u);
            if (param == parameters.end())
                throw Gap{"universe-assignment", b.domain};
            return param->second;
        };
        auto domain =
            Collections(law, scope).domain(b, [this](size_t k) { return reference(k); }, level, conditions, model);
        if (domain.empty())
            domain = b.role == "expects" ? proposition(b.domain) : type(b.domain, b.role == "instance");
        else
            mark(model);
        scope.push_back({name, b.role, model, b.domain});
        result.telescope.push_back(name + ":" + b.role + ":" + to_string(b.domain));
        if (b.role == "expects")
            return domain;
        return domain + " " + name;
    }

  public:
    Translator(const Law& l, const Symbols& s) : law(l), symbols(s) {}
    Target run(const Strings& levels, string_view tags) {
        attach(tags);
        Strings args, tail;
        for (const auto& level : levels) {
            const auto param = "u" + to_string(parameters.size());
            check(parameters.emplace(level, param).second, "duplicate level binder");
            args.push_back("@Level " + param);
        }
        if (!levels.empty())
            mark("universe");
        size_t k = 0;
        for (; k < law.binders.size() && law.binders[k].role != "expects"; ++k) {
            const auto& b = law.binders[k];
            const auto order = Collections(law, scope).orderBinder(b, args, conditions);
            if (order.empty()) {
                args.push_back(binder(k));
                continue;
            }
            const auto id = fresh();
            scope.push_back({id, b.role, order, b.domain});
            result.telescope.push_back(id + ":" + b.role + ":" + to_string(b.domain));
            mark("order-dictionary");
        }
        for (; k < law.binders.size() && law.binders[k].role == "expects"; ++k) {
            const auto id = fresh();
            auto premise = binder(k);
            if (premise == "false")
                throw Gap{"empty-domain", law.binders[k].domain};
            conditions.push_back(id + " : " + premise);
        }
        for (; k < law.binders.size(); ++k) {
            const auto& b = law.binders[k];
            if (b.role == "instance" || b.role == "type" || b.role == "proposition")
                throw Gap{"higher-rank-telescope", b.domain};
            tail.push_back(binder(k));
        }
        // All instance binders occur before the first source premise.
        // Include maps in the tail as well when auditing their domains.
        Collections(law, scope).requireKeys([this](size_t i) { return reference(i); });
        direct_goal = tail.empty();
        string goal = proposition(law.result);
        if (goal == "true")
            throw Gap{"reflexive", law.result};
        while (!tail.empty()) {
            const auto& b = law.binders[--k];
            if (b.role == "expects")
                goal = "(" + tail.back() + " ==> " + goal + ")";
            else
                goal = "forall (" + tail.back() + "){" + goal + "}";
            tail.pop_back();
        }
        for (const auto& premise : conditions) {
            const auto colon = premise.find(" : ");
            if (premise.substr(colon == string::npos ? 0 : colon + 3) == goal)
                throw Gap{"premise-copy", law.result};
        }
        result.statement = "(" + join(args, ", ") + ")";
        if (!conditions.empty())
            result.statement += " expects (" + join(conditions, ", ") + ")";
        result.statement += " proves (" + goal + ");";
        return std::move(result);
    }
};
} // namespace
Target translate(const Law& law, const Strings& levels, const Symbols& symbols, string_view products) {
    return Translator(law, symbols).run(levels, products);
}
} // namespace math::general
