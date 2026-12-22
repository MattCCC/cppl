// SPEC: EXISTS-001, EXISTS-004, SCHEMA-010, SCHEMA-012, SCHEMA-026, SCHEMA-031,
// SCHEMA-036, SCHEMA-037, SCHEMA-038, SCHEMA-039, SCHEMA-040, SCHEMA-067, SCHEMA-068.
// Rebuild first-order goals without a producer-supplied list of side conditions.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::artifact::detail {
std::string_view model_domain(std::string_view operation) {
    if (operation == "natSub" || operation == "natDiv" || operation == "natMod")
        return "natural";
    if (operation == "truncDiv" || operation == "truncMod" || operation == "euclidDiv" || operation == "euclidMod")
        return "integer";
    return {};
}

namespace {
namespace k = kernel;
using N = SchemaNode;
using T = kernel::Term;
using P = kernel::Proposition;
using Op = kernel::PrimOp;

void require(bool ok, const char* message = "invalid scalar Law") {
    if (!ok)
        throw Invalid{message};
}

bool shape(const N& n, std::string_view tag, std::size_t arity = 0) {
    return n.tag == tag && !n.slot && n.parts.size() == arity;
}
bool scalar(const N& n) {
    return shape(n, "integer") || shape(n, "boolean") || shape(n, "natural");
}
k::IntType carrier(const N& type) {
    require(scalar(type), "expected an unrestricted scalar");
    return type.tag == "boolean" ? k::kBoolean : k::kMathInteger;
}

const N& role(const N& law) {
    require(shape(law, "scalar", 2) && identifier(law.parts[0]) && !law.parts[1].slot, "invalid scalar declaration");
    return law.parts[1];
}

struct Value {
    N type;
    T term;
};
using Scope = std::vector<Value>;

struct Concrete {
    const std::vector<SchemaClaim>& prefix;
    std::size_t fuel{kNodes * 4};

    void charge() {
        require(fuel != 0, "scalar substitution limit");
        --fuel;
    }

    const N& dependency(std::size_t ordinal, const N& digest, std::string_view expected) const {
        require(ordinal < prefix.size(), "missing or cyclic scalar dependency");
        const auto& claim = prefix[ordinal];
        require(claim.identity.size() == 64 && shape(digest, "d" + claim.identity),
                "scalar dependency identity mismatch");
        const auto& r = role(claim.statement);
        require(r.tag == expected, "wrong scalar proof role");
        return r;
    }

    const N& quotient(const N& q) const {
        require(q.tag == "quot" && q.parts.size() == 3, "missing quotient proof group");
        const auto& r = dependency(q.slot, q.parts[0], "reflexive");
        const auto& s = dependency(q.slot + 1, q.parts[1], "symmetric");
        const auto& t = dependency(q.slot + 2, q.parts[2], "transitive");
        require(r.parts.size() == 3 && scalar(r.parts[1]) && r.parts == s.parts && r.parts == t.parts,
                "different quotient relations");
        return r;
    }

    N underlying(const N& type) const {
        if (type.tag == "quot")
            return quotient(type).parts[1];
        require(scalar(type), "invalid scalar domain");
        return type;
    }

    Scope variables(const std::vector<N>& types) const {
        Scope scope;
        for (const auto& type : types) {
            (void)underlying(type);
            const auto index = static_cast<std::uint32_t>(types.size() - scope.size() - 1);
            scope.push_back({type, T::variable({index})});
        }
        return scope;
    }

    P close(const Scope& scope, P body) const {
        for (const auto& entry : std::views::reverse(scope)) {
            const auto t = underlying(entry.type);
            if (t.tag == "natural") {
                auto guard = T::primitive(Op::LessEqual, k::kMathInteger, {T::literal(k::kMathInteger, 0), entry.term});
                body = P::implication(k::predicate(guard, true), std::move(body));
            }
        }
        for (const auto& entry : std::views::reverse(scope))
            body = P::for_all(k::Type{carrier(underlying(entry.type))}, std::move(body));
        return body;
    }

    Value apply_lift(const N& decl, Value arg) {
        require(decl.parts.size() == 4 && decl.parts[1] == arg.type, "different quotient argument");
        const auto& q = quotient(arg.type);
        arg.type = q.parts[1];
        auto out = value(decl.parts[3], {std::move(arg)});
        require(scalar(decl.parts[2]) && out.type == decl.parts[2], "lift result type mismatch");
        return out;
    }

    // Every duplicated subtree counts against the same budget as source
    // nodes. A nested Euclidean correction must not amplify work unboundedly.
    void charge_tree(const T& t) {
        charge();
        if (const auto* op = std::get_if<k::Prim>(&t.node))
            for (const auto& arg : op->arguments)
                charge_tree(arg);
    }

    static T number(k::Wide value) {
        return T::literal(k::kMathInteger, value);
    }
    static T numeric(Op op, const T& a, const T& b) {
        return T::primitive(op, k::kMathInteger, {a, b});
    }
    static T select(const T& guard, const T& yes, const T& no, k::IntType t = k::kMathInteger) {
        return T::primitive(Op::Select, t, {guard, yes, no});
    }

    Value model(const N& n, const Value& a, const Value& b) {
        const auto domain = model_domain(n.tag);
        const bool euclidean = n.tag == "euclidDiv" || n.tag == "euclidMod";
        require(!domain.empty(), "unsupported or partial scalar operation");
        require(a.type == b.type && a.type.tag == domain, "wrong model operand type");
        const auto& x = a.term;
        const auto& y = b.term;
        const auto z = number(0);
        const auto result = [&](T term) {
            charge_tree(term);
            return Value{a.type, std::move(term)};
        };
        if (n.tag == "natSub")
            return result(select(numeric(Op::Less, x, y), z, numeric(Op::SubWrap, x, y)));
        const bool div = n.tag.ends_with("Div");
        const auto& zero_result = div ? z : x;
        if (y == z)
            return result(zero_result);
        T normal = numeric(div ? Op::Quotient : Op::Remainder, x, y);
        if (euclidean) {
            const auto negative = numeric(Op::Less, numeric(Op::Remainder, x, y), z);
            const auto amount = div ? number(1) : y;
            const auto adjustment = select(numeric(Op::Less, z, y), amount, numeric(Op::SubWrap, z, amount));
            normal = select(negative, numeric(div ? Op::SubWrap : Op::AddWrap, normal, adjustment), normal);
        }
        return result(select(numeric(Op::Equal, y, z), zero_result, normal));
    }

    T decide(const N& n, const Scope& scope) {
        charge();
        if (shape(n, "top") || shape(n, "bottom"))
            return T::literal(k::kBoolean, n.tag == "top" ? 1 : 0);
        if (shape(n, "holds", 1)) {
            auto arg = value(n.parts[0], scope);
            require(shape(arg.type, "boolean"), "expected a Boolean value");
            return std::move(arg.term);
        }
        require(n.slot == 0 && n.parts.size() == 2, "expected decidable scalar condition");
        const auto& a = n.parts[0];
        const auto& b = n.parts[1];
        if (n.tag == "and" || n.tag == "or" || n.tag == "imp" || n.tag == "iff") {
            const auto p = decide(a, scope);
            const auto q = decide(b, scope);
            if (n.tag == "iff")
                return T::primitive(Op::Equal, k::kBoolean, {p, q});
            const auto yes = T::literal(k::kBoolean, 1);
            const auto no = T::literal(k::kBoolean, 0);
            if (n.tag == "and")
                return select(p, q, no, k::kBoolean);
            return n.tag == "or" ? select(p, yes, q, k::kBoolean) : select(p, q, yes, k::kBoolean);
        }
        auto x = value(a, scope);
        auto y = value(b, scope);
        require(scalar(x.type) && x.type == y.type, "invalid decision operands");
        if (n.tag == "eq")
            return T::primitive(Op::Equal, carrier(x.type), {x.term, y.term});
        require(x.type.tag != "boolean" && (n.tag == "lt" || n.tag == "le"), "expected numeric order");
        return numeric(n.tag == "lt" ? Op::Less : Op::LessEqual, x.term, y.term);
    }

    Value value(const N& n, const Scope& scope) {
        charge();
        const auto& args = n.parts;
        if (n.tag == "ref" && args.empty()) {
            require(n.slot < scope.size(), "escaped scalar variable");
            return scope[n.slot];
        }
        if (args.empty() && (n.tag == "nat_lit" || n.tag == "int_lit"))
            return {N{n.tag == "nat_lit" ? "natural" : "integer"}, T::literal(k::kMathInteger, n.slot)};
        if (n.tag == "project" && args.size() == 2) {
            const auto& decl = dependency(n.slot, args.front(), "independent");
            return apply_lift(decl, value(args.back(), scope));
        }
        if (shape(n, "decide", 1))
            return {N{"boolean"}, decide(args[0], scope)};
        if (shape(n, "toInt", 1)) {
            auto input = value(args[0], scope);
            require(input.type.tag == "natural", "expected natural");
            return {N{"integer"}, std::move(input.term)};
        }
        if (shape(n, "choice", 3)) {
            const auto guard = decide(args[0], scope);
            auto yes = value(args[1], scope);
            auto no = value(args[2], scope);
            require(yes.type == no.type && scalar(yes.type), "different choice arm types");
            return {yes.type, select(guard, yes.term, no.term, carrier(yes.type))};
        }
        require(!n.slot && args.size() == 2, "invalid scalar operation");
        auto a = value(args[0], scope);
        auto b = value(args[1], scope);
        require(a.type == b.type && (a.type.tag == "integer" || a.type.tag == "natural"),
                "expected equal numeric domains");
        auto op = Op::AddWrap;
        if (n.tag == "mul")
            op = Op::MulWrap;
        else if (n.tag == "sub" && a.type.tag == "integer")
            op = Op::SubWrap;
        else if (n.tag != "add")
            return model(n, a, b);
        return {a.type, T::primitive(op, k::kMathInteger, {std::move(a.term), std::move(b.term)})};
    }

    P equal(const Value& a, const Value& b) {
        require(a.type == b.type, "different scalar or quotient types");
        if (a.type.tag == "quot") {
            const auto& q = quotient(a.type);
            const auto& t = q.parts[1];
            return formula(q.parts[2], {{t, a.term}, {t, b.term}});
        }
        return P::equality(k::Type{carrier(a.type)}, a.term, b.term);
    }

    P formula(const N& n, const Scope& scope) {
        charge();
        if (shape(n, "top"))
            return P::implication(P::falsity(), P::falsity());
        if (shape(n, "bottom"))
            return P::falsity();
        if (shape(n, "holds", 1)) {
            auto decision = value(n.parts[0], scope);
            require(shape(decision.type, "boolean"), "expected a Boolean value");
            return k::predicate(decision.term, true);
        }
        require(n.parts.size() == 2 && !n.slot, "expected scalar proposition");
        const auto& a = n.parts[0];
        const auto& b = n.parts[1];
        if (n.tag == "iff")
            return P::conjunction(P::implication(formula(a, scope), formula(b, scope)),
                                  P::implication(formula(b, scope), formula(a, scope)));
        if (n.tag == "and" || n.tag == "or" || n.tag == "imp") {
            auto left = formula(a, scope);
            auto right = formula(b, scope);
            if (n.tag == "imp")
                return P::implication(std::move(left), std::move(right));
            return n.tag == "and" ? P::conjunction(std::move(left), std::move(right))
                                  : P::disjunction(std::move(left), std::move(right));
        }
        auto x = value(a, scope);
        auto y = value(b, scope);
        if (n.tag == "eq")
            return equal(x, y);
        require(x.type == y.type && (x.type.tag == "integer" || x.type.tag == "natural"),
                "expected equal numeric domains");
        require(n.tag == "lt" || n.tag == "le", "invalid scalar comparison");
        return k::predicate(T::primitive(n.tag == "lt" ? Op::Less : Op::LessEqual, k::kMathInteger,
                                         {std::move(x.term), std::move(y.term)}),
                            true);
    }

    P equivalence(const N& decl) {
        const auto& d = decl.parts;
        require(d.size() == 3 && identifier(d[0]) && scalar(d[1]), "invalid quotient declaration");
        const auto& t = d[1];
        const auto scope = variables(std::vector<N>(decl.tag == "reflexive" ? 1 : decl.tag == "symmetric" ? 2 : 3, t));
        const auto related = [&](std::size_t x, std::size_t y) {
            return formula(d[2], {scope.at(x), scope.at(y)});
        };
        if (decl.tag == "reflexive")
            return close(scope, related(0, 0));
        if (decl.tag == "symmetric")
            return close(scope, P::implication(related(0, 1), related(1, 0)));
        return close(scope, P::implication(P::conjunction(related(0, 1), related(1, 2)), related(0, 2)));
    }

    N substitute(const N& n, const N& edge) {
        charge();
        if (n.tag == "ref") {
            require(n.parts.empty() && n.slot < edge.parts.size() - 1, "invalid scalar substitution slot");
            return edge.parts.at(n.slot + 1);
        }
        N out{n.tag, n.slot};
        for (const auto& part : n.parts)
            out.parts.push_back(substitute(part, edge));
        return out;
    }

    // Both sides are already typed, including the guard and *both* arms
    // of every choice. Only one pair of holes may differ under the
    // common (binder-free) context, possibly repeated many times.
    void residue_context(const N& a, const N& b, const N*& lhs, const N*& rhs) {
        charge();
        if (a == b)
            return;
        require(a.tag == b.tag && a.slot == b.slot && a.parts.size() == b.parts.size(), "different residue contexts");
        if (shape(a, "euclidMod", 2)) {
            require(a.parts[1] == b.parts[1], "different divisors");
            require(!lhs || (*lhs == a && *rhs == b), "different residue occurrences");
            lhs = &a;
            rhs = &b;
            return;
        }
        for (std::size_t i = 0; i < a.parts.size(); ++i)
            residue_context(a.parts[i], b.parts[i], lhs, rhs);
    }

    static bool ring_operation(const N& n) {
        return shape(n, "add", 2) || shape(n, "sub", 2) || shape(n, "mul", 2);
    }

    // A representative modulo d is only usable below euclidMod(_,d).
    // See residue_steps in TypedLawReplay. In particular no reduction
    // descends into a comparison, a truncating remainder or a cast.
    N representative(const N& n, const N& d) {
        charge();
        if (n == d)
            return {"int_lit"};
        if (shape(n, "euclidMod", 2) && n.parts[1] == d)
            return representative(n.parts[0], d);
        if (shape(n, "choice", 3)) {
            auto yes = representative(n.parts[1], d);
            if (yes == representative(n.parts[2], d))
                return yes;
        }
        if (!ring_operation(n))
            return n;
        auto x = representative(n.parts[0], d);
        auto y = representative(n.parts[1], d);
        if (n.tag != "mul" && shape(y, "int_lit"))
            return x;
        if (n.tag == "add" && shape(x, "int_lit"))
            return y;
        if (n.tag == "mul" && (shape(x, "int_lit") || shape(y, "int_lit")))
            return {"int_lit"};
        return {n.tag, 0, {std::move(x), std::move(y)}};
    }

    bool common_context(const N& a, const N& b, const N& x, const N& y) {
        charge();
        if ((a == x && b == y) || (a == y && b == x))
            return true;
        if (a.tag != b.tag || !ring_operation(a) || !ring_operation(b))
            return false;
        for (std::size_t i = 0; i < 2; ++i)
            if (a.parts[i] == b.parts[i])
                return common_context(a.parts[1 - i], b.parts[1 - i], x, y);
        return false;
    }

    P residue(const N& eq, const N& given, const Scope& scope) {
        require(shape(eq, "eq", 2), "expected a residue equality");
        const N* lhs = nullptr;
        const N* rhs = nullptr;
        residue_context(eq.parts[0], eq.parts[1], lhs, rhs);
        require(lhs && rhs, "missing residue comparison");
        const auto& d = lhs->parts[1];
        auto a = representative(lhs->parts[0], d);
        auto b = representative(rhs->parts[0], d);
        if (a == b)
            return equal(value(a, scope), value(b, scope));
        for (const auto& fact : given.parts) {
            if (!shape(fact, "eq", 2) || !shape(value(fact.parts[0], scope).type, "integer"))
                continue;
            auto x = representative(fact.parts[0], d);
            auto y = representative(fact.parts[1], d);
            if (common_context(a, b, x, y))
                return formula(fact, scope);
        }
        throw Invalid{"missing residue equality"};
    }

    P theorem(const N& decl) {
        const auto& d = decl.parts;
        require(d.size() == 4 && d[0].tag == "context" && !d[0].slot && d[1].tag == "given" && !d[1].slot,
                "invalid scalar sequent");
        const auto scope = variables(d[0].parts);
        auto goal = formula(d[2], scope);
        const auto& edge = d[3];
        if (shape(edge, "residue")) {
            for (const auto& premise : d[1].parts)
                (void)formula(premise, scope);
            goal = residue(d[2], d[1], scope);
        } else if (!shape(edge, "direct")) {
            require(edge.tag == "specialize" && !edge.parts.empty(), "invalid scalar application");
            const auto& prior = dependency(edge.slot, edge.parts[0], "theorem").parts;
            require(prior.size() == 4 && prior[0].parts.size() + 1 == edge.parts.size(), "scalar application arity");
            for (std::size_t i = 0; i < prior[0].parts.size(); ++i)
                require(value(edge.parts[i + 1], scope).type == prior[0].parts[i],
                        "different scalar application domain");
            require(substitute(prior[2], edge) == d[2], "scalar application result mismatch");
            goal = P::implication(P::falsity(), P::falsity());
            for (const auto& premise : prior[1].parts)
                goal = P::conjunction(std::move(goal), formula(substitute(premise, edge), scope));
        }
        for (const auto& premise : std::views::reverse(d[1].parts))
            goal = P::implication(formula(premise, scope), std::move(goal));
        return close(scope, std::move(goal));
    }
};
// The original sequent has already been checked in this exact scope.
// A slot stands for an arbitrary scalar value, never for a carrier label.
// Its source valuation is the value of the *whole* observed expression.
struct Observations {
    const Telescope& context;
    bool mixed;
    Relations facts{};
    std::map<std::string, std::size_t> slots{};
    N types{"context"};
    N given{"given"};
    struct Point {
        std::size_t function;
        std::vector<N> arguments;
        N result;
    };
    std::vector<Point> calls{};
    std::size_t budget{kNodes * 4};

    void charge(const N& n) {
        require(budget > 0, "observation expansion limit");
        --budget;
        for (const auto& child : n.parts)
            charge(child);
    }

    // SPEC: SCHEMA-029. Equal arguments give equal results. A finite
    // index is its natural value, so equal values identify two indices.
    // Observing a value may record further calls: compare only earlier ones.
    void congruence(const Point& point) {
        const auto& signature = context[point.function].parts;
        const auto earlier = calls.size();
        for (std::size_t c = 0; c < earlier; ++c) {
            const auto prior = calls[c];
            if (prior.function != point.function)
                continue;
            N equal{"top"};
            bool comparable = true;
            for (std::size_t j = 0; j < point.arguments.size(); ++j) {
                const auto& left = prior.arguments.at(j);
                const auto& right = point.arguments[j];
                if (left == right)
                    continue;
                N pair;
                if (!scalar(signature.at(j))) {
                    if (!facts.path(left, right)) {
                        if (signature[j].tag != "fin") {
                            comparable = false;
                            break;
                        }
                        pair = {"eq", 0, {value(N{"value", 0, {left}}), value(N{"value", 0, {right}})}};
                    }
                } else {
                    charge(left);
                    charge(right);
                    pair = {"eq", 0, {left, right}};
                }
                if (pair.tag.empty())
                    continue;
                equal = equal.tag == "top" ? std::move(pair) : N{"and", 0, {std::move(equal), std::move(pair)}};
            }
            if (comparable) {
                require(given.parts.size() < kSlots, "observation pair limit");
                given.parts.push_back({"imp", 0, {std::move(equal), N{"eq", 0, {prior.result, point.result}}}});
            }
        }
    }

    // Variant zero never allocated argument slots for a tuple with
    // both opaque and scalar positions. Preserve that exact sequent.
    bool track(const N& signature) const {
        if (mixed)
            return true;
        const bool first = scalar(signature.parts.front());
        for (std::size_t j = 1; j + 1 < signature.parts.size(); ++j)
            if (scalar(signature.parts[j]) != first)
                return false;
        return true;
    }

    N observe(const N& n, const N& type) {
        require(scalar(type), "expected a scalar observation");
        const auto key = encode_schema(n);
        require(!key.empty(), "invalid observation identity");
        if (const auto it = slots.find(key); it != slots.end())
            return {"ref", it->second};
        std::vector<N> args;
        if (n.tag == "call" && context.at(n.slot).tag == "fn" && track(context.at(n.slot))) {
            const auto& signature = context.at(n.slot).parts;
            for (std::size_t j = 0; j < n.parts.size(); ++j) {
                if (scalar(signature.at(j)))
                    args.push_back(value(n.parts[j]));
                else {
                    charge(n.parts[j]);
                    args.push_back(n.parts[j]);
                }
            }
        }
        require(types.parts.size() < kSlots, "scalar observation limit");
        N result{"ref", types.parts.size()};
        slots.emplace(key, result.slot);
        types.parts.push_back(type);
        // A call or branch can also return an index. Record the bound
        // after substitution, without observing either branch in isolation.
        if (n.tag == "value" && n.parts.front().tag != "ref") {
            const auto domain = infer_type(n.parts.front(), context);
            if (domain.tag == "fin") {
                charge(domain);
                auto upper = value(domain.parts.front());
                require(given.parts.size() < kSlots, "finite observation limit");
                given.parts.push_back({"lt", 0, {result, std::move(upper)}});
            }
        }
        if (!args.empty()) {
            Point point{n.slot, std::move(args), result};
            congruence(point);
            calls.push_back(std::move(point));
        }
        return result;
    }

    N value(const N& n) {
        if (n.tag == "nat_lit" || n.tag == "int_lit")
            return n;
        if (n.tag == "toInt")
            return {"toInt", 0, {value(n.parts[0])}};
        if (n.tag == "decide")
            return {"decide", 0, {formula(n.parts[0])}};
        if (n.tag == "add" || n.tag == "sub" || n.tag == "mul" || !model_domain(n.tag).empty())
            return {n.tag, 0, {value(n.parts[0]), value(n.parts[1])}};
        // In particular do not hoist either arm of a choice, which
        // might have a definedness witness only in its own branch.
        return observe(n, infer_type(n, context));
    }

    // Inside this scalar property slot zero is the fresh natural. Check
    // observations in the smaller scope, then shift over exactly one slot.
    bool outer_term(const N& n) const {
        if (n.tag == "ref")
            return n.slot < context.size();
        return std::ranges::all_of(n.parts, [&](const N& child) { return outer_term(child); });
    }

    N index_property(const N& n, bool finite) {
        if (n.tag == "top" || n.tag == "bottom" || n.tag == "nat_lit" || n.tag == "int_lit")
            return n;
        if (n.tag == "ref" || (n.tag == "value" && n.parts.front().tag == "ref")) {
            if (n.tag == "ref" && n.slot == context.size())
                return {"ref", 0};
            if (finite && n.tag == "value" && n.parts.front().slot == context.size())
                return {"ref", 0};
        }
        if ((n.tag == "ref" || n.tag == "value" || n.tag == "call" || n.tag == "member" || n.tag == "invoke" ||
             n.tag == "size" || n.tag == "at" || n.tag == "fst" || n.tag == "snd" || n.tag == "choice") &&
            outer_term(n)) {
            const auto type = infer_type(n, context);
            if (type.tag == "prop" && facts.predicate(n))
                return {"top"};
            const auto outer = observe(n, type);
            return {"ref", outer.slot + 1};
        }
        require(n.tag == "eq" || n.tag == "heq" || n.tag == "lt" || n.tag == "le" || n.tag == "and" || n.tag == "or" ||
                    n.tag == "imp" || n.tag == "iff" || n.tag == "holds" || n.tag == "decide" || n.tag == "toInt" ||
                    n.tag == "add" || n.tag == "sub" || n.tag == "mul" || !model_domain(n.tag).empty(),
                finite ? "expected scalar finite index property" : "expected scalar natural witness property");
        N out{n.tag == "heq" ? "eq" : n.tag};
        for (const auto& child : n.parts)
            out.parts.push_back(index_property(child, finite));
        return out;
    }

    P witness_goal(const N& body) {
        const auto& domain = body.parts[0];
        const bool finite = domain.tag == "fin";
        const auto limit = finite ? value(domain.parts.front()) : N{"nat_lit"};
        const auto property = index_property(body.parts[1], finite);
        const std::vector<SchemaClaim> empty;
        Concrete scalar_goal{empty};
        const auto outer = scalar_goal.variables(types.parts);
        const auto index = T::variable({0});
        Scope inner{{N{"natural"}, index}};
        for (const auto& entry : outer)
            inner.push_back({entry.type, k::shift(entry.term, 1)});
        const auto low = Concrete::numeric(Op::LessEqual, Concrete::number(0), index);
        auto range = k::predicate(low, true);
        if (finite) {
            const auto upper = scalar_goal.value(limit, outer);
            require(upper.type.tag == "natural", "expected natural witness bound");
            const auto high = Concrete::numeric(Op::Less, index, k::shift(upper.term, 1));
            range = P::conjunction(std::move(range), k::predicate(high, true));
        }
        auto goal =
            P::exists(k::Type{k::kMathInteger}, P::conjunction(std::move(range), scalar_goal.formula(property, inner)));
        for (const auto& premise : std::views::reverse(given.parts))
            goal = P::implication(scalar_goal.formula(premise, outer), std::move(goal));
        return scalar_goal.close(outer, std::move(goal));
    }

    N formula(const N& n) {
        if (n.tag == "top" || n.tag == "bottom")
            return n;
        if (n.tag == "contains")
            return {"holds", 0, {observe(n, N{"boolean"})}};
        if (n.tag == "holds")
            return {"holds", 0, {value(n.parts[0])}};
        if (n.tag == "imp" || n.tag == "iff" || n.tag == "and" || n.tag == "or")
            return {n.tag, 0, {formula(n.parts[0]), formula(n.parts[1])}};
        // The source implication assumes all original facts. Only a
        // consequence of those facts may become true here. Never model
        // an unknown proposition or abstract equality as a Boolean.
        if ((n.tag == "ref" || n.tag == "call" || n.tag == "invoke") && facts.predicate(n))
            return {"top"};
        if ((n.tag == "eq" || n.tag == "heq") && !scalar(infer_type(n.parts.front(), context))) {
            require(facts.path(n.parts[0], n.parts[1]).has_value(), "unproved non-scalar observation equality");
            return {"top"};
        }
        require(n.tag == "eq" || n.tag == "heq" || n.tag == "lt" || n.tag == "le",
                "expected a scalar proposition under observation");
        return {n.tag == "heq" ? "eq" : n.tag, 0, {value(n.parts[0]), value(n.parts[1])}};
    }
};
} // namespace

kernel::Proposition observed_goal(const Telescope& context, const Telescope& guards, const Telescope& hypotheses,
                                  const SchemaNode& body, bool mixed) {
    Observations replay{context, mixed};
    for (const auto& domain : guards)
        replay.facts.collect(domain);
    for (const auto& premise : hypotheses)
        replay.facts.collect(premise);
    for (const auto& guard : guards) {
        auto condition = replay.formula(guard);
        replay.given.parts.push_back(std::move(condition));
    }
    for (const auto& premise : hypotheses) {
        auto condition = replay.formula(premise);
        replay.given.parts.push_back(std::move(condition));
    }
    if (shape(body, "some", 2) && (shape(body.parts.front(), "natural") || shape(body.parts.front(), "fin", 1)))
        return replay.witness_goal(body);
    auto goal = replay.formula(body);
    const std::vector<SchemaClaim> empty;
    return Concrete{empty}.theorem(
        {"theorem", 0, {std::move(replay.types), std::move(replay.given), std::move(goal), N{"direct"}}});
}

// Equivalence evidence is a contiguous group in the typed prefix. No
// theorem or end of document may appear in the middle of a group.
void complete_group(const std::vector<SchemaClaim>& prefix, const SchemaNode* next) {
    const auto* r = next && next->tag == "scalar" ? &role(*next) : nullptr;
    const auto* before =
        !prefix.empty() && prefix.back().statement.tag == "scalar" ? &role(prefix.back().statement) : nullptr;
    if (before && (before->tag == "reflexive" || before->tag == "symmetric")) {
        require(r && r->tag == (before->tag == "reflexive" ? "symmetric" : "transitive"),
                "missing or reordered quotient proof");
        require(before->parts == r->parts, "different quotient relations");
    } else
        require(!r || (r->tag != "symmetric" && r->tag != "transitive"), "orphan quotient proof");
}

kernel::Proposition scalar_goal(const SchemaNode& law, const std::vector<SchemaClaim>& prefix) {
    const auto& r = role(law);
    const auto& d = r.parts;
    Concrete replay{prefix};
    if (r.tag == "theorem")
        return replay.theorem(r);
    require(!d.empty() && identifier(d[0]), "invalid side declaration");
    const auto named = [&](std::string_view suffix) {
        require(law.parts.front().tag == d[0].tag + std::string(suffix), "different scalar proof subject");
    };
    if (r.tag == "independent") {
        named("Independent");
        require(d.size() == 4, "invalid lift declaration");
        const auto scope = replay.variables({d[1], d[1]});
        const auto premise = replay.equal(scope[0], scope[1]);
        auto left = replay.apply_lift(r, scope[0]);
        auto right = replay.apply_lift(r, scope[1]);
        return replay.close(scope, P::implication(premise, replay.equal(left, right)));
    }
    require(r.tag == "reflexive" || r.tag == "symmetric" || r.tag == "transitive", "unknown scalar proof role");
    named(r.tag == "reflexive" ? "Reflexive" : r.tag == "symmetric" ? "Symmetric" : "Transitive");
    return replay.equivalence(r);
}
} // namespace cppl::artifact::detail
