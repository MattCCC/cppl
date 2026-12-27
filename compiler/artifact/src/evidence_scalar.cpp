// SPEC: EXISTS-001, EXISTS-004, SCHEMA-010, SCHEMA-012, SCHEMA-026, SCHEMA-031,
// SCHEMA-036, SCHEMA-037, SCHEMA-038, SCHEMA-039, SCHEMA-040, SCHEMA-067, SCHEMA-068, SCHEMA-094.
// Rebuild first-order goals without a producer-supplied list of side conditions.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_reads.hpp"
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
    // The calls of a theorem, observed in the slots after its parameters.
    std::vector<N> calls{};
    std::size_t parameters{};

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

    // SCHEMA-031. A function parameter maps unrestricted scalars to one.
    // It has no first-order binder: each of its calls is observed instead.
    static bool function(const N& type) {
        if (type.tag != "fn")
            return false;
        require(!type.slot && type.parts.size() >= 2 && std::ranges::all_of(type.parts, scalar),
                "expected a function over unrestricted scalars");
        return true;
    }

    Scope variables(const std::vector<N>& types) const {
        const auto binders =
            static_cast<std::uint32_t>(std::ranges::count_if(types, [](const N& t) { return !function(t); }));
        Scope scope;
        std::uint32_t bound = 0;
        for (const auto& type : types) {
            if (function(type)) {
                // Never part of a term: every use is type checked first.
                scope.push_back({type, T::literal(k::kBoolean, 0)});
                continue;
            }
            (void)underlying(type);
            const auto index = binders - ++bound;
            scope.push_back({type, T::variable({index})});
        }
        return scope;
    }

    // Each distinct call is one observation, inner calls first. Its value
    // is an additional universally quantified slot after the parameters.
    void collect(const N& n, const std::vector<N>& types) {
        charge();
        for (const auto& part : n.parts)
            collect(part, types);
        if (n.tag != "call")
            return;
        require(!n.slot && n.parts.size() >= 2 && n.parts[0].tag == "ref" && n.parts[0].parts.empty() &&
                    n.parts[0].slot < types.size(),
                "invalid function call");
        const auto& signature = types[n.parts[0].slot];
        require(function(signature) && signature.parts.size() == n.parts.size(), "function call arity");
        if (std::ranges::find(calls, n) == calls.end()) {
            require(calls.size() < kSlots, "function observation limit");
            calls.push_back(n);
        }
    }

    // SCHEMA-029. Equal arguments give equal results. Nothing else is
    // known about the value of a call.
    std::vector<P> congruence(const Scope& scope) {
        std::vector<P> facts;
        for (std::size_t a = 0; a < calls.size(); ++a)
            for (std::size_t b = a + 1; b < calls.size(); ++b) {
                charge();
                const auto& left = calls[a];
                const auto& right = calls[b];
                if (left.parts[0] != right.parts[0])
                    continue;
                auto fact = equal(scope.at(parameters + a), scope.at(parameters + b));
                for (std::size_t j = right.parts.size() - 1; j > 0; --j)
                    if (left.parts[j] != right.parts[j])
                        fact = P::implication(equal(value(left.parts[j], scope), value(right.parts[j], scope)),
                                              std::move(fact));
                facts.push_back(std::move(fact));
            }
        return facts;
    }

    P close(const Scope& scope, P body) const {
        for (const auto& entry : std::views::reverse(scope)) {
            if (function(entry.type))
                continue;
            const auto t = underlying(entry.type);
            if (t.tag == "natural") {
                auto guard = T::primitive(Op::LessEqual, k::kMathInteger, {T::literal(k::kMathInteger, 0), entry.term});
                body = P::implication(k::predicate(guard, true), std::move(body));
            }
        }
        for (const auto& entry : std::views::reverse(scope))
            if (!function(entry.type))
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
        if (n.tag == "call") {
            const auto it = std::ranges::find(calls, n);
            require(it != calls.end(), "unobserved function call");
            const auto signature = value(args[0], scope).type;
            for (std::size_t j = 1; j < args.size(); ++j)
                require(value(args[j], scope).type == signature.parts.at(j - 1), "function argument type mismatch");
            return scope.at(parameters + static_cast<std::size_t>(it - calls.begin()));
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
        const auto& edge = d[3];
        const std::vector<N>* earlier = nullptr;
        std::vector<N> specialized;
        if (!shape(edge, "residue") && !shape(edge, "direct")) {
            require(edge.tag == "specialize" && !edge.parts.empty(), "invalid scalar application");
            earlier = &dependency(edge.slot, edge.parts[0], "theorem").parts;
            require(earlier->size() == 4 && (*earlier)[0].parts.size() + 1 == edge.parts.size(),
                    "scalar application arity");
            for (const auto& premise : (*earlier)[1].parts)
                specialized.push_back(substitute(premise, edge));
        }
        auto types = d[0].parts;
        parameters = types.size();
        calls.clear();
        collect(d[2], types);
        for (const auto& premise : d[1].parts)
            collect(premise, types);
        for (const auto& premise : specialized)
            collect(premise, types);
        for (const auto& call : calls) {
            auto result = types.at(call.parts[0].slot).parts.back();
            types.push_back(std::move(result));
        }
        const auto scope = variables(types);
        auto goal = formula(d[2], scope);
        if (shape(edge, "residue")) {
            for (const auto& premise : d[1].parts)
                (void)formula(premise, scope);
            goal = residue(d[2], d[1], scope);
        } else if (earlier) {
            const auto& prior = *earlier;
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
        auto facts = congruence(scope);
        for (auto& fact : std::views::reverse(facts))
            goal = P::implication(std::move(fact), std::move(goal));
        return close(scope, std::move(goal));
    }
};
// The original sequent has already been checked in this exact scope.
// A slot stands for an arbitrary scalar value, never for a carrier label.
// Its source valuation is the value of the *whole* observed expression.
struct Observations {
    const Telescope& context;
    bool mixed;
    bool congruent_reads{};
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
    // Source calls observed outside a witness property, with their slots.
    std::vector<std::pair<N, std::size_t>> observed{};
    // The witness scope: the context followed by the domain of the index.
    Telescope extended{};
    std::map<std::string, std::size_t> dependents{};
    N dependent_types{"context"};
    std::vector<std::pair<N, std::size_t>> inner_calls{};
    std::vector<N> conditions{};
    std::size_t budget{kNodes * 4};
    bool rewriting{true};
    bool rewritten{};
    CongruentReads read_points{};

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
        if (n.tag == "call" && context.at(n.slot).tag == "fn")
            observed.emplace_back(n, result.slot);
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
        if (congruent_reads)
            read_congruences(n, result, read_points, context, facts, [&](const N& x) { return value(x); }, given.parts);
        return result;
    }

    static bool reads(const N& n) {
        return n.tag == "at" || n.tag == "transport" || std::ranges::any_of(n.parts, reads);
    }

    // SCHEMA-011, SCHEMA-068. TypedLawReplay.transport_checked preserves
    // the carrier and gives its exact destination length. Check the
    // source domain and ordered witness before exposing that subterm.
    // The destination is still evaluated in its original binder scope.
    static const N* transported_length(const N& n, const Telescope& scope) {
        if (!shape(n, "size", 1) || !shape(n.parts.front(), "transport", 3))
            return nullptr;
        const auto& transport = n.parts.front();
        const auto result = infer_type(transport, scope);
        require(shape(result, "sized", 2) && result.parts.back() == transport.parts[1],
                "mismatched transported length");
        return &transport.parts[1];
    }

    N value(const N& n) {
        if (const auto* length = transported_length(n, context))
            return value(*length);
        if (n.tag == "nat_lit" || n.tag == "int_lit")
            return n;
        if (n.tag == "toInt")
            return {"toInt", 0, {value(n.parts[0])}};
        if (n.tag == "decide")
            return {"decide", 0, {formula(n.parts[0], 0)}};
        if (n.tag == "add" || n.tag == "sub" || n.tag == "mul" || !model_domain(n.tag).empty())
            return {n.tag, 0, {value(n.parts[0]), value(n.parts[1])}};
        // SCHEMA-032. A scalar choice over total arms selects by its decided
        // guard. A choice with a collection read in an arm is one
        // observation: the read may be defined only under its own guard.
        if (rewriting && shape(n, "choice", 3) && scalar(infer_type(n, context)) && !reads(n.parts[1]) &&
            !reads(n.parts[2])) {
            rewritten = true;
            return {"choice", 0, {formula(n.parts[0], 0), value(n.parts[1]), value(n.parts[2])}};
        }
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
        if (const auto* length = transported_length(n, extended))
            return index_property(*length, finite);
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
        if (n.tag == "value" || n.tag == "call" || n.tag == "member" || n.tag == "invoke" || n.tag == "size" ||
            n.tag == "at" || n.tag == "fst" || n.tag == "snd" || n.tag == "choice")
            return dependent(n, finite);
        require(n.tag == "eq" || n.tag == "heq" || n.tag == "lt" || n.tag == "le" || n.tag == "and" || n.tag == "or" ||
                    n.tag == "imp" || n.tag == "iff" || n.tag == "holds" || n.tag == "decide" || n.tag == "toInt" ||
                    n.tag == "add" || n.tag == "sub" || n.tag == "mul" || !model_domain(n.tag).empty(),
                finite ? "expected scalar finite index property" : "expected scalar natural witness property");
        N out{n.tag == "heq" ? "eq" : n.tag};
        for (const auto& child : n.parts)
            out.parts.push_back(index_property(child, finite));
        return out;
    }

    // SPEC: SCHEMA-010, SCHEMA-026, SCHEMA-029. An observation that depends
    // on the index stands for an arbitrary value of its type under the
    // witness, constrained only by facts true of every value: its bound and
    // congruence with each earlier call of the same function. Proving the
    // property for all such values proves it for the actual one.
    N dependent(const N& n, bool finite) {
        charge(n);
        const auto identity = encode_schema(n);
        require(!identity.empty(), "invalid observation identity");
        if (const auto it = dependents.find(identity); it != dependents.end())
            return {"inner", it->second};
        const auto type = infer_type(n, extended);
        require(scalar(type),
                finite ? "expected scalar finite index property" : "expected scalar natural witness property");
        require(dependent_types.parts.size() < kSlots, "scalar observation limit");
        N result{"inner", dependent_types.parts.size()};
        dependents.emplace(identity, result.slot);
        dependent_types.parts.push_back(type);
        if (n.tag == "value") {
            const auto bound = infer_type(n.parts.front(), extended);
            if (bound.tag == "fin") {
                require(conditions.size() < kSlots, "finite observation limit");
                conditions.push_back({"lt", 0, {result, index_property(bound.parts.front(), finite)}});
            }
        }
        if (n.tag != "call" || extended.at(n.slot).tag != "fn")
            return result;
        const auto signature = extended[n.slot].parts;
        const auto congruent = [&](const N& prior, N same) {
            N equal{"top"};
            for (std::size_t j = 0; j < n.parts.size(); ++j) {
                const auto& a = n.parts[j];
                const auto& b = prior.parts.at(j);
                if (a == b)
                    continue;
                N pair;
                const auto& expected = signature.at(j);
                if (scalar(expected))
                    pair = {"eq", 0, {a, b}};
                else if (expected.tag == "fin")
                    pair = {"eq", 0, {N{"value", 0, {a}}, N{"value", 0, {b}}}};
                else
                    return;
                equal = equal.tag == "top" ? std::move(pair) : N{"and", 0, {std::move(equal), std::move(pair)}};
            }
            auto premise = index_property(equal, finite);
            require(conditions.size() < kSlots, "observation pair limit");
            conditions.push_back({"imp", 0, {std::move(premise), N{"eq", 0, {result, std::move(same)}}}});
        };
        // Observing an argument may record further calls: compare only
        // the calls recorded before this one, by value.
        const auto outer_count = observed.size();
        const auto inner_count = inner_calls.size();
        for (std::size_t c = 0; c < outer_count; ++c) {
            const auto prior = observed[c];
            if (prior.first.slot == n.slot && prior.first.parts.size() == n.parts.size())
                congruent(prior.first, N{"ref", prior.second + 1});
        }
        for (std::size_t c = 0; c < inner_count; ++c) {
            const auto prior = inner_calls[c];
            if (prior.first.slot == n.slot && prior.first.parts.size() == n.parts.size())
                congruent(prior.first, N{"inner", prior.second});
        }
        inner_calls.emplace_back(n, result.slot);
        return result;
    }

    P witness_goal(const N& body) {
        const auto& domain = body.parts[0];
        const bool finite = domain.tag == "fin";
        extended = context;
        extended.push_back(domain);
        const auto limit = finite ? value(domain.parts.front()) : N{"nat_lit"};
        auto property = index_property(body.parts[1], finite);
        const std::vector<SchemaClaim> empty;
        Concrete scalar_goal{empty};
        const auto outer = scalar_goal.variables(types.parts);
        const auto index = T::variable({0});
        // Slot zero is the witness, then the outer slots, then one fresh
        // universal per dependent observation, the last one innermost.
        const auto count = static_cast<std::uint32_t>(dependent_types.parts.size());
        Scope inner{{N{"natural"}, T::variable({count})}};
        for (const auto& entry : outer)
            inner.push_back({entry.type, k::shift(k::shift(entry.term, 1), count)});
        Scope fresh;
        for (std::uint32_t i = 0; i < count; ++i)
            fresh.push_back({dependent_types.parts[i], T::variable({count - 1 - i})});
        inner.insert(inner.end(), fresh.begin(), fresh.end());
        const auto renumber = [&](const auto& self, N& n) -> void {
            if (n.tag == "inner")
                n = {"ref", outer.size() + 1 + n.slot};
            for (auto& child : n.parts)
                self(self, child);
        };
        renumber(renumber, property);
        auto claim = scalar_goal.formula(property, inner);
        for (auto& condition : std::views::reverse(conditions)) {
            renumber(renumber, condition);
            claim = P::implication(scalar_goal.formula(condition, inner), std::move(claim));
        }
        claim = scalar_goal.close(fresh, std::move(claim));
        const auto low = Concrete::numeric(Op::LessEqual, Concrete::number(0), index);
        auto range = k::predicate(low, true);
        if (finite) {
            const auto upper = scalar_goal.value(limit, outer);
            require(upper.type.tag == "natural", "expected natural witness bound");
            const auto high = Concrete::numeric(Op::Less, index, k::shift(upper.term, 1));
            range = P::conjunction(std::move(range), k::predicate(high, true));
        }
        auto goal = P::exists(k::Type{k::kMathInteger}, P::conjunction(std::move(range), std::move(claim)));
        for (const auto& premise : std::views::reverse(given.parts))
            goal = P::implication(scalar_goal.formula(premise, outer), std::move(goal));
        return scalar_goal.close(outer, std::move(goal));
    }

    // SCHEMA-068. `sign` is negative where the sequent assumes the formula,
    // positive where it requires it, zero where it does both or decides it.
    // Elimination keeps a universal beside its instances; where it is only
    // assumed it is weakened to truth, which makes the sequent stronger.
    N formula(const N& n, int sign) {
        if (n.tag == "top" || n.tag == "bottom")
            return n;
        if (rewriting && sign < 0 && (n.tag == "all" || n.tag == "some")) {
            rewritten = true;
            return N{"top"};
        }
        if (n.tag == "contains")
            return {"holds", 0, {observe(n, N{"boolean"})}};
        if (n.tag == "holds")
            return {"holds", 0, {value(n.parts[0])}};
        if (n.tag == "imp" || n.tag == "iff" || n.tag == "and" || n.tag == "or") {
            const int left = n.tag == "iff" ? 0 : n.tag == "imp" ? -sign : sign;
            return {n.tag, 0, {formula(n.parts[0], left), formula(n.parts[1], n.tag == "iff" ? 0 : sign)}};
        }
        // The source implication assumes all original facts. Only a
        // consequence of those facts may become true here. Never model
        // an unknown proposition or abstract equality as a Boolean.
        if ((n.tag == "ref" || n.tag == "call" || n.tag == "invoke") && facts.predicate(n))
            return {"top"};
        if ((n.tag == "eq" || n.tag == "heq") && !scalar(infer_type(n.parts.front(), context))) {
            if (congruent_reads && sign > 0)
                return sufficient_equality(
                    n.parts[0], n.parts[1], context, facts, [&](const N& x) { return value(x); }, read_points);
            require(facts.path(n.parts[0], n.parts[1]).has_value(), "unproved non-scalar observation equality");
            return {"top"};
        }
        require(n.tag == "eq" || n.tag == "heq" || n.tag == "lt" || n.tag == "le",
                "expected a scalar proposition under observation");
        return {n.tag == "heq" ? "eq" : n.tag, 0, {value(n.parts[0]), value(n.parts[1])}};
    }
};
} // namespace

namespace {
kernel::Proposition observe_sequent(Observations& replay, const Telescope& guards, const Telescope& hypotheses,
                                    const SchemaNode& body) {
    for (const auto& domain : guards)
        replay.facts.collect(domain);
    for (const auto& premise : hypotheses)
        replay.facts.collect(premise);
    for (const auto& guard : guards) {
        auto condition = replay.formula(guard, -1);
        replay.given.parts.push_back(std::move(condition));
    }
    for (const auto& premise : hypotheses) {
        auto condition = replay.formula(premise, -1);
        replay.given.parts.push_back(std::move(condition));
    }
    if (shape(body, "some", 2) && (shape(body.parts.front(), "natural") || shape(body.parts.front(), "fin", 1)))
        return replay.witness_goal(body);
    auto goal = replay.formula(body, 1);
    const std::vector<SchemaClaim> empty;
    return Concrete{empty}.theorem(
        {"theorem", 0, {std::move(replay.types), std::move(replay.given), std::move(goal), N{"direct"}}});
}
} // namespace

// SCHEMA-068. The reading with choices in place and assumed quantifiers
// weakened applies within the bounds; past them the sequent is read with
// each choice and quantifier as before, opaque or refused.
kernel::Proposition observed_goal(const Telescope& context, const Telescope& guards, const Telescope& hypotheses,
                                  const SchemaNode& body, bool mixed, bool congruent) {
    Observations replay{context, mixed, congruent};
    try {
        return observe_sequent(replay, guards, hypotheses, body);
    } catch (const Invalid&) {
        if (!replay.rewritten)
            throw;
    }
    Observations plain{context, mixed, congruent};
    plain.rewriting = false;
    return observe_sequent(plain, guards, hypotheses, body);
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
