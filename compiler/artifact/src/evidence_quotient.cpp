// SPEC: SCHEMA-086, SCHEMA-087, SCHEMA-088 (RFC 0064). Quotients of typed
// Law units read as their carriers: equality at a quotient is its relation,
// a lift is a definition over representatives, and nothing else observes a
// representative. No class is ever chosen and no fact is assumed: the
// equivalence and independence Laws are earlier claims the kernel checked.
#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_types.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <set>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

bool contains(const N& n, std::string_view tag) {
    if (n.tag == tag)
        return true;
    for (const auto& child : n.parts)
        if (contains(child, tag))
            return true;
    return false;
}

N reference(std::size_t slot) {
    return {"ref", slot};
}

constexpr const char* kQuotientObserved =
    "a value of a quotient is observed only by its lifts and by equality (SCHEMA-086)";

// Whether `n` is, or calls, a binder of a quotient type.
bool quotient_binder(const N& n, const Telescope& types) {
    return (n.tag == "ref" || n.tag == "call") && n.slot < types.size() && types[n.slot].tag == "quot";
}

bool names_quotient_value(const N& n, const Telescope& types) {
    return quotient_binder(n, types) ||
           std::ranges::any_of(n.parts, [&](const N& part) { return names_quotient_value(part, types); });
}

bool proven(const N& expected, const std::vector<SchemaClaim>& prefix) {
    for (const auto& claim : prefix) {
        const auto& s = claim.statement;
        if (s.tag == "law" && s.parts.size() >= 3 && s.parts[0] == expected.parts[0] &&
            s.parts[1] == expected.parts[1] && s.parts[2] == expected.parts[2])
            return true;
    }
    return false;
}
} // namespace

bool mentions_quotient(const SchemaNode& n) {
    return contains(n, "quot") || contains(n, "quotient_eq");
}

SchemaNode pair_type(const SchemaNode& pair, const Telescope& context) {
    require(shape(pair, "pair", 2), "malformed pair");
    auto first = infer_type(pair.parts[0], context);
    auto second = infer_type(pair.parts[1], context);
    require(ordinary(first) && ordinary(second), "invalid pair component");
    N result{"sigma", 0, {std::move(first), std::move(second)}};
    check_type(result, context, true);
    return result;
}

// QR1. One carrier, checked as a binder type, and a relation over two of its
// values. The relation is kept as a two-parameter definition to instantiate.
void TypedDefinitions::read_quotient(SchemaNode& d) {
    if (!d.parts[1].parts.empty())
        throw Invalid{"a quotient declaration binds only its two carrier values (SCHEMA-086)"};
    if (mentions_quotient(d.parts[2]) || mentions_quotient(d.parts[3]))
        throw Invalid{kQuotientPlaces};
    const auto& c = d.parts[2];
    check_type(c, {}, true);
    if (!ordinary(c) && c.tag != "sigma" && c.tag != "subtype" && c.tag != "fn")
        throw Invalid{"a quotient carrier is a value type (SCHEMA-086)"};
    Telescope context{c, c};
    expand(d.parts[3], context);
    check_proposition(d.parts[3], context);
    charge(d.parts[3], 0);
    quotients_.emplace(checked_.size(), c);
    checked_.push_back(N{"definition", 0, {d.parts[0], N{"context", 0, {c, c}}, N{"prop"}, std::move(d.parts[3])}});
}

SchemaNode TypedDefinitions::carrier(const SchemaNode& type) {
    if (type.tag != "quot" || !type.parts.empty() || !quotients_.contains(type.slot))
        throw Invalid{"expected an earlier quotient (SCHEMA-086)"};
    used_.insert(type.slot);
    return quotients_.at(type.slot);
}

std::optional<std::size_t> TypedDefinitions::quotient_of(const SchemaNode& term, const Telescope& types) const {
    if (term.tag == "ref" && term.parts.empty() && term.slot < types.size() && types[term.slot].tag == "quot")
        return types[term.slot].slot;
    if (term.tag == "use" && declared_.contains(term.slot)) {
        const auto& result = declared_.at(term.slot).parts[2];
        if (result.tag == "quot")
            return result.slot;
    }
    if (shape(term, "choice", 3)) {
        const auto yes = quotient_of(term.parts[1], types);
        if (yes != quotient_of(term.parts[2], types))
            throw Invalid{"the arms of a choice have different types"};
        return yes;
    }
    return std::nullopt;
}

SchemaNode TypedDefinitions::relation(std::size_t quotient, const SchemaNode& a, const SchemaNode& b,
                                      const Telescope& context) {
    auto related = apply_definition(checked_.at(quotient), N{"use", quotient, {a, b}}, context);
    charge(related, 0);
    expand(related, context);
    return related;
}

// QR5, QR6. The type of a binder names no representative, and the binder of
// a quotient takes its carrier.
void TypedDefinitions::bind(SchemaNode& type, Telescope& types) {
    if (names_quotient_value(type, types))
        throw Invalid{"the type of a binder names no value of a quotient (SCHEMA-086)"};
    types.push_back(type);
    if (type.tag == "quot")
        type = carrier(type);
}

// QR5, QR6. Each quantified quotient variable takes its carrier, each
// equality at a quotient is marked for its relation, and a quotient value
// appears only as an operand of that equality, as an argument of a lift at
// a parameter of its quotient, or as an arm of a choice that is itself one.
void TypedDefinitions::mark(SchemaNode& n, Telescope& types, std::set<std::size_t>& lifts) {
    // Any other place observes the value that stands there.
    const auto observe = [&](SchemaNode& part) {
        if (quotient_of(part, types))
            throw Invalid{kQuotientObserved};
        mark(part, types, lifts);
    };
    if ((n.tag == "all" || n.tag == "some") && !n.slot && n.parts.size() == 2) {
        bind(n.parts[0], types);
        mark(n.parts[1], types, lifts);
        types.pop_back();
        return;
    }
    if (n.tag == "lambda" && !n.slot && n.parts.size() == 2) {
        const auto outer = types.size();
        // A copy: a parameter of a quotient type stays one, and is refused.
        for (auto parameter : n.parts[0].parts)
            bind(parameter, types);
        observe(n.parts[1]);
        types.resize(outer);
        return;
    }
    if (n.tag == "match" && !n.slot && !n.parts.empty()) {
        observe(n.parts[0]);
        for (std::size_t i = 1; i < n.parts.size(); ++i) {
            auto& arm = n.parts[i];
            const bool field = arm.tag == "step";
            if (field)
                types.push_back(N{"field"});
            if (!arm.parts.empty())
                observe(arm.parts.back());
            if (field)
                types.pop_back();
        }
        return;
    }
    if (n.tag == "call" && quotient_binder(n, types))
        throw Invalid{kQuotientObserved};
    if ((n.tag == "eq" || n.tag == "heq") && !n.slot && n.parts.size() == 2) {
        const auto left = quotient_of(n.parts[0], types);
        const auto right = quotient_of(n.parts[1], types);
        for (auto& operand : n.parts)
            mark(operand, types, lifts);
        if (!left && !right)
            return;
        if (n.tag != "eq" || left != right)
            throw Invalid{"an equality at a quotient compares two values of that quotient (SCHEMA-086)"};
        n.tag = "quotient_eq";
        n.slot = *left;
        used_.insert(*left);
        return;
    }
    const N* lift = n.tag == "use" && declared_.contains(n.slot) ? &declared_.at(n.slot) : nullptr;
    for (std::size_t i = 0; i < n.parts.size(); ++i) {
        auto& child = n.parts[i];
        if (const auto quotient = quotient_of(child, types)) {
            const bool admitted =
                (lift && i < lift->parts[1].parts.size() && lift->parts[1].parts[i] == N{"quot", *quotient}) ||
                (n.tag == "choice" && n.parts.size() == 3 && i > 0);
            if (!admitted)
                throw Invalid{kQuotientObserved};
        }
        mark(child, types, lifts);
    }
    if (lift)
        lifts.insert(n.slot);
}

// A statement as a Law states it after QR6, for comparison with a claim.
SchemaNode TypedDefinitions::opened(const SchemaNode& statement) {
    auto law = statement;
    Telescope types, context;
    for (auto& binder : law.parts[0].parts) {
        bind(binder, types);
        context.push_back(binder);
    }
    std::set<std::size_t> ignored;
    for (auto& premise : law.parts[1].parts) {
        mark(premise, types, ignored);
        expand(premise, context);
    }
    mark(law.parts[2], types, ignored);
    expand(law.parts[2], context);
    return law;
}

// QR4. The lift respects the relation of each quotient parameter, one at a
// time: an earlier claim states it, or this Law is that statement itself.
void TypedDefinitions::require_claims(std::size_t lift, const SchemaNode& law, const std::vector<SchemaClaim>& prefix) {
    const auto& declaration = declared_.at(lift);
    const auto& formals = declaration.parts[1].parts;
    const auto count = formals.size();
    std::vector<N> statements;
    for (std::size_t j = 0; j < count; ++j) {
        if (formals[j].tag != "quot")
            continue;
        N context{"context", 0, formals};
        context.parts.push_back(formals[j]);
        N left{"use", lift}, right{"use", lift};
        for (std::size_t i = 0; i < count; ++i) {
            left.parts.push_back(reference(i));
            right.parts.push_back(reference(i == j ? count : i));
        }
        const bool proposition = declaration.parts[2].tag == "prop";
        N statement{"law",
                    0,
                    {std::move(context), N{"given", 0, {N{"eq", 0, {reference(j), reference(count)}}}},
                     N{proposition ? "iff" : "eq", 0, {std::move(left), std::move(right)}}}};
        if (statement == law)
            return;
        statements.push_back(std::move(statement));
    }
    for (const auto& statement : statements)
        if (!proven(opened(statement), prefix))
            throw Invalid{"a lift over a quotient is used before a proven Law states that it respects the relation "
                          "of each quotient parameter (SCHEMA-087)"};
}

void TypedDefinitions::open(SchemaNode& law, const std::vector<SchemaClaim>& prefix,
                            const std::set<std::size_t>& computed) {
    if (law.parts.size() < 4)
        return;
    for (const auto& part : law.parts)
        if (contains(part, "quotient_eq"))
            throw Invalid{"unknown typed node"};
    if (quotients_.empty())
        return;
    const N written{"law", 0, {law.parts[0], law.parts[1], law.parts[2]}};
    Telescope types;
    for (auto& binder : law.parts[0].parts)
        bind(binder, types);
    std::set<std::size_t> lifts;
    auto& premises = law.parts[1].parts;
    for (std::size_t i = 0; i < premises.size(); ++i)
        if (!computed.contains(i))
            mark(premises[i], types, lifts);
    if (!computed.contains(premises.size()))
        mark(law.parts[2], types, lifts);
    for (std::size_t i = 0; i < 4; ++i)
        if (contains(law.parts[i], "quot"))
            throw Invalid{kQuotientPlaces};
    // QR2. Every quotient of the definitions block, each of which this Law
    // reaches, has a relation that earlier claims prove reflexive,
    // symmetric and transitive.
    for (const auto& [quotient, c] : quotients_) {
        const Telescope one{c}, two{c, c}, three{c, c, c};
        const auto r = [&](std::size_t a, std::size_t b, const Telescope& context) {
            return relation(quotient, reference(a), reference(b), context);
        };
        const N reflexive{"law", 0, {N{"context", 0, one}, N{"given"}, r(0, 0, one)}};
        const N symmetric{"law", 0, {N{"context", 0, two}, N{"given", 0, {r(0, 1, two)}}, r(1, 0, two)}};
        const N transitive{
            "law", 0, {N{"context", 0, three}, N{"given", 0, {r(0, 1, three), r(1, 2, three)}}, r(0, 2, three)}};
        if (!proven(reflexive, prefix) || !proven(symmetric, prefix) || !proven(transitive, prefix))
            throw Invalid{"a quotient is used before proven Laws state that its relation is reflexive, symmetric and "
                          "transitive (SCHEMA-086)"};
    }
    for (const auto lift : lifts)
        if (std::ranges::any_of(declared_.at(lift).parts[1].parts, [](const N& t) { return t.tag == "quot"; }))
            require_claims(lift, written, prefix);
}
} // namespace cppl::artifact::detail
