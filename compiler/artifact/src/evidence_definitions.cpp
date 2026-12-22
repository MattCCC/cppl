// SPEC: SCHEMA-006, SCHEMA-018, SCHEMA-022, SCHEMA-028, SCHEMA-032.
#include "evidence_definitions.hpp"

#include "cppl/artifact/evidence.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"

#include <cstddef>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
SchemaNode application_type(const SchemaNode& term, const SchemaNode& type, std::size_t offset,
                            const Telescope& context) {
    if (type.tag != "fn" || term.parts.size() <= offset || type.parts.size() != term.parts.size() - offset + 1)
        throw Invalid{"function application arity mismatch"};
    for (std::size_t i = offset; i < term.parts.size(); ++i)
        if (infer_type(term.parts[i], context) != type.parts[i - offset])
            throw Invalid{"argument has a different type"};
    return type.parts.back();
}

namespace {
using N = SchemaNode;

bool scalar(const N& type) {
    return type.tag == "natural" || type.tag == "integer" || type.tag == "boolean";
}

// SCHEMA-076. A guard supplies each of its conjuncts, left to right, up to
// kDepth guards in scope; the encoder keeps exactly the same ones.
void conjuncts(const N& guard, std::vector<const N*>& out) {
    if (guard.tag == "and" && !guard.slot && guard.parts.size() == 2) {
        conjuncts(guard.parts[0], out);
        conjuncts(guard.parts[1], out);
    } else if (out.size() < kDepth)
        out.push_back(&guard);
}

bool decidable(const N& n, const Telescope& context, bool membership) {
    if (n.tag == "top" || n.tag == "bottom" || n.tag == "lt" || n.tag == "le" || n.tag == "holds")
        return true;
    if (n.tag == "eq" || n.tag == "heq")
        return scalar(infer_type(n.parts.front(), context));
    if (n.tag == "contains")
        return membership;
    if (n.tag == "and" || n.tag == "or" || n.tag == "imp" || n.tag == "iff")
        return decidable(n.parts.front(), context, membership) && decidable(n.parts.back(), context, membership);
    return false;
}

} // namespace

bool ordinary(const SchemaNode& t) {
    return scalar(t) || t.tag == "rigid" || t.tag == "fiber" || t.tag == "seq" || t.tag == "set" || t.tag == "map" ||
           t.tag == "sized" || t.tag == "data" || t.tag == "fin";
}

bool finite_bound(const SchemaNode& condition, const Telescope& context) {
    if (condition.tag != "lt" || condition.parts[0].tag != "value" || condition.parts[0].parts[0].tag == "ref")
        return false;
    const auto type = infer_type(condition.parts[0].parts[0], context);
    return type.tag == "fin" && type.parts.front() == condition.parts[1];
}

void Witnesses::charge(const SchemaNode& n, std::size_t depth) {
    if (!remaining || depth > kDepth)
        throw Invalid{"witness expansion limit"};
    --remaining;
    for (const auto& child : n.parts)
        charge(child, depth + 1);
}

void Witnesses::resolve(SchemaNode& n, std::size_t depth) {
    if (n.tag == "branch") {
        if (n.slot || n.parts.size() != 3 || path.size() >= kDepth)
            throw Invalid{"malformed branch"};
        resolve(n.parts[0], depth + 1);
        charge(n.parts[0], depth + 1);
        path.push_back(n.parts[0]);
        resolve(n.parts[1], depth + 1);
        path.back() = N{"imp", 0, {n.parts[0], N{"bottom"}}};
        resolve(n.parts[2], depth + 1);
        path.pop_back();
        n.tag = "choice";
        return;
    }
    // SCHEMA-076. The second operand of an implication, a conjunction or a
    // disjunction matters only where its guard holds, and so does each arm
    // of a choice. The guard only widens where a read is well defined.
    // RFC 0068. The guard of `within` guards the body of a collection term
    // exactly as the antecedent of an implication guards its consequent.
    const bool binary = n.tag == "imp" || n.tag == "and" || n.tag == "or" || n.tag == "within";
    const bool guarding = !n.slot && ((n.parts.size() == 2 && binary) || (n.parts.size() == 3 && n.tag == "choice"));
    if (guarding) {
        resolve(n.parts[0], depth + 1);
        const auto& first = n.parts[0];
        const bool negation =
            first.tag == "imp" && !first.slot && first.parts.size() == 2 && first.parts[1] == N{"bottom"};
        const N negated = negation ? first.parts[0] : N{"imp", 0, {first, N{"bottom"}}};
        const auto outer = guards.size();
        const auto enter = [&](const N& guard) {
            guards.resize(outer);
            conjuncts(guard, guards);
        };
        enter(n.tag == "or" ? negated : first);
        resolve(n.parts[1], depth + 1);
        if (n.tag == "choice") {
            enter(negated);
            resolve(n.parts[2], depth + 1);
        }
        guards.resize(outer);
        return;
    }
    for (auto& child : n.parts)
        resolve(child, depth + 1);
    if (n.tag != "at" && n.tag != "transport")
        return;
    if (n.parts.size() != 3 || !n.parts[2].parts.empty())
        throw Invalid{"missing lexical witness"};
    auto& witness = n.parts[2];
    const auto index = witness.slot;
    const auto find = [&]() -> const N& {
        if (witness.tag == "case_witness" && index < path.size())
            return path[index];
        if (witness.tag == "witness" && index < kDepth && known.contains(index))
            return known.at(index);
        if (witness.tag == "guard_witness" && index < guards.size())
            return *guards[index];
        throw Invalid{"missing lexical witness"};
    };
    const auto& condition = find();
    charge(condition, depth + 1);
    witness = condition;
}

SchemaNode decision_type(const SchemaNode& condition, const Telescope& context) {
    if (infer_type(condition, context).tag != "prop" || !decidable(condition, context, false))
        throw Invalid{"unsupported decision"};
    return {"boolean"};
}

SchemaNode choice_type(const SchemaNode& choice, const Telescope& context) {
    const auto& parts = choice.parts;
    if (infer_type(parts[0], context).tag != "prop" || !decidable(parts[0], context, true))
        throw Invalid{"expected a decidable guard"};
    const auto result = infer_type(parts[1], context);
    if (!ordinary(result) || result != infer_type(parts[2], context))
        throw Invalid{"different choice arm types"};
    return result;
}

void TypedDefinitions::charge(const SchemaNode& n, std::size_t depth) {
    if (!budget_ || depth > 32)
        throw Invalid{"definition expansion limit"};
    --budget_;
    for (const auto& child : n.parts)
        charge(child, depth + 1);
}

// Check every helper before making it available, even when a caller
// later discards the result. Edges address a strictly earlier definition.
void TypedDefinitions::read(SchemaNode& declarations) {
    if (declarations.tag != "definitions" || declarations.slot || declarations.parts.empty())
        throw Invalid{"invalid typed definitions"};
    std::set<std::string> names;
    for (auto& d : declarations.parts) {
        if ((d.tag != "definition" && d.tag != "quotient") || d.slot || d.parts.size() != 4 ||
            !d.parts[0].tag.starts_with("name_") || d.parts[0].tag.size() == 5 || d.parts[0].slot ||
            !d.parts[0].parts.empty() || !names.insert(d.parts[0].tag).second || d.parts[1].tag != "context" ||
            d.parts[1].slot)
            throw Invalid{"invalid definition identity"};
        if (d.tag == "quotient") {
            read_quotient(d);
            continue;
        }
        // SCHEMA-087. A definition over a quotient sees the carrier of each
        // quotient parameter and of a quotient result: the representative.
        auto declared = d;
        bool lift = false, fixed_seen = false;
        Telescope context;
        bool seen_value = false;
        for (auto& formal : d.parts[1].parts) {
            if (formal.tag == "quot") {
                formal = carrier(formal);
                lift = true;
            } else
                check_type(formal, context, true);
            const bool fixed = formal.tag == "sort" || formal.tag == "level" || formal.tag == "family" ||
                               formal.tag == "dict" || formal.tag == "prop";
            if (fixed && seen_value && formal.tag != "sort")
                throw Invalid{"static binder after definition value"};
            fixed_seen |= fixed;
            seen_value |= !fixed && formal.tag != "fn" && formal.tag != "pi";
            context.push_back(formal);
        }
        if (lift && fixed_seen)
            throw Invalid{"a definition over a quotient binds values only (SCHEMA-087)"};
        const bool closed = d.parts[2].tag == "quot";
        if (closed)
            d.parts[2] = carrier(d.parts[2]);
        if (mentions_quotient(d))
            throw Invalid{"a quotient type is admitted only as the type of a Law, lift or quantified parameter and "
                          "of a definition result (SCHEMA-086)"};
        // SCHEMA-088. A definition may return a constructed pair.
        check_type(d.parts[2], context, d.parts[2].tag == "sigma");
        expand(d.parts[3], context);
        if (infer_type(d.parts[3], context) != d.parts[2])
            throw Invalid{"definition result type mismatch"};
        charge(d.parts[3], 0);
        if (lift || closed)
            declared_.emplace(checked_.size(), std::move(declared));
        checked_.push_back(std::move(d));
    }
}

void TypedDefinitions::expand(SchemaNode& n, const Telescope& context) {
    if (n.tag == "match")
        return eliminate(n, context);
    if (checked_.empty() && n.tag != "use" && n.tag != "choice" && n.parts.empty())
        return;
    if (!n.slot && n.parts.size() == 2 && (n.tag == "all" || n.tag == "some" || n.tag == "lambda")) {
        auto inner = context;
        const auto bind = [&](const N& t) {
            if (inner.size() >= kSlots)
                throw Invalid{"definition binder limit"};
            check_type(t, inner, false);
            inner.push_back(t);
        };
        if (n.tag == "lambda") {
            for (const auto& param : n.parts[0].parts)
                bind(param);
        } else
            bind(n.parts[0]);
        expand(n.parts[1], inner);
        return;
    }
    if (multiplicity(n, context))
        return;
    for (auto& part : n.parts)
        expand(part, context);
    if (n.tag == "contains")
        decision(n, context, false);
    if ((n.tag == "choice" || n.tag == "decide") && !n.parts.empty())
        decision(n.parts[0], context, true);
    if (n.tag == "decide" && !n.slot && n.parts.size() == 1 && n.parts[0].tag == "holds") {
        (void)decision_type(n.parts[0], context);
        auto actual = std::move(n.parts[0].parts[0]);
        n = std::move(actual);
    }
    // SCHEMA-088. A component of a constructed pair is the part it was
    // built from, once the pair itself is well typed.
    if ((n.tag == "fst" || n.tag == "snd") && !n.slot && n.parts.size() == 1 && n.parts[0].tag == "pair") {
        (void)pair_type(n.parts[0], context);
        auto component = std::move(n.parts[0].parts[n.tag == "fst" ? 0 : 1]);
        n = std::move(component);
    }
    // SCHEMA-086. Equality at a quotient, marked by `open`, is its relation
    // at the expanded operands.
    if (n.tag == "quotient_eq") {
        if (n.parts.size() != 2 || !quotients_.contains(n.slot))
            throw Invalid{"unknown typed node"};
        n = relation(n.slot, n.parts[0], n.parts[1], context);
    }
    if (n.tag == "use") {
        if (quotients_.contains(n.slot))
            throw Invalid{"a quotient is a type, not a definition (SCHEMA-086)"};
        if (n.slot >= checked_.size())
            throw Invalid{"missing or recursive definition"};
        used_.insert(n.slot);
        n = apply_definition(checked_[n.slot], n, context);
        charge(n, 0);
        expand(n, context);
    }
    if (n.tag == "choice" && !n.slot && n.parts.size() == 3) {
        (void)choice_type(n, context);
        if (n.parts[0].tag == "top" || n.parts[0].tag == "bottom" || n.parts[1] == n.parts[2]) {
            auto result = std::move(n.parts[n.parts[0].tag == "top" ? 1 : 2]);
            n = std::move(result);
        }
    }
    // RFC 0068. A collection term and each observation of one compute here,
    // after the node's parts: the one hook of COLLTERM-004 to COLLTERM-012.
    collection_terms(n, context);
}

void TypedDefinitions::finish() const {
    if (checked_.size() != used_.size())
        throw Invalid{"unused typed definition"};
}
} // namespace cppl::artifact::detail
