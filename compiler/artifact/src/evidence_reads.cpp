// SPEC: SCHEMA-029, SCHEMA-085, SCHEMA-094, CXXTYPE-016.
// Equalities of reads and calls in the scalar observation reading. A read
// is a total function of its collection and its index once its witness
// exists, and its value does not depend on that witness; a function
// parameter is a total function of its arguments. Model: TypedLawReplay.v,
// section ReadCongruence.
#include "evidence_reads.hpp"

#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_reader.hpp"
#include "evidence_schema_types.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;
using Pairs = std::vector<std::pair<N, N>>;

bool scalar_type(const N& type) {
    return (type.tag == "integer" || type.tag == "boolean" || type.tag == "natural") && !type.slot &&
           type.parts.empty();
}

std::size_t nodes(const N& n) {
    std::size_t count = 1;
    for (const auto& part : n.parts)
        count += nodes(part);
    return count;
}

// The operand pairs whose equality makes `a` and `b` equal by congruence
// of one operation. Reads of collections that the facts equate compare
// their indices; calls of one function parameter compare each argument.
std::optional<Pairs> congruent_operands(const N& a, const N& b, const Telescope& context, Relations& facts) {
    Pairs pairs;
    if (shape(a, "at", 3) && shape(b, "at", 3)) {
        if (!facts.path(a.parts[0], b.parts[0]))
            return std::nullopt;
        if (a.parts[1] != b.parts[1])
            pairs.emplace_back(a.parts[1], b.parts[1]);
        return pairs;
    }
    if (a.tag != "call" || b.tag != "call" || a.slot != b.slot || a.parts.size() != b.parts.size() ||
        a.slot >= context.size() || context[a.slot].tag != "fn")
        return std::nullopt;
    for (std::size_t i = 0; i < a.parts.size(); ++i)
        if (a.parts[i] != b.parts[i])
            pairs.emplace_back(a.parts[i], b.parts[i]);
    return pairs;
}

N conjoin(N left, N right) {
    if (left.tag == "top" || right.tag == "bottom")
        return right;
    if (left.tag == "bottom")
        return left;
    return {"and", 0, {std::move(left), std::move(right)}};
}

// Instances of a universal equation in force are tried at most this deep.
constexpr std::size_t kRewrites = 4;

// The search for one sufficient condition. Each term that it compares,
// matches or builds is charged by its nodes to the bound of the sequent.
struct Search {
    const Telescope& context;
    Relations& facts;
    const ScalarValue& value;
    CongruentReads& state;

    void charge(std::size_t work) {
        require(state.steps >= work, "congruent equality search limit");
        state.steps -= work;
    }

    // Binds the first `count` binder slots past the context in `pattern` so
    // that it is `term`. Every other node must be the same.
    bool match(const N& pattern, const N& term, std::size_t count, std::vector<N>& bound) {
        charge(1);
        const auto first = context.size();
        if (pattern.tag == "ref" && pattern.parts.empty() && pattern.slot >= first && pattern.slot < first + count) {
            charge(nodes(term));
            auto& slot = bound[pattern.slot - first];
            if (slot.tag.empty())
                slot = term;
            return slot == term;
        }
        if (pattern.tag != term.tag || pattern.slot != term.slot || pattern.parts.size() != term.parts.size())
            return false;
        for (std::size_t i = 0; i < pattern.parts.size(); ++i)
            if (!match(pattern.parts[i], term.parts[i], count, bound))
                return false;
        return true;
    }

    // SCHEMA-091. The other side of the instance of `universal`, the
    // equation `equation` under `count` binders, whose side `side` is
    // `term`. The binders take the terms that the match binds, each of its
    // binder's type, and the instance is computed as the `instance` edge
    // computes it and compared with `term` again: a term that the match
    // took from under a binder of `term` does not type in the context, or
    // reads another variable there, and gives no instance.
    std::optional<N> instance(const N& universal, const N& equation, std::size_t count, std::size_t side,
                              const N& term) {
        const auto c = context.size();
        std::vector<N> bound(count);
        if (!match(equation.parts[side], term, count, bound) ||
            std::ranges::any_of(bound, [](const N& t) { return t.tag.empty(); }))
            return std::nullopt;
        charge(nodes(universal));
        auto fact = universal;
        for (const auto& actual : bound) {
            N next;
            try {
                if (infer_type(actual, context) != fact.parts[0])
                    return std::nullopt;
                next = rebase(fact.parts[1], c, c, &actual);
            } catch (const Invalid&) {
                return std::nullopt;
            }
            charge(nodes(next));
            fact = std::move(next);
        }
        if (fact.parts[side] != term)
            return std::nullopt;
        return std::move(fact.parts[1 - side]);
    }

    // The other side of each universal equation in force whose one side is
    // `term` at terms of its binders' types.
    std::vector<N> equal_instances(const N& term) {
        std::vector<N> found;
        for (const auto* universal : facts.universals()) {
            std::size_t count = 0;
            const N* body = universal;
            while (shape(*body, "all", 2)) {
                ++count;
                body = &body->parts[1];
            }
            if (!count || (body->tag != "eq" && body->tag != "heq") || body->parts.size() != 2)
                continue;
            for (std::size_t side = 0; side < 2; ++side)
                if (auto other = instance(*universal, *body, count, side, term))
                    found.push_back(std::move(*other));
        }
        return found;
    }

    N sufficient(const N& a, const N& b, std::size_t rewrites) {
        charge(nodes(a) + nodes(b));
        if (facts.path(a, b))
            return N{"top"};
        if (const auto pairs = congruent_operands(a, b, context, facts)) {
            N condition{"top"};
            for (const auto& [x, y] : *pairs) {
                auto part = scalar_type(infer_type(x, context)) ? N{"eq", 0, {value(x), value(y)}}
                                                                : sufficient(x, y, rewrites);
                condition = conjoin(std::move(condition), std::move(part));
            }
            if (condition.tag != "bottom")
                return condition;
        }
        if (rewrites)
            for (const auto& [from, to] : {std::pair{&a, &b}, std::pair{&b, &a}})
                for (const auto& other : equal_instances(*from)) {
                    auto condition = sufficient(other, *to, rewrites - 1);
                    if (condition.tag != "bottom")
                        return condition;
                }
        return N{"bottom"};
    }
};
} // namespace

SchemaNode sufficient_equality(const SchemaNode& a, const SchemaNode& b, const Telescope& context, Relations& facts,
                               const ScalarValue& value, CongruentReads& state) {
    return Search{context, facts, value, state}.sufficient(a, b, kRewrites);
}

void read_congruences(const SchemaNode& read, const SchemaNode& result, CongruentReads& state,
                      const Telescope& context, Relations& facts, const ScalarValue& value,
                      std::vector<SchemaNode>& given) {
    if (!shape(read, "at", 3))
        return;
    const auto earlier = state.observed.size();
    for (std::size_t c = 0; c < earlier; ++c) {
        // Observing an index may record further reads: compare by value.
        const auto prior = state.observed[c];
        const auto pairs = congruent_operands(prior.first, read, context, facts);
        if (!pairs || (!pairs->empty() && !scalar_type(infer_type(pairs->front().first, context))))
            continue;
        N equal = pairs->empty() ? N{"top"}
                                 : N{"eq", 0, {value(pairs->front().first), value(pairs->front().second)}};
        require(given.size() < kSlots, "observation pair limit");
        given.push_back({"imp", 0, {std::move(equal), N{"eq", 0, {prior.second, result}}}});
    }
    state.observed.emplace_back(read, result);
}
} // namespace cppl::artifact::detail
