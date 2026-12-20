// SPEC: FORALL-001, EXISTS-001, SCHEMA-025, SCHEMA-026, SCHEMA-066.
// Only introduction on the right and elimination on the left may extend
// the common telescope. Every other binder stays inside its own expression.
#include "evidence_quantifiers.hpp"

#include "cppl/artifact/evidence.hpp"

#include <cstddef>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

struct Instances {
    const std::vector<N>& context;
    std::size_t fuel{kNodes * 4};

    // Keep the universal itself alongside consequences of elimination.
    // Keep an existential alongside sufficient introduction obligations.
    // Nothing here asserts that the context enumerates a whole domain.
    N expand(const N& n, bool positive) {
        if (!fuel)
            throw Invalid{"quantified reduction limit"};
        --fuel;
        if (n.tag == "imp" || n.tag == "and" || n.tag == "or") {
            auto left = expand(n.parts.front(), n.tag == "imp" ? !positive : positive);
            return {n.tag, 0, {std::move(left), expand(n.parts.back(), positive)}};
        }
        if (n.tag != (positive ? "some" : "all"))
            return n;
        std::vector<N> choices{n};
        const auto add = [&](const N& actual) {
            const auto body = rebase(n.parts[1], context.size(), context.size(), &actual);
            choices.push_back(expand(body, positive));
        };
        for (std::size_t i = 0; i < context.size(); ++i)
            if (context[i] == n.parts[0])
                add({"ref", i});
        if (n.parts[0].tag == "natural" || n.parts[0].tag == "integer")
            add({n.parts[0].tag == "natural" ? "nat_lit" : "int_lit"});
        while (choices.size() > 1) {
            std::vector<N> next;
            for (std::size_t i = 0; i < choices.size(); i += 2) {
                if (i + 1 == choices.size()) {
                    next.push_back(std::move(choices[i]));
                    continue;
                }
                N pair{positive ? "or" : "and"};
                pair.parts.push_back(std::move(choices[i]));
                pair.parts.push_back(std::move(choices[i + 1]));
                next.push_back(std::move(pair));
            }
            choices = std::move(next);
        }
        return std::move(choices.front());
    }
};

void introduce(N& n, std::vector<N>& context) {
    if (context.size() >= kSlots)
        throw Invalid{"quantified context limit"};
    context.push_back(std::move(n.parts[0]));
    auto body = std::move(n.parts[1]);
    n = std::move(body);
}

void weaken(N& n, std::size_t before, std::size_t after) {
    if (before != after)
        n = rebase(n, before, after);
}
} // namespace

void quantify(std::vector<SchemaNode>& context, std::vector<SchemaNode>& premises, SchemaNode& goal) {
    std::vector<std::size_t> scopes(premises.size(), context.size());
    while (goal.tag == "all" || goal.tag == "imp") {
        if (goal.tag == "all") {
            introduce(goal, context);
        } else {
            scopes.push_back(context.size());
            premises.push_back(std::move(goal.parts[0]));
            auto body = std::move(goal.parts[1]);
            goal = std::move(body);
        }
    }
    const auto goal_scope = context.size();
    for (std::size_t i = 0; i < premises.size(); ++i) {
        auto& p = premises[i];
        if (p.tag == "some") {
            weaken(p, scopes[i], context.size());
            do {
                introduce(p, context);
            } while (p.tag == "some");
            scopes[i] = context.size();
        }
    }
    // A witness is fresh even when the goal already binds a variable of
    // the same type. Relocate all inner binders before comparing atoms.
    weaken(goal, goal_scope, context.size());
    Instances instances{context};
    goal = instances.expand(goal, true);
    for (std::size_t i = 0; i < premises.size(); ++i) {
        weaken(premises[i], scopes[i], context.size());
        premises[i] = instances.expand(premises[i], false);
    }
}
} // namespace cppl::artifact::detail
