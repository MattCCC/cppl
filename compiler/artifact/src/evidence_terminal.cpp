// SPEC: SCHEMA-089, SCHEMA-091.
// The two terminal edges that the reader closes itself, as it closes
// `assumption`: structural induction over a chain inductive type or @N,
// and a universal premise in force instantiated at written terms. Each
// proposition used is a premise in force, so the kernel owes nothing for
// the claim. Model: TypedLawReplay.v, `induction_check_sound` and
// `instance_check_sound`.
#include "evidence_terminal.hpp"

#include "cppl/artifact/evidence.hpp"
#include "evidence_definitions.hpp"
#include "evidence_quantifiers.hpp"
#include "evidence_schema_types.hpp"

#include <algorithm>
#include <cstddef>
#include <utility>

namespace cppl::artifact::detail {
namespace {
using N = SchemaNode;

constexpr std::size_t kTerms = 64;
constexpr const char* kChain = "induction over a type that is neither a chain inductive type nor @N";

// A chain inductive type: its first constructor is constant and its second
// takes exactly one field of the type itself. Both are type checked, so an
// enumeration, a second constant or a field of another type is refused.
bool chain(const N& type, const N& zero, const N& successor, const Telescope& context) {
    if (type.tag != "data")
        return false;
    auto inner = context;
    inner.push_back(type);
    try {
        return infer_type(zero, context) == type && infer_type(successor, inner) == type;
    } catch (const Invalid&) {
        return false;
    }
}

void check_induction(const Telescope& context, const Telescope& given, const N& goal, TypedDefinitions& definitions) {
    require(shape(goal, "all", 2), "induction needs a universally quantified goal");
    const auto& type = goal.parts[0];
    const auto& motive = goal.parts[1];
    const auto c = context.size();
    N zero;
    N successor;
    if (shape(type, "natural", 0)) {
        zero = N{"nat_lit", 0};
        successor = N{"add", 0, {N{"ref", c}, N{"nat_lit", 1}}};
    } else {
        zero = N{"ctor", 0, {type}};
        successor = N{"ctor", 1, {type, N{"ref", c}}};
        require(chain(type, zero, successor, context), kChain);
    }
    auto base = rebase(motive, c, c, &zero);
    // The binder of the step is `ref<c>` again: the motive reads at its
    // successor and stays in the scope of that binder, so no other slot moves.
    auto next = rebase(motive, c, c + 1, &successor);
    N step{"all", 0, {type, N{"imp", 0, {motive, std::move(next)}}}};
    // A motive that matches on its binder reads at a constructor as the
    // expanded premise does: both are compared after the same expansion.
    const auto present = [&](N claim) {
        if (std::ranges::find(given, claim) != given.end())
            return true;
        definitions.expand(claim, context);
        return std::ranges::find(given, claim) != given.end();
    };
    require(present(std::move(base)), "induction base case is not among the premises");
    require(present(std::move(step)), "induction step is not among the premises");
}

void check_instance(const N& edge, const Telescope& context, const Telescope& given, const N& goal,
                    TypedDefinitions& definitions) {
    require(edge.slot < given.size(), "premise instance names no premise in force");
    const auto c = context.size();
    auto fact = given[edge.slot];
    // Each instance is bounded by the substitution budget of `rebase`.
    for (const auto& term : edge.parts) {
        require(shape(fact, "all", 2), "premise instance has more terms than its premise has binders");
        require(infer_type(term, context) == fact.parts[0], "premise instance term has another type than its binder");
        auto body = rebase(fact.parts[1], c, c, &term);
        fact = std::move(body);
    }
    // SCHEMA-074. What observes a binder of the premise computes at the term
    // that takes its place: `size(x)` at a collection term, a `match` on `x`
    // at a constructor. The goal was read with that expansion.
    if (fact != goal)
        definitions.expand(fact, context);
    require(fact == goal, "premise instance differs from the goal");
}
} // namespace

bool terminal_edge(const SchemaNode& edge) {
    if (edge.tag == "induction") {
        require(!edge.slot && edge.parts.empty(), "malformed induction edge");
        return true;
    }
    if (edge.tag == "instance") {
        require(!edge.parts.empty() && edge.parts.size() <= kTerms, "malformed premise instance");
        return true;
    }
    return false;
}

void check_terminal(const SchemaNode& edge, const Telescope& context, const Telescope& given, const SchemaNode& goal,
                    TypedDefinitions& definitions) {
    if (edge.tag == "induction")
        check_induction(context, given, goal, definitions);
    else
        check_instance(edge, context, given, goal, definitions);
}
} // namespace cppl::artifact::detail
