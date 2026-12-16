// Substitution, admission and the one entry that publishes a proposition.
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <new>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel::probe {

namespace {

const IntType word{8, Signedness::Unsigned};

Term number(std::uint32_t value) {
    return Term::literal(word, static_cast<Wide>(value));
}

Proposition equal(std::uint32_t left, std::uint32_t right) {
    return Proposition::equality(Type{word}, number(left), number(right));
}

Definition constant(std::uint32_t id, std::uint32_t value) {
    return Definition{DefId{id}, "constant", {}, Type{word}, number(value)};
}

std::uint32_t variable_of(const Term& term) {
    if (const auto* variable = std::get_if<Var>(&term.node))
        return variable->index.value;
    return 4294967295U;
}

} // namespace

Wide shift_variable(Wide index, Wide amount, Wide cutoff) {
    const Term shifted = shift(Term::variable(VarIndex{static_cast<std::uint32_t>(index)}),
                               static_cast<std::uint32_t>(amount), static_cast<std::uint32_t>(cutoff));
    return static_cast<Wide>(variable_of(shifted));
}

// Under one binder the cutoff is one greater, and can overflow.
Wide shift_under_binder(Wide index, Wide amount, Wide cutoff) {
    const Term variable = Term::variable(VarIndex{static_cast<std::uint32_t>(index)});
    const Proposition body = Proposition::for_all(Type{word}, Proposition::equality(Type{word}, variable, variable));
    const Proposition shifted = shift(body, static_cast<std::uint32_t>(amount), static_cast<std::uint32_t>(cutoff));
    const auto& quantified = std::get<Forall>(shifted.node);
    return static_cast<Wide>(variable_of(std::get<Eq>(quantified.body->node).lhs));
}

// Instantiating variable `index` at `depth` by variable `argument`.
Wide instantiate_variable(Wide index, Wide argument, Wide depth) {
    const Term result =
        instantiate(Term::variable(VarIndex{static_cast<std::uint32_t>(index)}),
                    Term::variable(VarIndex{static_cast<std::uint32_t>(argument)}), static_cast<std::uint32_t>(depth));
    return static_cast<Wide>(variable_of(result));
}

// 1 accepted and the published proposition is the goal, 2 refused, 3 published
// something else, 4 no memory.
Wide published_proposition(Wide left, Wide right, Wide) {
    const Context context;
    const Proposition goal = equal(static_cast<std::uint32_t>(left), static_cast<std::uint32_t>(right));
    const ProofTerm proof = ProofTerm::reflexivity();
    const CoreLimits limits;
    try {
        const auto verdict = check(context, goal, proof, limits);
        if (!verdict)
            return 2;
        return verdict->proposition() == goal ? 1 : 3;
    } catch (const std::bad_alloc&) {
        return 4;
    }
}

Wide admitted_definitions(Wide first, Wide second, Wide) {
    Context context;
    const bool one = context.define(constant(static_cast<std::uint32_t>(first), 1U)).has_value();
    const bool two = context.define(constant(static_cast<std::uint32_t>(second), 2U)).has_value();
    return static_cast<Wide>(one) * 64 + static_cast<Wide>(two) * 32 + static_cast<Wide>(context.definition_count());
}

Wide refused_resources(Wide depth, Wide steps, Wide) {
    const Context context;
    const Term sum = Term::primitive(PrimOp::AddWrap, word, {number(1U), number(2U)});
    const Proposition goal = Proposition::equality(Type{word}, sum, number(3U));
    const ProofTerm proof = ProofTerm::reflexivity();
    CoreLimits limits;
    limits.max_term_depth = static_cast<std::uint32_t>(depth);
    limits.max_normalization_steps = static_cast<std::uint64_t>(steps);
    const auto verdict = check(context, goal, proof, limits);
    if (verdict)
        return 100;
    return static_cast<Wide>(static_cast<std::uint8_t>(verdict.error().kind));
}

} // namespace cppl::kernel::probe
