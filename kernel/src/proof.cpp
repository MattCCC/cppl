#include "cppl/kernel/proof.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <variant>

namespace cppl::kernel {

std::string describe(const ProofTerm& proof) {
    if (const auto* arithmetic = std::get_if<LinearArithmetic>(&proof.node)) {
        std::string text = "linear_arithmetic(";
        for (std::size_t index = 0; index < arithmetic->facts.size(); ++index) {
            if (index != 0) {
                text += ", ";
            }
            text += describe(*arithmetic->facts[index].evidence);
        }
        return text + ")";
    }
    if (const auto* branch = std::get_if<ConditionalElimination>(&proof.node)) {
        return "conditional_elim(" + describe(branch->condition) + ", " + describe(*branch->true_case) + ", " +
               describe(*branch->false_case) + ")";
    }
    if (const auto* introduction = std::get_if<ForallIntroduction>(&proof.node)) {
        return "forall_intro(" + describe(introduction->binder) + ", " + describe(*introduction->body) + ")";
    }
    if (const auto* elimination = std::get_if<ForallElimination>(&proof.node)) {
        return "forall_elim(" + describe(*elimination->evidence) + ", " + describe(elimination->argument) + ")";
    }
    if (const auto* assumed = std::get_if<Hypothesis>(&proof.node)) {
        return "hypothesis(" + std::to_string(assumed->index.value) + ")";
    }
    if (const auto* introduction = std::get_if<ImplicationIntroduction>(&proof.node)) {
        return "implies_intro(" + describe(*introduction->premise) + ", " + describe(*introduction->body) + ")";
    }
    if (const auto* application = std::get_if<ImplicationElimination>(&proof.node)) {
        return "implies_elim(" + describe(*application->evidence) + ", " + describe(*application->premise) + ")";
    }
    if (const auto* transport = std::get_if<EqualityElimination>(&proof.node)) {
        return "eq_elim(" + describe(*transport->equality) + ", " + describe(*transport->evidence) + ")";
    }
    if (const auto* introduction = std::get_if<ConjunctionIntroduction>(&proof.node)) {
        return "and_intro(" + describe(*introduction->left) + ", " + describe(*introduction->right) + ")";
    }
    if (const auto* taken = std::get_if<ConjunctionElimination>(&proof.node)) {
        return std::string(taken->right ? "and_elim_right(" : "and_elim_left(") + describe(*taken->evidence) + ")";
    }
    if (const auto* introduction = std::get_if<DisjunctionIntroduction>(&proof.node)) {
        return std::string(introduction->right ? "or_intro_right(" : "or_intro_left(") +
               describe(*introduction->evidence) + ")";
    }
    if (const auto* cases = std::get_if<DisjunctionElimination>(&proof.node)) {
        return "or_elim(" + describe(*cases->evidence) + ", " + describe(*cases->left_case) + ", " +
               describe(*cases->right_case) + ")";
    }
    if (const auto* absurd = std::get_if<FalsityElimination>(&proof.node)) {
        return "false_elim(" + describe(*absurd->evidence) + ")";
    }
    if (const auto* induction = std::get_if<UnsignedInduction>(&proof.node)) {
        return "unsigned_induction(" + describe(induction->binder) + ", " + describe(*induction->base) + ", " +
               describe(*induction->step) + ")";
    }
    if (const auto* introduction = std::get_if<ExistentialIntroduction>(&proof.node)) {
        return "exists_intro(" + describe(introduction->binder) + ", " + describe(introduction->witness) + ", " +
               describe(*introduction->evidence) + ")";
    }
    if (const auto* elimination = std::get_if<ExistentialElimination>(&proof.node)) {
        return "exists_elim(" + describe(*elimination->evidence) + ", " + describe(*elimination->consequence) + ")";
    }
    if (const auto* fact = std::get_if<FloatFact>(&proof.node)) {
        std::string text = "float_fact(" + std::to_string(fact->row);
        for (const Type& type : fact->types) {
            text += ", " + describe(type);
        }
        return text + ")";
    }
    if (const auto* fact = std::get_if<IntFact>(&proof.node)) {
        std::string text = "int_fact(" + std::to_string(fact->row);
        for (const Type& type : fact->types) {
            text += ", " + describe(type);
        }
        return text + ")";
    }
    return "refl";
}

namespace {
Proposition natural_guard(const Term& n) {
    return predicate(Term::primitive(PrimOp::LessEqual, kMathInteger, {Term::literal(kMathInteger, 0), n}), true);
}
// Only these two connectives propagate vacuity of the natural guard.
// In particular we never descend into an existential, conjunction,
// disjunction, implication premise, or an arithmetic term.
//
// What is kept beside `*rest` is named before the call that moves `*rest`:
// at most one argument expression then does more than name an object, so the
// order in which the argument expressions are evaluated decides nothing.
std::optional<Proposition> strip_natural_guard(const Proposition& body, std::uint32_t index) {
    if (const auto* all = std::get_if<Forall>(&body.node)) {
        if (index == std::numeric_limits<std::uint32_t>::max())
            return std::nullopt;
        auto rest = strip_natural_guard(*all->body, index + 1);
        if (rest) {
            const Type& binder = all->binder;
            return Proposition::for_all(binder, std::move(*rest));
        }
        return std::nullopt;
    }
    if (const auto* implication = std::get_if<Implies>(&body.node)) {
        if (*implication->premise == natural_guard(Term::variable(VarIndex{index}))) {
            return *implication->conclusion;
        }
        auto rest = strip_natural_guard(*implication->conclusion, index);
        if (rest) {
            const Proposition& premise = *implication->premise;
            return Proposition::implication(premise, std::move(*rest));
        }
    }
    return std::nullopt;
}
} // namespace

std::optional<Proposition> induction_motive(const IntType& binder, const Proposition& body) {
    if (is_machine(binder) && binder.signedness == Signedness::Unsigned)
        return body;
    if (is_unbounded(binder))
        return strip_natural_guard(body, 0);
    return std::nullopt;
}

Proposition induction_base(const IntType& binder, const Proposition& body) {
    return instantiate(body, Term::literal(binder, 0));
}

// `body` states P with its variable as the innermost binder. The step restates
// it underneath one more binder, the `n` it quantifies over, in two ways: as
// P(n), which is `body` itself because the new binder stands exactly where the
// goal's did, and as P(n + 1), which is `body` with its variable replaced by
// `n + 1`. For the latter the body is first lifted past the new binder while
// its own variable is kept as the hole (`shift` above the cutoff), and the
// hole is then filled with `n + 1` by the same capture-safe substitution
// universal elimination uses.
//
// The binder's type is named before the call whose other argument moves
// `range` and `next`: at most one argument expression then does more than
// name an object, so the order in which the argument expressions are
// evaluated decides nothing.
Proposition induction_step(const IntType& binder, const Proposition& body) {
    const Term n = Term::variable(VarIndex{0});
    const Term successor = Term::primitive(PrimOp::AddWrap, binder, {n, Term::literal(binder, 1)});
    Proposition range =
        is_unbounded(binder)
            ? natural_guard(n)
            : predicate(Term::primitive(PrimOp::Less, binder, {n, Term::literal(binder, maximum_value(binder))}), true);
    Proposition next = instantiate(shift(body, 1, 1), successor);
    Type binder_type{binder};
    return Proposition::for_all(
        std::move(binder_type),
        Proposition::implication(std::move(range), Proposition::implication(body, std::move(next))));
}

Proposition existential_premise(const Exists& existential, const Proposition& goal) {
    return Proposition::for_all(existential.binder, Proposition::implication(*existential.body, shift(goal, 1, 0)));
}

} // namespace cppl::kernel
