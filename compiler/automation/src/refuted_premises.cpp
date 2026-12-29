#include "arithmetic_prover.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "decidable_sides.hpp"
#include "evidence_size.hpp"
#include "scope.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation::detail {
namespace {

// Whether `proposition` states that what it supposes cannot hold, as `!P` is
// stated: an implication concluding False or that two literals are equal.
bool refutes(const k::Proposition& proposition) {
    const auto* implication = std::get_if<k::Implies>(&proposition.node);
    if (implication == nullptr) {
        return false;
    }
    const k::Proposition* conclusion = &*implication->conclusion;
    while (const auto* further = std::get_if<k::Implies>(&conclusion->node)) {
        conclusion = &*further->conclusion;
    }
    if (std::holds_alternative<k::Falsity>(conclusion->node)) {
        return true;
    }
    const auto* equality = std::get_if<k::Eq>(&conclusion->node);
    const auto* left = equality != nullptr ? std::get_if<k::Literal>(&equality->lhs.node) : nullptr;
    const auto* right = equality != nullptr ? std::get_if<k::Literal>(&equality->rhs.node) : nullptr;
    return left != nullptr && right != nullptr && left->value != right->value;
}

// For a refuted bounded universal, try to maintain its truth on a
// growing prefix. An exclusion A(i) -> !B(i) can instead supply its
// own prefix condition A(i) := forall j < i, C(j).
struct PrefixCase {
    k::Proposition prefix;
    k::Term end;
    std::optional<k::Term> test;
    k::Term same;
};

std::optional<PrefixCase> prefix_case(const k::Proposition& exclusion) {
    constexpr auto z = k::kMathInteger;
    const auto i = k::Term::variable(k::VarIndex{0});
    const auto natural = k::predicate(k::Term::primitive(k::PrimOp::LessEqual, z, {k::Term::literal(z, 0), i}), true);
    const auto* range = std::get_if<k::Forall>(&exclusion.node);
    const auto* lower = range ? std::get_if<k::Implies>(&range->body->node) : nullptr;
    const auto* upper = lower ? std::get_if<k::Implies>(&lower->conclusion->node) : nullptr;
    const auto* conditional = upper ? std::get_if<k::Implies>(&upper->conclusion->node) : nullptr;
    if (!upper || range->binder != k::Type{z} || *lower->premise != natural)
        return std::nullopt;
    const auto bound = decide(*upper->premise);
    const auto* less = bound ? std::get_if<k::Prim>(&bound->node) : nullptr;
    if (!less || less->op != k::PrimOp::Less || less->type != z || less->arguments.size() != 2 ||
        less->arguments[0] != i)
        return std::nullopt;
    const auto* end = std::get_if<k::Var>(&less->arguments[1].node);
    if (!end || end->index.value == 0)
        return std::nullopt;
    const auto earlier =
        k::predicate(k::Term::primitive(k::PrimOp::Less, z, {i, k::Term::variable(k::VarIndex{1})}), true);
    const auto limit = k::Term::variable(k::VarIndex{end->index.value - 1});
    if (!conditional) {
        // Keep all inputs (including n) fixed in C. Only the upper
        // bound changes when introducing the induction variable.
        const auto test = decide(*upper->conclusion);
        if (!test)
            return std::nullopt;
        const auto prefix = k::Proposition::for_all(
            k::Type{z}, k::Proposition::implication(
                            natural, k::Proposition::implication(earlier, k::shift(*upper->conclusion, 1, 1))));
        return PrefixCase{prefix, limit, std::nullopt, *test};
    }
    const auto& prefix = *conditional->premise;
    const auto* all = std::get_if<k::Forall>(&prefix.node);
    const auto* first = all ? std::get_if<k::Implies>(&all->body->node) : nullptr;
    const auto* second = first ? std::get_if<k::Implies>(&first->conclusion->node) : nullptr;
    const auto* condition = std::get_if<k::Eq>(&conditional->conclusion->node);
    if (!second || all->binder != k::Type{z} || *first->premise != natural || *second->premise != earlier ||
        !condition || condition->type != k::Type{k::kBoolean} || condition->rhs != k::Term::literal(k::kBoolean, 0))
        return std::nullopt;
    auto same = decide(k::instantiate(*second->conclusion, i));
    if (!same)
        return std::nullopt;
    return PrefixCase{prefix, limit, condition->lhs, std::move(*same)};
}

} // namespace

// Evidence for an equality by cases on whether it holds, where a premise
// states that something cannot be: `x < y` from `x <= y` and `!Eq<T>(x, y)`.
// The case where the goal fails is closed by False, which that premise
// concludes once what it refutes is proven there.
std::optional<k::ProofTerm> Prover::by_refuted_premise(const k::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return std::nullopt;
    }
    const ScopeFound found = scope();
    if (std::ranges::none_of(*found.available, [&](const InScope& entry) {
            return refutes(entry.proposition) && !std::ranges::contains(implying_, entry.proposition);
        })) {
        return std::nullopt;
    }
    const k::Type boolean{k::kBoolean};
    const auto* value = std::get_if<k::Literal>(&equality->rhs.node);
    const bool states_truth = equality->type == boolean && value != nullptr;
    if (states_truth && std::holds_alternative<k::Literal>(equality->lhs.node)) {
        return std::nullopt;
    }
    const bool holds = !states_truth || value->value == 1;
    const k::Term condition = states_truth ? equality->lhs
                                           : k::Term::primitive(k::PrimOp::Equal, equality->type.integer_type(),
                                                                {equality->lhs, equality->rhs});
    const k::Proposition fails = k::predicate(condition, !holds);
    if (by_assumption(fails) || ++implied_premises_ > kMaxImpliedPremises) {
        return std::nullopt;
    }
    auto failing = under_premise(fails, [&]() -> std::optional<k::ProofTerm> {
        auto contradiction = prove(k::Proposition::falsity());
        if (!contradiction) {
            return std::nullopt;
        }
        return k::ProofTerm::falsity_elimination(std::move(*contradiction));
    });
    if (!failing) {
        return std::nullopt;
    }
    auto holding = under_premise(k::predicate(condition, holds), [&] {
        auto stated = by_assumption(goal);
        return stated ? stated : by_arithmetic(goal);
    });
    if (!holding) {
        return std::nullopt;
    }
    return k::ProofTerm::conditional_elimination(
        boolean, condition, k::Term::literal(k::kBoolean, 1), k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),
        std::move(holds ? *holding : *failing), std::move(holds ? *failing : *holding));
}

// A path no value takes closes every goal. Where the premises give variables
// their values, as `v == 64` does, another premise may be false of them:
// `v % v != 0`, the condition of a branch that is then never taken. Each
// premise is carried to the values by equality elimination, and one whose
// sides come to different literals there is refuted by arithmetic on its own.
std::optional<k::ProofTerm> Prover::by_valued_premises(const k::Proposition& goal) {
    constexpr std::size_t max_premises = 64;
    constexpr std::size_t max_nodes = 512;
    const auto known = facts();
    // The values, each as `literal == variable`: the direction the premises
    // are carried in.
    std::vector<Equality> values;
    for (const k::ArithmeticFact& fact : *known) {
        const auto& equality = std::get<k::Eq>(fact.proposition.node);
        if (!std::holds_alternative<k::Var>(equality.lhs.node) ||
            !std::holds_alternative<k::Literal>(equality.rhs.node)) {
            continue;
        }
        auto motive =
            k::Proposition::equality(equality.type, k::shift(equality.rhs, 1), k::Term::variable(k::VarIndex{0}));
        values.push_back(
            Equality{equality.type, equality.rhs, equality.lhs,
                     k::ProofTerm::equality_elimination(equality.type, equality.lhs, equality.rhs, std::move(motive),
                                                        *fact.evidence, k::ProofTerm::reflexivity())});
    }
    if (values.empty()) {
        return std::nullopt;
    }
    std::size_t visited = 0;
    for (const k::ArithmeticFact& fact : *known) {
        if (++visited > max_premises) {
            break;
        }
        if (proposition_size(fact.proposition, max_nodes + 1) > max_nodes) {
            continue;
        }
        k::Proposition stated = fact.proposition;
        k::ProofTerm evidence = *fact.evidence;
        bool carried = false;
        for (const Equality& value : values) {
            auto motive = obligations::rewrite_context(stated, value.rhs);
            if (!motive || !can_instantiate(*motive, value.lhs)) {
                continue;
            }
            k::Proposition next = k::instantiate(*motive, value.lhs);
            if (next == stated) {
                continue;
            }
            evidence = k::ProofTerm::equality_elimination(value.type, value.lhs, value.rhs, std::move(*motive),
                                                          value.evidence, std::move(evidence));
            stated = std::move(next);
            carried = true;
        }
        const auto* equality = carried ? std::get_if<k::Eq>(&stated.node) : nullptr;
        if (equality == nullptr || !equality->type.is_integer()) {
            continue;
        }
        const auto left = k::normalize(context_, equality->lhs, k::CoreLimits{});
        const auto right = k::normalize(context_, equality->rhs, k::CoreLimits{});
        const auto* first = left ? std::get_if<k::Literal>(&left->node) : nullptr;
        const auto* second = right ? std::get_if<k::Literal>(&right->node) : nullptr;
        if (first == nullptr || second == nullptr || first->value == second->value) {
            continue;
        }
        std::vector<k::ArithmeticFact> conflict;
        conflict.push_back({std::move(stated), k::Box<k::ProofTerm>{std::move(evidence)}});
        if (auto refutation = by_arithmetic(k::Proposition::falsity(), conflict)) {
            return std::holds_alternative<k::Falsity>(goal.node)
                       ? refutation
                       : std::optional{k::ProofTerm::falsity_elimination(std::move(*refutation))};
        }
    }
    return std::nullopt;
}

// SPEC: FORALL-001, EQ-007. Check the facts needed under a bounded
// quantifier, including all definedness conditions on its observations.
// Inside the successor step compare the new index with the cursor, so
// that either the old prefix or the observation at the cursor applies.
std::optional<k::ProofTerm> Prover::indexed_fact(const k::Proposition& goal, bool split, unsigned depth) {
    using Proof = std::optional<k::ProofTerm>;
    if (depth >= 32 || search_steps_ >= 512)
        return std::nullopt;
    ++search_steps_;
    if (auto direct = by_assumption(goal))
        return direct;
    if (const auto* all = std::get_if<k::Forall>(&goal.node)) {
        binders_.push_back(all->binder);
        auto body = indexed_fact(*all->body, split, depth + 1);
        binders_.pop_back();
        if (body)
            return k::ProofTerm::forall_introduction(all->binder, std::move(*body));
        return std::nullopt;
    }
    if (const auto* guard = std::get_if<k::Implies>(&goal.node))
        return under_premise(*guard->premise, [&] { return indexed_fact(*guard->conclusion, split, depth + 1); });
    if (const auto* both = std::get_if<k::And>(&goal.node)) {
        auto left = indexed_fact(*both->left, split, depth + 1);
        auto right = left ? indexed_fact(*both->right, split, depth + 1) : std::nullopt;
        if (right)
            return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
        return std::nullopt;
    }
    constexpr auto z = k::kMathInteger;
    const auto j = k::Term::variable(k::VarIndex{0});
    const auto i = k::Term::variable(k::VarIndex{1});
    if (auto arithmetic = by_arithmetic(goal))
        return arithmetic;
    if (!std::holds_alternative<k::Eq>(goal.node) || binders_.empty() || binders_.back() != k::Type{z})
        return std::nullopt;
    const auto leaf = [&]() -> Proof {
        if (split) {
            if (auto direct = by_arithmetic(goal))
                return direct;
        }
        const auto available = scope().available;
        std::size_t attempts = 0;
        for (const auto& entry : *available) {
            const auto* all = std::get_if<k::Forall>(&entry.proposition.node);
            if (!all || all->binder != k::Type{z})
                continue;
            if (++attempts > 6)
                break;
            for (const auto& index : {j, i}) {
                if (index == i && !split)
                    continue;
                auto evidence = by_assumption(entry.proposition);
                if (!evidence)
                    continue;
                auto fact = instance_of(entry.proposition, std::move(*evidence), {index});
                if (!fact || !std::holds_alternative<k::Eq>(fact->proposition.node))
                    continue;
                if (fact->proposition == goal)
                    return std::move(fact->evidence);
                auto rest = under_premise(fact->proposition, [&] { return by_arithmetic(goal); });
                if (rest)
                    return k::ProofTerm::implication_elimination(k::Proposition::implication(fact->proposition, goal),
                                                                 std::move(*rest), std::move(fact->evidence));
            }
        }
        return std::nullopt;
    };
    if (!split)
        return leaf();
    if (binders_.size() < 2 || binders_[binders_.size() - 2] != k::Type{z} || splits_.cases + 2 > kMaxCaseSplits)
        return std::nullopt;
    splits_.cases += 2;
    const auto before = k::Term::primitive(k::PrimOp::Less, z, {j, i});
    const auto after = k::Term::primitive(k::PrimOp::Less, z, {i, j});
    const auto at_cursor = [&]() -> Proof {
        auto equality = by_arithmetic(k::Proposition::equality(k::Type{z}, j, i));
        auto body = obligations::rewrite_context(goal, j);
        if (!equality || !body || !can_instantiate(*body, i))
            return std::nullopt;
        auto proof = discharged(k::instantiate(*body, i));
        if (!proof)
            return std::nullopt;
        return k::ProofTerm::equality_elimination(k::Type{z}, j, i, *body, std::move(*equality), std::move(*proof));
    };
    return branches(goal, before, leaf, [&] { return branches(goal, after, leaf, at_cursor); });
}

// SPEC: INDUCT-005, EXISTS-004. A premise refutes the universal
// exclusion of a bounded witness. Search for a prefix invariant A(i)
// in that exclusion. Inductively either A(i) still holds or the exact
// existential has a witness. A failed comparison must prove exclusion
// over the entire range before it can lead to contradiction.
std::optional<k::ProofTerm> Prover::by_first_difference(const k::Proposition& goal) {
    using Proof = std::optional<k::ProofTerm>;
    using P = k::Proposition;
    using T = k::ProofTerm;
    constexpr auto z = k::kMathInteger;
    const auto* some = std::get_if<k::Exists>(&goal.node);
    if (!some || some->binder != k::Type{z} || proposition_size(goal, 513) > 512)
        return std::nullopt;
    const auto available = scope().available;
    const auto i = k::Term::variable(k::VarIndex{0});
    const auto le = [](const k::Term& x, const k::Term& y) {
        return k::predicate(k::Term::primitive(k::PrimOp::LessEqual, k::kMathInteger, {x, y}), true);
    };
    const auto natural = le(k::Term::literal(z, 0), i);
    for (const auto& entry : *available) {
        const auto* denied = std::get_if<k::Implies>(&entry.proposition.node);
        if (!denied || proposition_size(entry.proposition, 513) > 512 || !refutes(entry.proposition))
            continue;
        const auto& exclusion = *denied->premise;
        const auto pattern = prefix_case(exclusion);
        if (!pattern || !discharged(le(k::Term::literal(z, 0), pattern->end)))
            continue;
        const auto& [prefix, n, test, same] = *pattern;
        if (splits_.cases + 2 > kMaxCaseSplits)
            return std::nullopt;
        splits_.cases += 2;
        const auto state = P::disjunction(prefix, k::shift(goal, 1));
        const auto motive = P::implication(le(i, k::shift(n, 1)), state);
        const auto induction = P::for_all(k::Type{z}, P::implication(natural, motive));
        auto base = prove(k::induction_base(z, motive));
        if (!base)
            return std::nullopt;
        const auto next = k::Term::primitive(k::PrimOp::AddWrap, z, {i, k::Term::literal(z, 1)});
        const auto advanced = k::instantiate(k::shift(prefix, 1, 1), next);
        const auto result = P::disjunction(advanced, k::shift(goal, 1));
        // A mismatch rules out every possible witness only if the
        // earlier, current and later positions all satisfy exclusion.
        const auto close = [&](const P& denied_range, const P& target, bool split) -> Proof {
            auto premise = indexed_fact(denied_range, split);
            if (!premise)
                return std::nullopt;
            auto rest = under_premise(denied_range, [&]() -> Proof {
                auto impossible = by_arithmetic(P::falsity());
                if (!impossible)
                    return std::nullopt;
                return T::falsity_elimination(std::move(*impossible));
            });
            if (!rest)
                return std::nullopt;
            return T::implication_elimination(P::implication(denied_range, target), std::move(*rest),
                                              std::move(*premise));
        };
        // A failed universal test or a successful B(i) supplies i.
        // The entire body of the existential includes
        // any range and definedness obligations generated by lowering.
        const auto found = [&]() -> Proof {
            const auto body = k::shift(*some->body, 1, 1);
            auto proof = indexed_fact(k::instantiate(body, i), false);
            if (!proof)
                return std::nullopt;
            return T::disjunction_introduction(T::existential_introduction(k::Type{z}, i, body, std::move(*proof)),
                                               true);
        };
        const auto extend = [&]() -> Proof {
            auto proof = indexed_fact(advanced, true);
            if (!proof)
                return std::nullopt;
            return T::disjunction_introduction(std::move(*proof), false);
        };
        // The induction hypothesis is guarded by i <= n. On its
        // witness side keep the existing proof without changing i.
        const auto advance = [&]() -> Proof {
            auto previous = by_assumption(motive);
            auto within = discharged(le(i, k::shift(n, 1)));
            if (!previous || !within)
                return std::nullopt;
            auto left = under_premise(prefix, [&] {
                if (!test)
                    return branches(result, same, extend, found);
                return branches(result, *test, found, [&] {
                    return branches(result, same, extend, [&] { return close(k::shift(exclusion, 1), result, true); });
                });
            });
            if (!left)
                return std::nullopt;
            auto right = under_premise(k::shift(goal, 1), [&] { return discharged(result); });
            if (!right)
                return std::nullopt;
            return T::disjunction_elimination(
                state, T::implication_elimination(motive, std::move(*previous), std::move(*within)), std::move(*left),
                std::move(*right));
        };
        binders_.push_back(k::Type{z});
        auto step = under_premise(natural, [&] {
            return under_premise(motive, [&] { return under_premise(le(next, k::shift(n, 1)), advance); });
        });
        binders_.pop_back();
        if (!step)
            return std::nullopt;
        auto proof =
            T::unsigned_induction(k::Type{z}, std::move(*base), T::forall_introduction(k::Type{z}, std::move(*step)));
        auto final = instance_of(induction, std::move(proof), {n});
        if (!final || final->proposition != k::instantiate(state, n))
            return std::nullopt;
        auto left = under_premise(k::instantiate(prefix, n), [&] { return close(exclusion, goal, false); });
        auto right = under_premise(goal, [&] { return by_assumption(goal); });
        if (!left || !right)
            return std::nullopt;
        return T::disjunction_elimination(final->proposition, std::move(final->evidence), std::move(*left),
                                          std::move(*right));
    }
    return std::nullopt;
}

} // namespace cppl::automation::detail
