// SPEC: CXXTYPE-015, INDUCT-005, EXISTS-004. An upper bound for the
// integer observations of a finite table. The induction, the covering
// premise and each witness are ordinary proof terms checked by the kernel.
#include "arithmetic_prover.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/math_domain.hpp"
#include "evidence_size.hpp"

#include <cstdint>
#include <optional>
#include <utility>
#include <variant>

namespace cppl::automation::detail {
namespace {
using P = k::Proposition;
using T = k::ProofTerm;
using Proof = std::optional<T>;
constexpr auto z = k::kMathInteger;

k::Term variable(std::uint32_t slot) {
    return k::Term::variable(k::VarIndex{slot});
}
k::Term successor(const k::Term& n) {
    return k::Term::primitive(k::PrimOp::AddWrap, z, {n, k::Term::literal(z, 1)});
}
P natural(const k::Term& n) {
    return k::predicate(k::Term::primitive(k::PrimOp::LessEqual, z, {k::Term::literal(z, 0), n}), true);
}
P below(const k::Term& a, const k::Term& b) {
    return k::predicate(k::Term::primitive(k::PrimOp::Less, z, {a, b}), true);
}
P range(const k::Term& i, const k::Term& n) {
    return P::conjunction(natural(i), below(i, n));
}
} // namespace

// For every n >= 0 there is a b with table[i] < b at every i in [0,n).
// The empty table has bound zero. Extend a bound by keeping it when
// possible and otherwise taking the successor of the new entry.
std::optional<GroundInstance> Prover::integer_table_bound(const k::Term& table, const k::Type& channel,
                                                          const k::Term& length) {
    const k::Type integer{z};
    const auto i = variable(0);
    const auto zero = k::Term::literal(z, 0);
    const auto read = [&](std::uint32_t depth, const k::Term& at) {
        return k::Term::element(channel, k::shift(table, depth), at);
    };
    // Under n, b, i in that order.
    const auto bounded = [&](std::uint32_t depth, const k::Term& n) {
        return P::for_all(integer, P::implication(range(i, k::shift(n, 2)), below(read(depth + 2, i), variable(1))));
    };
    const auto bound = bounded(1, i);
    const auto motive = P::exists(integer, bound);
    const auto theorem = P::for_all(integer, P::implication(natural(i), motive));
    const auto universal = [&](const Branch& body) -> Proof {
        binders_.push_back(integer);
        auto result = body();
        binders_.pop_back();
        if (!result)
            return std::nullopt;
        return T::forall_introduction(integer, std::move(*result));
    };
    auto base = universal(
        [&] { return under_premise(range(i, zero), [&] { return by_arithmetic(below(read(1, i), zero)); }); });
    if (!base)
        return std::nullopt;
    auto initial = T::existential_introduction(integer, zero, bounded(0, zero), std::move(*base));

    // Under the induction index n and the previous bound b.
    const auto extend = [&]() -> Proof {
        const auto n = variable(1);
        const auto entry = read(2, n);
        const auto next = bounded(2, successor(n));
        const auto choose = [&](const k::Term& value) -> Proof {
            auto result = universal([&] {
                // Now under n, b, i. At n use the new entry. Everywhere
                // else prove the old range and instantiate its bound.
                const auto end = variable(2);
                return under_premise(range(i, successor(end)), [&] {
                    const auto claim = below(read(3, i), k::shift(value, 1));
                    const auto last = [&]() -> Proof {
                        const auto context = obligations::rewrite_context(claim, i);
                        if (!context || !can_instantiate(*context, end))
                            return std::nullopt;
                        auto proof = by_arithmetic(k::instantiate(*context, end));
                        if (!proof)
                            return std::nullopt;
                        return T::equality_elimination(integer, i, end, *context, T::hypothesis(k::HypothesisIndex{0}),
                                                       std::move(*proof));
                    };
                    const auto earlier = [&]() -> Proof {
                        const auto prior = k::shift(bound, 1);
                        auto evidence = by_assumption(prior);
                        if (!evidence)
                            return std::nullopt;
                        auto previous = instance_of(prior, std::move(*evidence), {i});
                        if (!previous || previous->proposition != below(read(3, i), variable(1)))
                            return std::nullopt;
                        auto rest = under_premise(previous->proposition, [&] { return by_arithmetic(claim); });
                        if (!rest)
                            return std::nullopt;
                        return T::implication_elimination(P::implication(previous->proposition, claim),
                                                          std::move(*rest), std::move(previous->evidence));
                    };
                    return branches(claim, k::Term::primitive(k::PrimOp::Equal, z, {i, end}), last, earlier);
                });
            });
            if (!result)
                return std::nullopt;
            return T::existential_introduction(integer, value, next, std::move(*result));
        };
        return branches(
            P::exists(integer, next), k::Term::primitive(k::PrimOp::Less, z, {entry, i}), [&] { return choose(i); },
            [&] { return choose(successor(entry)); });
    };
    auto step = universal([&] {
        return under_premise(natural(i), [&] {
            return under_premise(motive, [&]() -> Proof {
                auto use = universal([&] { return under_premise(bound, extend); });
                if (!use)
                    return std::nullopt;
                return T::existential_elimination(motive, T::hypothesis(k::HypothesisIndex{0}), std::move(*use));
            });
        });
    });
    if (!step)
        return std::nullopt;
    auto induction = T::unsigned_induction(integer, std::move(initial), std::move(*step));
    return instance_of(theorem, std::move(induction), {length});
}

// A finite support covers every present key. If the strict upper bound
// were present, coverage would give an in-range entry equal to that bound.
Proof Prover::by_finite_support(const P& goal) {
    const auto* some = std::get_if<k::Exists>(&goal.node);
    const k::Type integer{z};
    if (!some || some->binder != integer || binders_.empty() || splits_.cases + 4 > kMaxCaseSplits ||
        proposition_size(goal, 513) > 512)
        return std::nullopt;
    const auto support = binders_.back();
    const auto* shape = std::get_if<k::ValueType>(&support.node);
    if (!shape || shape->identity != source::kMathFiniteSupport || shape->projections.size() != 2 ||
        shape->projections[0] != integer)
        return std::nullopt;
    const auto& channel = shape->projections[1];
    const auto* signature = std::get_if<k::ValueType>(&channel.node);
    if (!signature || signature->identity != source::kMathLookup || signature->projections.size() != 2 ||
        signature->projections[0] != integer || signature->projections[1] != integer)
        return std::nullopt;
    const auto* absent = std::get_if<k::Eq>(&some->body->node);
    if (!absent || *some->body != k::predicate(absent->lhs, false))
        return std::nullopt;
    const auto i = variable(0);
    const auto length = k::Term::project(support, 0, i);
    const auto table = k::Term::project(support, 1, i);
    const auto entry = k::Term::element(channel, k::shift(table, 2), i);
    const auto limit = k::shift(length, 2);
    const auto match =
        P::conjunction(natural(i), P::conjunction(below(i, limit), P::equality(integer, entry, variable(1))));
    const auto cover = P::for_all(integer, P::implication(k::predicate(absent->lhs, true), P::exists(integer, match)));
    if (!by_assumption(cover) || !discharged(natural(length)))
        return std::nullopt;

    splits_.cases += 4;
    auto bound = integer_table_bound(table, channel, length);
    const auto strict = P::for_all(integer, P::implication(range(i, limit), below(entry, variable(1))));
    if (!bound || bound->proposition != P::exists(integer, strict))
        return std::nullopt;
    binders_.push_back(integer);
    auto consequence = under_premise(strict, [&]() -> Proof {
        const auto& condition = absent->lhs;
        const auto claim = k::predicate(condition, false);
        const auto present = [&]() -> Proof {
            const auto rule = k::shift(cover, 1);
            auto proof = by_assumption(rule);
            if (!proof)
                return std::nullopt;
            auto hit = instance_of(rule, std::move(*proof), {i});
            if (!hit || hit->proposition != P::exists(integer, match))
                return std::nullopt;
            binders_.push_back(integer);
            auto impossible = under_premise(match, [&]() -> Proof {
                const auto prior = k::shift(strict, 1);
                auto evidence = by_assumption(prior);
                if (!evidence)
                    return std::nullopt;
                auto less = instance_of(prior, std::move(*evidence), {i});
                if (!less || less->proposition != below(entry, variable(1)))
                    return std::nullopt;
                auto rest = under_premise(less->proposition, [&]() -> Proof {
                    auto contradiction = by_arithmetic(P::falsity());
                    if (!contradiction)
                        return std::nullopt;
                    return T::falsity_elimination(std::move(*contradiction));
                });
                if (!rest)
                    return std::nullopt;
                return T::implication_elimination(P::implication(less->proposition, k::shift(claim, 1)),
                                                  std::move(*rest), std::move(less->evidence));
            });
            binders_.pop_back();
            if (!impossible)
                return std::nullopt;
            return T::existential_elimination(hit->proposition, std::move(hit->evidence),
                                              T::forall_introduction(integer, std::move(*impossible)));
        };
        auto result = branches(claim, condition, present, [&] { return by_assumption(claim); });
        if (!result)
            return std::nullopt;
        return T::existential_introduction(integer, i, k::shift(*some->body, 1, 1), std::move(*result));
    });
    binders_.pop_back();
    if (!consequence)
        return std::nullopt;
    return T::existential_elimination(bound->proposition, std::move(bound->evidence),
                                      T::forall_introduction(integer, std::move(*consequence)));
}
} // namespace cppl::automation::detail
