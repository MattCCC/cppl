#include "float_order.hpp"

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "float_lemmas.hpp"
#include "lemma_rows.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace k = kernel;

namespace {

// The rows of the kernel's float lemma table used here, by the number the
// table gives each (kernel/src/float_facts.cpp).
constexpr std::uint32_t kIrreflexive = 17; // x < x is false
constexpr std::uint32_t kLtLt = 18;        // x < y < z gives x < z
constexpr std::uint32_t kTotal = 19;       // x <= y or y <= x, neither a NaN
constexpr std::uint32_t kNanLeft = 20;     // x a NaN gives x != y
constexpr std::uint32_t kNanRight = 21;    // y a NaN gives x != y
constexpr std::uint32_t kNotNan = 23;      // finite gives no NaN
constexpr std::uint32_t kNotInf = 24;      // finite gives no infinity
constexpr std::uint32_t kNegNan = 27;      // -x is a NaN as x is
constexpr std::uint32_t kNegInf = 28;      // -x is an infinity as x is
constexpr std::uint32_t kNegFinite = 29;   // -x is finite as x is
constexpr std::uint32_t kLessDiffers = 31; // x < y gives x != y
constexpr std::uint32_t kGreaterDiff = 32; // x < y gives y != x
constexpr std::uint32_t kLeLe = 33;        // x <= y <= z gives x <= z
constexpr std::uint32_t kLeLt = 34;        // x <= y < z gives x < z
constexpr std::uint32_t kLtLe = 35;        // x < y <= z gives x < z
constexpr std::uint32_t kLtToLe = 36;      // x < y gives x <= y

// The terms one search reaches. A cost threshold of the search.
constexpr std::size_t kMaxReached = 48;
constexpr std::size_t kMaxLearned = 32;

k::Term compared(k::FloatOp op, const k::Type& type, const k::Term& lhs, const k::Term& rhs) {
    return float_operation(op, type, lhs, rhs);
}

k::ProofTerm supposed(std::uint32_t index) {
    return k::ProofTerm::hypothesis(k::HypothesisIndex{index});
}

// Evidence for `given -> atom == false`, closed, where supposing `atom` beside
// `given` gives both `value == true` by `holds` and `value == false` by
// `fails`. In both, the hypothesis 0 is `atom == true` and 1 is `given`.
//
// The case in which `atom` is false is the claim. In the other, `false == value`
// and `value == true` give `false == true`, and `atom == true` read through that
// is `atom == false`.
k::ProofTerm excluded(const k::Proposition& given, const k::Term& atom, const k::Term& value, k::ProofTerm holds,
                      k::ProofTerm fails) {
    const k::Type boolean{k::kBoolean};
    const k::Term hole = k::Term::variable(k::VarIndex{0});
    k::ProofTerm reversed = k::ProofTerm::equality_elimination(boolean, value, truth(false),
                                                               k::Proposition::equality(boolean, truth(false), hole),
                                                               std::move(fails), k::ProofTerm::reflexivity());
    k::ProofTerm absurd = k::ProofTerm::equality_elimination(boolean, truth(false), value,
                                                             k::Proposition::equality(boolean, hole, truth(true)),
                                                             std::move(reversed), std::move(holds));
    k::ProofTerm contradicted = k::ProofTerm::equality_elimination(
        boolean, truth(false), truth(true), k::Proposition::equality(boolean, k::shift(atom, 1), hole),
        std::move(absurd), supposed(0));
    const k::Proposition claim = is_false(atom);
    return k::ProofTerm::implication_introduction(
        given, k::ProofTerm::conditional_elimination(
                   boolean, atom, truth(true), truth(false), k::shift(claim, 1),
                   k::ProofTerm::implication_introduction(is_true(atom), std::move(contradicted)),
                   k::ProofTerm::implication_introduction(claim, supposed(0))));
}

// `atom == false` from `evidence` for `given`, by `excluded`.
k::ProofTerm refuted_by(const k::Proposition& given, k::ProofTerm evidence, const k::Term& atom, const k::Term& value,
                        k::ProofTerm holds, k::ProofTerm fails) {
    return k::ProofTerm::implication_elimination(k::Proposition::implication(given, is_false(atom)),
                                                 excluded(given, atom, value, std::move(holds), std::move(fails)),
                                                 std::move(evidence));
}

std::optional<FloatDecision> decided(const k::Term& atom, bool value, std::optional<k::ProofTerm> evidence) {
    if (!evidence.has_value()) {
        return std::nullopt;
    }
    return FloatDecision{atom, truth(value), std::move(*evidence)};
}

} // namespace

// The orders that begin at `from`: those premises state, one literal's against
// another, and those between an operation and the literals that bound it.
std::vector<FloatOrders::Step> FloatOrders::steps_from(const k::Term& from, const k::Term& to, const k::Type& type) {
    std::vector<Step> steps;
    const bool literal = closed_float(from);
    const auto computed = [&](const k::Term& term) {
        return !closed_float(term) && std::holds_alternative<k::FloatPrim>(term.node);
    };
    const auto past = [&](const k::Term& bound) {
        if (!literal || !closed_float(bound) || bound == from) {
            return;
        }
        if (lemmas_.holds_lt(from, bound, type)) {
            steps.push_back(Step{bound, Order{true, k::ProofTerm::reflexivity()}});
        } else if (lemmas_.holds_le(from, bound, type)) {
            steps.push_back(Step{bound, Order{false, k::ProofTerm::reflexivity()}});
        }
    };
    for (const auto& [proposition, evidence] : premises_) {
        const k::FloatPrim* order = stated_float_order(proposition);
        if (order == nullptr || !(order->type == type)) {
            continue;
        }
        if (order->arguments[0] == from) {
            steps.push_back(Step{order->arguments[1], Order{order->op == k::FloatOp::FLt, evidence}});
        }
        past(order->arguments[0]);
    }
    past(to);
    if (computed(from)) {
        if (const std::optional<FloatRange> bounded = ranged_(from, type)) {
            steps.push_back(Step{bounded->upper, Order{false, bounded->above}});
        }
    }
    if (literal && computed(to)) {
        if (const std::optional<FloatRange> bounded = ranged_(to, type)) {
            if (bounded->lower == from) {
                steps.push_back(Step{to, Order{false, bounded->below}});
            } else {
                past(bounded->lower);
            }
        }
    }
    return steps;
}

// The steps that reached `last`, joined into one order.
std::optional<FloatOrders::Order> FloatOrders::joined(const std::vector<Reached>& reached, std::size_t last,
                                                      const k::Type& type) {
    std::vector<std::size_t> steps;
    for (std::size_t at = last; at != 0; at = reached[at].previous) {
        steps.push_back(at);
    }
    std::ranges::reverse(steps);
    std::optional<Order> whole;
    const k::Term& from = reached.front().end;
    for (const std::size_t at : steps) {
        const Reached& next = reached[at];
        if (!next.last.has_value()) {
            return std::nullopt;
        }
        if (!whole.has_value()) {
            whole = next.last;
            continue;
        }
        const std::uint32_t row =
            whole->strict ? (next.last->strict ? kLtLt : kLtLe) : (next.last->strict ? kLeLt : kLeLe);
        std::optional<k::ProofTerm> evidence = lemmas_.apply(row, type, {from, reached[next.previous].end, next.end},
                                                             {std::move(whole->evidence), next.last->evidence});
        if (!evidence.has_value()) {
            return std::nullopt;
        }
        whole = Order{whole->strict || next.last->strict, std::move(*evidence)};
    }
    return whole;
}

// `from < to` where `strict`, or else either order of the two, by the fewest
// steps that give it.
std::optional<FloatOrders::Order> FloatOrders::path(const k::Term& from, const k::Term& to, bool strict,
                                                    const k::Type& type) {
    std::vector<Reached> reached{Reached{from, false, 0, std::nullopt}};
    for (std::size_t next = 0; next < reached.size(); ++next) {
        const k::Term at = reached[next].end;
        for (Step& step : steps_from(at, to, type)) {
            const bool strictly = reached[next].strict || step.order.strict;
            const bool arrived = step.end == to && (strictly || !strict);
            // A term already reached is worth reaching again only strictly, but
            // for the one searched for, which may be the one begun at.
            if (!arrived && (reached.size() >= kMaxReached || std::ranges::any_of(reached, [&](const Reached& known) {
                                 return known.end == step.end && (known.strict || !strictly);
                             }))) {
                continue;
            }
            reached.push_back(Reached{std::move(step.end), strictly, next, std::move(step.order)});
            if (arrived) {
                return joined(reached, reached.size() - 1, type);
            }
        }
    }
    return std::nullopt;
}

// Evidence that `term` is no NaN: from its bounds, or from a premise that says
// so, that it is finite, or that an equality or order holds.
std::optional<k::ProofTerm> FloatOrders::not_nan(const k::Term& term, const k::Type& type, bool computed) {
    const k::Term nan = float_operation(k::FloatOp::IsNan, type, term);
    if (closed_float(term)) {
        return lemmas_.holds(is_false(nan)) ? std::optional{k::ProofTerm::reflexivity()} : std::nullopt;
    }
    const k::Proposition finite = is_true(float_operation(k::FloatOp::IsFinite, type, term));
    for (const auto& [proposition, evidence] : premises_) {
        if (proposition == is_false(nan)) {
            return evidence;
        }
        if (proposition == finite) {
            if (auto number = lemmas_.apply(kNotNan, type, {term}, {evidence})) {
                return number;
            }
        }
        if (const auto* order = stated_float_order(proposition);
            order && order->type == type && (order->arguments[0] == term || order->arguments[1] == term)) {
            const auto weak = order->op == k::FloatOp::FLt ? lemmas_.apply(kLtToLe, type, order->arguments, {evidence})
                                                           : std::optional{evidence};
            if (weak) {
                const auto row = order->arguments[0] == term ? rows::fle_not_nan_l : rows::fle_not_nan_r;
                if (auto number = lemmas_.apply(row, type, order->arguments, {*weak})) {
                    return number;
                }
            }
            continue;
        }
        const auto* equality = std::get_if<k::Eq>(&proposition.node);
        const auto* equal = equality != nullptr && equality->rhs == truth(true)
                                ? std::get_if<k::FloatPrim>(&equality->lhs.node)
                                : nullptr;
        if (equal == nullptr || equal->op != k::FloatOp::FEq || !(equal->type == type) ||
            equal->arguments.size() != 2 || !(equal->arguments[0] == term || equal->arguments[1] == term)) {
            continue;
        }
        std::optional<k::ProofTerm> differs =
            lemmas_.apply(equal->arguments[0] == term ? kNanLeft : kNanRight, type, equal->arguments, {supposed(0)});
        if (differs.has_value()) {
            return refuted_by(proposition, evidence, nan, equality->lhs, supposed(1), std::move(*differs));
        }
    }
    if (!computed) {
        return std::nullopt;
    }
    if (const std::optional<FloatRange> bounded = ranged_(term, type)) {
        return lemmas_.apply(kNotNan, type, {term}, {bounded->finite});
    }
    return std::nullopt;
}

FloatPremises FloatOrders::learned(bool computed) {
    FloatPremises extra;
    const auto missing = [&](const k::Proposition& claim) {
        return extra.size() < kMaxLearned &&
               !std::ranges::contains(premises_, claim, &FloatPremises::value_type::first) &&
               !std::ranges::contains(extra, claim, &FloatPremises::value_type::first);
    };
    for (const auto& [proposition, evidence] : premises_) {
        if (extra.size() >= kMaxLearned || lemmas_.spent()) {
            break;
        }
        const auto* equality = std::get_if<k::Eq>(&proposition.node);
        if (!equality || !is_float_test(equality->lhs)) {
            continue;
        }
        const auto& operation = std::get<k::FloatPrim>(equality->lhs.node);
        if (operation.arguments.size() != 2) {
            continue;
        }
        const auto& type = operation.type;
        const auto& lhs = operation.arguments[0];
        const auto& rhs = operation.arguments[1];
        if (operation.op == k::FloatOp::FEq && equality->rhs == truth(true) && !computed) {
            const auto weak = [&](const k::Term& a, const k::Term& b, bool reverse) {
                auto claim = is_true(compared(k::FloatOp::FLe, type, a, b));
                if (!missing(claim)) {
                    return;
                }
                const auto equal =
                    reverse ? lemmas_.apply(rows::feq_sym, type, {lhs, rhs}, {evidence}) : std::optional{evidence};
                if (equal) {
                    if (auto proof = lemmas_.apply(rows::feq_fle, type, {a, b}, {*equal})) {
                        extra.emplace_back(std::move(claim), std::move(*proof));
                    }
                }
            };
            weak(lhs, rhs, false);
            weak(rhs, lhs, true);
            continue;
        }
        const bool less = operation.op == k::FloatOp::FLt;
        if ((!less && operation.op != k::FloatOp::FLe) || equality->rhs != truth(false)) {
            continue;
        }
        auto claim = is_true(compared(less ? k::FloatOp::FLe : k::FloatOp::FLt, type, rhs, lhs));
        if (!missing(claim)) {
            continue;
        }
        const auto left = not_nan(lhs, type, computed);
        const auto right = not_nan(rhs, type, computed);
        if (left && right) {
            const auto row = less ? rows::not_flt_fle : rows::not_fle_flt;
            if (auto proof = lemmas_.apply(row, type, {lhs, rhs}, {*left, *right, evidence})) {
                extra.emplace_back(std::move(claim), std::move(*proof));
            }
        }
    }
    return extra;
}

// `term <= term`, which holds of every term but a NaN.
std::optional<k::ProofTerm> FloatOrders::equals_itself_at_most(const k::Term& term, const k::Type& type) {
    const std::optional<k::ProofTerm> number = not_nan(term, type);
    std::optional<k::ProofTerm> total =
        number.has_value() ? lemmas_.apply(kTotal, type, {term, term}, {*number, *number}) : std::nullopt;
    if (!total.has_value()) {
        return std::nullopt;
    }
    const k::Proposition claim = is_true(compared(k::FloatOp::FLe, type, term, term));
    const k::ProofTerm either = k::ProofTerm::implication_introduction(claim, supposed(0));
    return k::ProofTerm::disjunction_elimination(k::Proposition::disjunction(claim, claim), std::move(*total), either,
                                                 either);
}

std::optional<FloatDecision> FloatOrders::refute(const k::Term& atom) {
    const auto* operation = std::get_if<k::FloatPrim>(&atom.node);
    if (operation == nullptr || (operation->op != k::FloatOp::FLt && operation->op != k::FloatOp::FLe) ||
        operation->arguments.size() != 2) {
        return std::nullopt;
    }
    const k::Type& type = operation->type;
    const k::Term& lhs = operation->arguments[0];
    const k::Term& rhs = operation->arguments[1];
    // `atom` is false where `rhs` comes first: with it, it gives `lhs < lhs`.
    const bool strict = operation->op == k::FloatOp::FLe;
    std::optional<Order> reversed = path(rhs, lhs, strict, type);
    if (!reversed.has_value()) {
        return std::nullopt;
    }
    const k::Proposition given =
        is_true(compared(reversed->strict ? k::FloatOp::FLt : k::FloatOp::FLe, type, rhs, lhs));
    const std::uint32_t joining = strict ? kLeLt : (reversed->strict ? kLtLt : kLtLe);
    const k::Term itself = compared(k::FloatOp::FLt, type, lhs, lhs);
    std::optional<k::ProofTerm> holds = lemmas_.apply(joining, type, {lhs, rhs, lhs}, {supposed(0), supposed(1)});
    std::optional<k::ProofTerm> fails = lemmas_.apply(kIrreflexive, type, {lhs}, {});
    if (!holds.has_value() || !fails.has_value()) {
        return std::nullopt;
    }
    return decided(
        atom, false,
        refuted_by(given, std::move(reversed->evidence), atom, itself, std::move(*holds), std::move(*fails)));
}

std::optional<FloatDecision> FloatOrders::decide(const k::Term& atom) {
    if (!is_float_test(atom)) {
        return std::nullopt;
    }
    const auto& operation = std::get<k::FloatPrim>(atom.node);
    const k::Type& type = operation.type;
    if (operation.arguments.size() != 2) {
        return classify(atom);
    }
    const k::Term& lhs = operation.arguments[0];
    const k::Term& rhs = operation.arguments[1];
    switch (operation.op) {
        case k::FloatOp::FLt:
            if (lhs == rhs) {
                return decided(atom, false, lemmas_.apply(kIrreflexive, type, {lhs}, {}));
            }
            if (std::optional<Order> ordered = path(lhs, rhs, true, type)) {
                return decided(atom, true, std::move(ordered->evidence));
            }
            return refute(atom);
        case k::FloatOp::FLe:
            if (lhs == rhs) {
                if (std::optional<FloatDecision> itself = decided(atom, true, equals_itself_at_most(lhs, type))) {
                    return itself;
                }
            }
            if (std::optional<Order> ordered = path(lhs, rhs, false, type)) {
                return decided(atom, true,
                               ordered->strict
                                   ? lemmas_.apply(kLtToLe, type, {lhs, rhs}, {std::move(ordered->evidence)})
                                   : std::optional{std::move(ordered->evidence)});
            }
            return refute(atom);
        case k::FloatOp::FEq: {
            if (lhs == rhs) {
                if (auto number = not_nan(lhs, type)) {
                    return decided(atom, true, lemmas_.apply(rows::feq_refl, type, {lhs}, {std::move(*number)}));
                }
            }
            if (std::optional<Order> ordered = path(lhs, rhs, true, type)) {
                return decided(atom, false,
                               lemmas_.apply(kLessDiffers, type, {lhs, rhs}, {std::move(ordered->evidence)}));
            }
            if (std::optional<Order> ordered = path(rhs, lhs, true, type)) {
                return decided(atom, false,
                               lemmas_.apply(kGreaterDiff, type, {rhs, lhs}, {std::move(ordered->evidence)}));
            }
            const auto weak = [&](const k::Term& a, const k::Term& b) -> std::optional<k::ProofTerm> {
                auto ordered = path(a, b, false, type);
                if (!ordered) {
                    return std::nullopt;
                }
                return ordered->strict ? lemmas_.apply(kLtToLe, type, {a, b}, {std::move(ordered->evidence)})
                                       : std::optional{std::move(ordered->evidence)};
            };
            if (auto forward = weak(lhs, rhs)) {
                if (auto backward = weak(rhs, lhs)) {
                    return decided(atom, true,
                                   lemmas_.apply(rows::fle_antisym, type, {lhs, rhs},
                                                 {std::move(*forward), std::move(*backward)}));
                }
            }
            const auto reverse = compared(k::FloatOp::FEq, type, rhs, lhs);
            const auto found = std::ranges::find(premises_, is_false(reverse), &FloatPremises::value_type::first);
            if (found != premises_.end()) {
                if (auto holds = lemmas_.apply(rows::feq_sym, type, {lhs, rhs}, {supposed(0)})) {
                    return decided(
                        atom, false,
                        refuted_by(found->first, found->second, atom, reverse, std::move(*holds), supposed(1)));
                }
            }
            return std::nullopt;
        }
        default:
            return std::nullopt;
    }
}

std::optional<FloatDecision> FloatOrders::classify(const k::Term& atom) {
    const auto* operation = std::get_if<k::FloatPrim>(&atom.node);
    if (operation == nullptr || operation->arguments.size() != 1) {
        return std::nullopt;
    }
    const k::Type& type = operation->type;
    const k::Term& operand = operation->arguments.front();
    const auto* negated = std::get_if<k::FloatPrim>(&operand.node);
    if (negated != nullptr && negated->op == k::FloatOp::FNeg && negated->type == type) {
        const std::optional<std::uint32_t> row = operation->op == k::FloatOp::IsNan      ? std::optional{kNegNan}
                                                 : operation->op == k::FloatOp::IsInf    ? std::optional{kNegInf}
                                                 : operation->op == k::FloatOp::IsFinite ? std::optional{kNegFinite}
                                                                                         : std::nullopt;
        std::optional<k::ProofTerm> same =
            row.has_value() ? lemmas_.apply(*row, type, negated->arguments, {}) : std::nullopt;
        if (!same.has_value()) {
            return std::nullopt;
        }
        return FloatDecision{atom, float_operation(operation->op, type, negated->arguments.front()), std::move(*same)};
    }
    if (operation->op == k::FloatOp::IsNan) {
        return decided(atom, false, not_nan(operand, type));
    }
    if (operation->op == k::FloatOp::IsInf) {
        const k::Proposition finite = is_true(float_operation(k::FloatOp::IsFinite, type, operand));
        const auto stated = std::ranges::find(premises_, finite, &FloatPremises::value_type::first);
        return stated == premises_.end()
                   ? std::nullopt
                   : decided(atom, false, lemmas_.apply(kNotInf, type, {operand}, {stated->second}));
    }
    return std::nullopt;
}

} // namespace cppl::automation
