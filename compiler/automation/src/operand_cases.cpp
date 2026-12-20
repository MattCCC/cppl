#include "arithmetic_prover.hpp"
#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "evidence_size.hpp"
#include "lemma_rows.hpp"
#include "nonlinear.hpp"
#include "nonlinear_detail.hpp"
#include "quotients.hpp"
#include "relevance.hpp"
#include "selections.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <ranges>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation::detail {
namespace {

// Collect the operands that would make an opaque operation linear or
// computable if its value were known. Prefer the divisor over a dividend.
// An integral promotion need not itself occur in the interval system.
struct Candidates {
    std::vector<k::Term> values;
    std::vector<k::Term> signs;
    std::vector<k::Term> quotients;
    std::size_t remaining = 2048;

    static void offer(std::vector<k::Term>& into, const k::Term& term) {
        if (into.size() < 8 && !std::holds_alternative<k::Literal>(term.node) && !std::ranges::contains(into, term)) {
            into.push_back(term);
        }
    }

    bool visit(const k::Term& term, unsigned depth) {
        if (depth >= 128 || remaining == 0) {
            return false;
        }
        --remaining;
        if (const auto* op = std::get_if<k::Prim>(&term.node)) {
            const auto& args = op->arguments;
            if (args.size() == 2 && (op->op == k::PrimOp::Quotient || op->op == k::PrimOp::Remainder)) {
                offer(values, args[1]);
                if (op->op == k::PrimOp::Quotient && !std::holds_alternative<k::Literal>(args[1].node)) {
                    offer(quotients, term);
                }
            } else if (args.size() == 2 && (op->op == k::PrimOp::MulWrap || op->op == k::PrimOp::MulFits)) {
                for (const auto& factor : args) {
                    offer(values, factor);
                    if (k::is_unbounded(op->type)) {
                        offer(signs, factor);
                    }
                }
            } else if (args.size() == 1 && op->op == k::PrimOp::Convert) {
                offer(values, args.front());
            }
        } else if (const auto* fp = std::get_if<k::FloatPrim>(&term.node);
                   fp && fp->op == k::FloatOp::FOfInt && fp->arguments.size() == 1) {
            offer(values, fp->arguments.front());
        }
        return std::visit(
            [&](const auto& node) {
                if constexpr (requires { node.arguments; }) {
                    for (const auto& argument : node.arguments) {
                        if (!visit(argument, depth + 1)) {
                            return false;
                        }
                    }
                }
                return true;
            },
            term.node);
    }
};

// Quotient and remainder terms share the same reconstruction identity.
// A remainder alone can require the quotient that does not occur in the goal.
struct DivisionSearch {
    static constexpr auto z = k::kMathInteger;
    std::vector<k::Term> quotients;
    std::vector<k::Term> multipliers;
    std::size_t remaining = 512;

    bool visit(const k::Term& term, unsigned depth) {
        if (depth >= 64 || remaining == 0)
            return false;
        --remaining;
        const auto* op = std::get_if<k::Prim>(&term.node);
        if (!op)
            return true;
        const auto& args = op->arguments;
        if (op->type == z && args.size() == 2) {
            if ((op->op == k::PrimOp::Quotient || op->op == k::PrimOp::Remainder) &&
                !std::holds_alternative<k::Literal>(args[1].node)) {
                Candidates::offer(quotients, k::Term::primitive(k::PrimOp::Quotient, z, args));
            }
            if (op->op == k::PrimOp::MulWrap)
                Candidates::offer(multipliers, term);
        }
        for (const auto& arg : args) {
            if (!visit(arg, depth + 1))
                return false;
        }
        return true;
    }

    bool visit(const k::Eq& eq) {
        return visit(eq.lhs, 0) && visit(eq.rhs, 0);
    }

    // The difference in the requested equality or order is the first
    // candidate. The sign of a quotient or its distance from a factor
    // in the dividend can instead determine a comparison of remainders.
    std::vector<k::Term> gaps(const k::Eq& eq, const k::Term& q) const {
        std::vector<k::Term> result;
        if (eq.type == k::Type{z}) {
            Candidates::offer(result, minus(z, eq.lhs, eq.rhs));
        } else if (const auto* comparison = std::get_if<k::Prim>(&eq.lhs.node); comparison && comparison->type == z &&
                                                                                k::is_comparison(comparison->op) &&
                                                                                comparison->arguments.size() == 2) {
            Candidates::offer(result, minus(z, comparison->arguments[0], comparison->arguments[1]));
        }
        const auto& args = std::get<k::Prim>(q.node).arguments;
        Candidates::offer(result, q);
        if (args[0] == args[1])
            Candidates::offer(result, minus(z, q, literal(z, 1)));
        for (const auto& other : quotients) {
            if (other == q)
                continue;
            Candidates::offer(result, minus(z, q, other));
            const auto& input = std::get<k::Prim>(other.node).arguments;
            if (args[1] == other && args[0] == input[0])
                Candidates::offer(result, minus(z, q, input[1]));
            const auto* op = std::get_if<k::Prim>(&args.front().node);
            if (!op || op->op != k::PrimOp::MulWrap || op->arguments.size() != 2 || input[1] != args[1])
                continue;
            for (std::size_t i = 0; i < 2; ++i) {
                if (op->arguments[i] == input.front())
                    Candidates::offer(result, minus(z, q, times(z, other, op->arguments[1 - i])));
            }
        }
        for (const auto& product : multipliers) {
            const auto& factors = std::get<k::Prim>(product.node).arguments;
            for (std::size_t i = 0; i < 2; ++i) {
                if (factors[i] == args[1])
                    Candidates::offer(result, minus(z, q, factors[1 - i]));
            }
        }
        return result;
    }
};

// Recognize a common factor on either side. The other product may
// have reduced to the common factor itself or to zero.
std::optional<std::pair<k::Term, k::Term>> product_factors(const k::Eq& equality) {
    constexpr auto z = k::kMathInteger;
    const auto product = [](const k::Term& term) {
        const auto* op = std::get_if<k::Prim>(&term.node);
        return op && op->op == k::PrimOp::MulWrap && op->type == k::kMathInteger && op->arguments.size() == 2 ? op
                                                                                                              : nullptr;
    };
    for (const bool reverse : {false, true}) {
        const auto* lhs = product(reverse ? equality.rhs : equality.lhs);
        if (!lhs)
            continue;
        const auto& rhs = reverse ? equality.lhs : equality.rhs;
        for (std::size_t i = 0; i < 2; ++i) {
            const auto& c = lhs->arguments[i];
            const auto& a = lhs->arguments[1 - i];
            if (rhs == c)
                return std::pair{c, minus(z, a, literal(z, 1))};
            if (rhs == literal(z, 0))
                return std::pair{c, a};
            if (const auto* other = product(rhs)) {
                for (std::size_t j = 0; j < 2; ++j) {
                    if (other->arguments[j] == c)
                        return std::pair{c, minus(z, a, other->arguments[1 - j])};
                }
            }
        }
    }
    return std::nullopt;
}

} // namespace

// Introduce a derived equality by an explicit cut. Any branch built
// below it sees the updated hypothesis indices for its entire lifetime.
std::optional<k::ProofTerm> Prover::with_equality(const k::Proposition& goal, std::optional<GroundInstance> fact,
                                                  const Branch& use, EvidenceBudget& kept) {
    if (!fact || !std::holds_alternative<k::Eq>(fact->proposition.node))
        return std::nullopt;
    auto body = under_premise(fact->proposition, use);
    if (!body || !kept.take(evidence_size(fact->evidence, kMaxKeptEvidence + 1)) ||
        !kept.take(evidence_size(*body, kMaxKeptEvidence + 1)))
        return std::nullopt;
    return k::ProofTerm::implication_elimination(k::Proposition::implication(fact->proposition, goal), std::move(*body),
                                                 std::move(fact->evidence));
}

// SPEC: EQ-007, CXXTYPE-011. Expand each remainder with its own
// reconstruction identity. The quotient of the resulting polynomial
// by the common variable is a search hint. Replaying all substitutions
// and checking the final product by reflexivity establishes divisibility.
std::optional<GroundInstance> Prover::remainder_multiple(const k::Eq& eq, const std::vector<k::Term>& quotients) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    if (quotients.empty())
        return std::nullopt;
    const auto& d = std::get<k::Prim>(quotients.front().node).arguments[1];
    if (eq.type != type || !std::holds_alternative<k::Var>(d.node))
        return std::nullopt;
    const auto delta = minus(z, eq.lhs, eq.rhs);
    const auto zero = literal(z, 0);
    auto current = k::Proposition::equality(type, delta, zero);
    std::vector<Rewrite> steps;
    for (const auto& q : quotients) {
        const auto& args = std::get<k::Prim>(q.node).arguments;
        if (args[1] != d)
            return std::nullopt;
        auto rem = k::Term::primitive(k::PrimOp::Remainder, z, args);
        auto motive = obligations::rewrite_context(current, rem);
        if (!motive)
            continue;
        auto value = minus(z, args[0], times(z, d, q));
        if (!can_instantiate(*motive, value))
            return std::nullopt;
        auto proof = by_arithmetic(k::Proposition::equality(type, rem, value));
        if (!proof)
            return std::nullopt;
        current = k::instantiate(*motive, value);
        if (proposition_size(current, 2048) >= 2048)
            return std::nullopt;
        steps.push_back({{type, std::move(rem), std::move(value), std::move(*proof)}, std::move(*motive)});
    }
    if (steps.empty())
        return std::nullopt;
    const auto& expanded = std::get<k::Eq>(current.node).lhs;
    const auto normal = k::normalize(context_, expanded, k::CoreLimits{});
    if (!normal)
        return std::nullopt;
    auto poly = k::polynomial(*normal, z, k::CoreLimits{});
    if (!poly || poly->constant != 0 || poly->monomials.empty() || poly->monomials.size() > 16)
        return std::nullopt;
    for (auto& mono : poly->monomials) {
        auto factor = std::ranges::find(mono.factors, d);
        if (factor == mono.factors.end())
            return std::nullopt;
        mono.factors.erase(factor);
        if (mono.factors.empty())
            poly->constant = mono.coefficient;
    }
    std::erase_if(poly->monomials, [](const auto& mono) { return mono.factors.empty(); });
    const auto product = times(z, d, k::render(*poly));
    if (!definitional(k::Proposition::equality(type, expanded, product)))
        return std::nullopt;
    auto proof = k::ProofTerm::reflexivity();
    for (auto& step : steps | std::views::reverse) {
        std::get<k::Eq>(step.motive.node).rhs = k::shift(product, 1);
        auto& equal = step.equality;
        proof = k::ProofTerm::equality_elimination(type, std::move(equal.lhs), std::move(equal.rhs),
                                                   std::move(step.motive), std::move(equal.evidence), std::move(proof));
    }
    return GroundInstance{k::Proposition::equality(type, delta, product), std::move(proof)};
}

// SPEC: EQ-007. Multiplication transports a proved zero even when its
// expanded polynomial contains products that linear arithmetic treats as opaque.
std::optional<GroundInstance> Prover::scaled_zero(const k::Term& value, const k::Term& factor) {
    constexpr auto z = k::kMathInteger;
    const auto zero = literal(z, 0);
    const auto equation = k::Proposition::equality(k::Type{z}, value, zero);
    auto equal = by_assumption(equation);
    if (!equal)
        equal = by_arithmetic(equation);
    if (!equal)
        return std::nullopt;
    const auto motive = k::Proposition::equality(k::Type{z}, times(z, variable(0), k::shift(factor, 1)), zero);
    auto proof = k::ProofTerm::equality_elimination(k::Type{z}, value, zero, motive, std::move(*equal),
                                                    k::ProofTerm::reflexivity());
    return GroundInstance{k::instantiate(motive, value), std::move(proof)};
}

// A quotient can be the dividend of a second division. Establish its
// sign from the first reconstruction before using any remainder bounds
// of the second. For q < 0 and d >= 0, d*(-q-1) >= 0.
std::optional<GroundInstance> Prover::quotient_sign(const k::Term& q, EvidenceBudget& kept) {
    constexpr auto z = k::kMathInteger;
    const auto zero = literal(z, 0);
    const auto sign = k::Term::primitive(k::PrimOp::LessEqual, z, {zero, q});
    const auto goal = k::predicate(sign, true);
    const auto close = [&] {
        return by_arithmetic(goal);
    };
    const auto negative = [&]() -> std::optional<k::ProofTerm> {
        Lemmas lemmas(refuter_);
        const auto* lemma = lemmas.natural_product();
        if (!lemma)
            return std::nullopt;
        const auto& d = std::get<k::Prim>(q.node).arguments[1];
        auto bound = instance_of(lemma->statement, lemma->proof, {d, minus(z, literal(z, -1), q)});
        return with_equality(goal, std::move(bound), close, kept);
    };
    auto proof = branches(goal, sign, close, negative);
    if (!proof)
        return std::nullopt;
    return GroundInstance{goal, std::move(*proof)};
}

// SPEC: EQ-007, CXXTYPE-011. Transport x = q*d + r through
// multiplication by c. Both c*r >= 0 and c*(d-1-r) >= 0 need their
// own proofs. If r is zero, transport that equality as well.
std::optional<k::ProofTerm> Prover::with_scaled_division(const k::Proposition& goal, const k::Term& q, const k::Term& c,
                                                         const Branch& use, EvidenceBudget& kept) {
    constexpr auto z = k::kMathInteger;
    const auto& args = std::get<k::Prim>(q.node).arguments;
    const auto& d = args[1];
    const auto r = k::Term::primitive(k::PrimOp::Remainder, z, args);
    Lemmas lemmas(refuter_);
    const auto lower = [&](const k::Term& factor, const k::Term& value, const Branch& next) {
        const auto* lemma = lemmas.natural_product();
        if (lemma) {
            auto bound = instance_of(lemma->statement, lemma->proof, {factor, value});
            if (bound && std::holds_alternative<k::Eq>(bound->proposition.node))
                return with_equality(goal, std::move(bound), next, kept);
        }
        return next();
    };
    const auto bounds = [&] {
        if (auto exact = scaled_zero(r, c))
            return with_equality(goal, std::move(exact), use, kept);
        // A nonzero scaled remainder rules out r = 0 by transport.
        // Lower bounds on c*r alone cannot give this implication.
        const auto* eq = std::get_if<k::Eq>(&goal.node);
        const auto* test = eq ? std::get_if<k::Prim>(&eq->lhs.node) : nullptr;
        if (test && test->op == k::PrimOp::Equal && test->type == z && eq->rhs == literal(k::kBoolean, 0) &&
            std::ranges::contains(test->arguments, r)) {
            const auto empty = k::Term::primitive(k::PrimOp::Equal, z, {r, literal(z, 0)});
            const auto exact = [&] {
                return with_equality(goal, scaled_zero(r, c), use, kept);
            };
            if (auto proof = branches(goal, empty, exact, [&] { return by_arithmetic(goal); }))
                return proof;
        }
        const auto one = literal(z, 1);
        const auto first = by_arithmetic(at_most(z, one, c)) ? minus(z, c, one) : c;
        return lower(first, r, [&] { return lower(c, minus(z, minus(z, d, one), r), use); });
    };
    const auto delta = minus(z, minus(z, args[0], times(z, q, d)), r);
    return with_equality(goal, scaled_zero(delta, c), bounds, kept);
}

// SPEC: CXXTYPE-011, INDUCT-001. A nonzero integer gap
// multiplied by a positive d has magnitude at least d.
std::optional<k::ProofTerm> Prover::prove_gap(const k::Proposition& goal, const k::Term& d, const k::Term& gap,
                                              EvidenceBudget& kept) {
    if (division_gaps_ >= kMaxDivisionGaps)
        return std::nullopt;
    ++division_gaps_;
    constexpr auto z = k::kMathInteger;
    const auto zero = literal(z, 0);
    const auto one = literal(z, 1);
    Lemmas lemmas(refuter_);
    const auto close = [&] {
        return by_arithmetic(goal);
    };
    const auto bound = [&](const k::Term& distance) -> std::optional<k::ProofTerm> {
        if (auto proof = close())
            return proof;
        const auto* lemma = lemmas.natural_product();
        if (!lemma)
            return std::nullopt;
        auto product = instance_of(lemma->statement, lemma->proof, {d, minus(z, distance, one)});
        return with_equality(goal, std::move(product), close, kept);
    };
    const auto equal = [&]() -> std::optional<k::ProofTerm> {
        if (auto proof = close())
            return proof;
        if (auto proof = equal_by_gap(goal, gap))
            return proof;
        return with_equality(goal, scaled_zero(gap, d), close, kept);
    };
    const auto positive = k::Term::primitive(k::PrimOp::Less, z, {zero, gap});
    const auto negative = k::Term::primitive(k::PrimOp::Less, z, {gap, zero});
    return branches(
        goal, positive, [&] { return bound(gap); },
        [&] { return branches(goal, negative, [&] { return bound(minus(z, zero, gap)); }, equal); });
}

// SPEC: CXXTYPE-011, PROOF-002. Reconstruct the dividend from the
// quotient and remainder and use the same identities in all branches.
std::optional<k::ProofTerm> Prover::by_division_order(const k::Proposition& goal) {
    constexpr auto z = k::kMathInteger;
    // Two outer remainders and two reduced operands of a binary operation.
    constexpr std::size_t max_identities = 4;
    const auto* eq = std::get_if<k::Eq>(&goal.node);
    if (!eq || induction_at_ || division_gaps_ >= kMaxDivisionGaps ||
        (eq->type != k::Type{z} && eq->type != k::Type{k::kBoolean}))
        return std::nullopt;
    if (eq->type == k::Type{z}) {
        if (auto proof = by_reduced_quotient(goal))
            return proof;
    }
    DivisionSearch search;
    if (!search.visit(*eq))
        return std::nullopt;
    const auto known = facts();
    for (const auto& fact : *known) {
        const auto* premise = std::get_if<k::Eq>(&fact.proposition.node);
        if (premise && !search.visit(*premise))
            return std::nullopt;
    }
    if (search.quotients.size() > max_identities ||
        (search.quotients.empty() && (eq->type != k::Type{z} || search.multipliers.size() < 2)))
        return std::nullopt;
    const auto zero = literal(z, 0);
    const auto one = literal(z, 1);
    Lemmas lemmas(refuter_);
    EvidenceBudget kept{kMaxKeptEvidence};
    const auto close = [&] {
        return by_arithmetic(goal);
    };
    const auto compare = [&](const k::Term& d, const k::Term& gap) {
        return prove_gap(goal, d, gap, kept);
    };
    // Two candidate decompositions of a dividend may be given as
    // products with offsets. Their uniqueness needs no division terms.
    if (search.quotients.empty()) {
        for (const auto& first : search.multipliers) {
            for (const auto& second : search.multipliers) {
                if (first == second)
                    continue;
                auto pair = product_factors(k::Eq{k::Type{z}, first, second});
                if (!pair || !by_arithmetic(at_most(z, one, pair->first)))
                    continue;
                if (auto proof = compare(pair->first, pair->second))
                    return proof;
            }
        }
        return std::nullopt;
    }
    const auto attempt = [&]() -> std::optional<k::ProofTerm> {
        if (auto proof = close())
            return proof;
        if (auto proof = by_division_signs(goal, search.quotients, kept))
            return proof;
        if (auto proof = compose_divisions(goal, search.quotients, kept))
            return proof;
        // The carry in a sum or difference is shared across all three
        // remainders. Try it first, regardless of which one is requested.
        if (search.quotients.size() >= 2) {
            for (const auto& q : search.quotients) {
                const auto& args = std::get<k::Prim>(q.node).arguments;
                const auto* sum = std::get_if<k::Prim>(&args.front().node);
                if (!sum || (sum->op != k::PrimOp::AddWrap && sum->op != k::PrimOp::SubWrap) ||
                    sum->arguments.size() != 2)
                    continue;
                const auto first = k::Term::primitive(k::PrimOp::Quotient, z, {sum->arguments[0], args[1]});
                const auto second = k::Term::primitive(k::PrimOp::Quotient, z, {sum->arguments[1], args[1]});
                if (!std::ranges::contains(search.quotients, first) || !std::ranges::contains(search.quotients, second))
                    continue;
                const auto gap = minus(z, q, k::Term::primitive(sum->op, z, {first, second}));
                if (auto proof = compare(args[1], gap))
                    return proof;
            }
        }
        if (search.quotients.size() > 1) {
            if (auto multiple = remainder_multiple(*eq, search.quotients)) {
                const auto& product = std::get<k::Eq>(multiple->proposition.node).rhs;
                const auto factors = std::get<k::Prim>(product.node).arguments;
                if (auto proof =
                        with_equality(goal, std::move(multiple), [&] { return compare(factors[0], factors[1]); }, kept))
                    return proof;
            }
        }
        for (const auto& q : search.quotients) {
            const auto& d = std::get<k::Prim>(q.node).arguments[1];
            for (const auto& gap : search.gaps(*eq, q)) {
                if (auto proof = compare(d, gap))
                    return proof;
            }
        }
        return std::nullopt;
    };
    // Align a pair of divisors, or a pair of dividends. For nested
    // division, the outer reconstruction is the one to scale.
    const auto scaled = [&]() -> std::optional<k::ProofTerm> {
        std::size_t trials = 0;
        for (const bool nested : {true, false}) {
            for (const auto& q : search.quotients) {
                const auto& args = std::get<k::Prim>(q.node).arguments;
                if (std::ranges::contains(search.quotients, args.front()) != nested)
                    continue;
                for (const auto& other : search.quotients) {
                    if (q == other || trials >= 2)
                        continue;
                    const auto& target = std::get<k::Prim>(other.node).arguments;
                    for (const std::size_t side : {std::size_t{1}, std::size_t{0}}) {
                        const auto* product = std::get_if<k::Prim>(&target[side].node);
                        if (!product || product->op != k::PrimOp::MulWrap || product->arguments.size() != 2 ||
                            !std::ranges::contains(product->arguments, args[side]))
                            continue;
                        ++trials;
                        const auto& c = product->arguments[product->arguments.front() == args[side] ? 1 : 0];
                        // When both operands are scaled by c, compare
                        // the quotients using the larger reconstruction
                        // before considering unrelated differences.
                        const auto aligned = [&]() -> std::optional<k::ProofTerm> {
                            if (side == 1 && (target[0] == times(z, args[0], c) || target[0] == times(z, c, args[0]))) {
                                if (auto proof = compare(target[1], minus(z, other, q)))
                                    return proof;
                            }
                            return attempt();
                        };
                        if (auto proof = with_scaled_division(goal, q, c, aligned, kept))
                            return proof;
                        break;
                    }
                }
            }
        }
        return attempt();
    };
    const auto quotient_signs = [&](auto&& self, std::size_t i) -> std::optional<k::ProofTerm> {
        while (i < search.quotients.size()) {
            const auto& q = search.quotients[i++];
            const auto& args = std::get<k::Prim>(q.node).arguments;
            const auto& divisor = args[1];
            // A zero dividend forces q = 0 for a positive divisor.
            // Resolve this before exploring any nested division by q.
            if (by_arithmetic(k::Proposition::equality(k::Type{z}, args[0], zero)) &&
                by_arithmetic(at_most(z, one, divisor))) {
                if (auto proof = compare(divisor, q))
                    return proof;
            }
            if (auto zero_product = scaled_zero(q, divisor)) {
                if (auto proof = with_equality(goal, std::move(zero_product), close, kept))
                    return proof;
            }
            const bool nested = std::ranges::any_of(search.quotients, [&](const k::Term& other) {
                return std::ranges::contains(std::get<k::Prim>(other.node).arguments, q);
            });
            if (nested && !by_arithmetic(at_most(z, zero, q))) {
                if (auto sign = quotient_sign(q, kept))
                    return with_equality(goal, std::move(sign), [&] { return self(self, i); }, kept);
            }
        }
        return scaled();
    };
    // A product can occur as either operand of a division. A
    // positive factor a gives the stronger (a-1)*b >= 0, so that
    // even a zero product can be related to its other factor.
    const auto signs = [&](auto&& self, std::size_t i) -> std::optional<k::ProofTerm> {
        while (i < search.multipliers.size()) {
            const auto& term = search.multipliers[i++];
            const auto& args = std::get<k::Prim>(term.node).arguments;
            for (std::size_t j = 0; j < 2; ++j) {
                if (auto fact = scaled_zero(args[j], args[1 - j]))
                    return with_equality(goal, std::move(fact), [&] { return self(self, i); }, kept);
            }
            if (by_arithmetic(at_most(z, zero, term)))
                continue;
            const auto* lemma = lemmas.natural_product();
            if (!lemma)
                break;
            auto factors = args;
            for (auto& factor : factors) {
                if (by_arithmetic(at_most(z, one, factor)))
                    factor = minus(z, factor, one);
            }
            auto fact = instance_of(lemma->statement, lemma->proof, factors);
            if (fact && std::holds_alternative<k::Eq>(fact->proposition.node))
                return with_equality(goal, std::move(fact), [&] { return self(self, i); }, kept);
        }
        return quotient_signs(quotient_signs, 0);
    };
    const std::vector<k::Type> types{k::Type{z}};
    const auto identity = k::int_row(rows::quot_rem, types);
    if (!identity)
        return std::nullopt;
    const auto reconstruct = [&](auto&& self, std::size_t i) -> std::optional<k::ProofTerm> {
        if (i == search.quotients.size())
            return signs(signs, 0);
        const auto& args = std::get<k::Prim>(search.quotients[i].node).arguments;
        auto fact = instance_of(*identity, k::ProofTerm::int_fact(rows::quot_rem, types), args);
        return with_equality(goal, std::move(fact), [&] { return self(self, i + 1); }, kept);
    };
    return reconstruct(reconstruct, 0);
}

// SPEC: CXXTYPE-005, PROOF-002, INDUCT-001. A premise c*a = c*b
// suggests two factors c and a-b whose product is zero. The search
// never assumes this factorization. Each branch has to close from the
// original premise and an instance of the checked natural product lemma.
std::optional<k::ProofTerm> Prover::by_product_cancellation(const k::Proposition& goal) {
    constexpr auto z = k::kMathInteger;
    constexpr std::size_t max_attempts = 12;
    if (induction_at_ || operand_depth_ != 0 || cancellation_attempts_ >= max_attempts ||
        (!std::holds_alternative<k::Or>(goal.node) && !std::holds_alternative<k::Eq>(goal.node)))
        return std::nullopt;
    const auto zero = literal(z, 0);
    const auto one = literal(z, 1);
    Lemmas lemmas(refuter_);
    EvidenceBudget kept{kMaxKeptEvidence};
    const auto with_magnitude = [&](const k::Term& value, const auto& use) {
        const auto sign = k::Term::primitive(k::PrimOp::LessEqual, z, {zero, value});
        return branches(goal, sign, [&] { return use(value); }, [&] { return use(minus(z, zero, value)); });
    };
    // With |factor| >= 1, (|factor|-1)*|other| >= 0. Polynomial
    // normalization and linear arithmetic must close all four signs.
    const auto finish = [&]() -> std::optional<k::ProofTerm> {
        if (auto proof = discharged(goal))
            return proof;
        const auto* eq = std::get_if<k::Eq>(&goal.node);
        if (!eq || eq->type != k::Type{z})
            return std::nullopt;
        for (const auto* side : {&eq->lhs, &eq->rhs}) {
            const auto* op = std::get_if<k::Prim>(&side->node);
            if (!op || op->op != k::PrimOp::MulWrap || op->type != z || op->arguments.size() != 2)
                continue;
            for (std::size_t i = 0; i < 2; ++i) {
                auto fact = scaled_zero(op->arguments[i], op->arguments[1 - i]);
                if (auto proof = with_equality(goal, std::move(fact), [&] { return by_arithmetic(goal); }, kept))
                    return proof;
            }
        }
        return std::nullopt;
    };
    const auto close = [&](const k::Term& magnitude, const k::Term& distance) -> std::optional<k::ProofTerm> {
        const auto* lemma = lemmas.natural_product();
        if (!lemma)
            return std::nullopt;
        auto bound = instance_of(lemma->statement, lemma->proof, {minus(z, magnitude, one), distance});
        return with_equality(goal, std::move(bound), finish, kept);
    };
    const auto known = facts();
    for (const auto& fact : *known) {
        const auto* eq = std::get_if<k::Eq>(&fact.proposition.node);
        if (!eq || eq->type != k::Type{z} || proposition_size(fact.proposition, 256) >= 256)
            continue;
        const auto is_product = [](const k::Term& term) {
            const auto* op = std::get_if<k::Prim>(&term.node);
            return op && op->op == k::PrimOp::MulWrap;
        };
        if (!is_product(eq->lhs) && !is_product(eq->rhs))
            continue;
        auto pair = product_factors(*eq);
        // A source zero may still carry an explicit exact conversion.
        // Test the normalized value, retaining the original hypothesis.
        if (!pair) {
            const bool left = is_product(eq->lhs);
            const auto normalized = k::normalize(context_, left ? eq->rhs : eq->lhs, k::CoreLimits{});
            if (normalized && *normalized == zero)
                pair = product_factors(k::Eq{eq->type, left ? eq->lhs : eq->rhs, zero});
        }
        if (!pair) {
            // A positive product bounds its factors once both are
            // positive. The other sign cases must contradict the
            // premises or establish the same requested equality.
            if (!std::holds_alternative<k::Eq>(goal.node))
                continue;
            for (const auto* side : {&eq->lhs, &eq->rhs}) {
                const auto* op = std::get_if<k::Prim>(&side->node);
                if (!op || op->op != k::PrimOp::MulWrap || op->type != z || op->arguments.size() != 2 ||
                    (!named_by(goal, op->arguments[0]) && !named_by(goal, op->arguments[1])))
                    continue;
                if (++cancellation_attempts_ > max_attempts)
                    return std::nullopt;
                if (!by_arithmetic(at_most(z, one, *side)))
                    continue;
                const auto positive = [&](const k::Term& x) {
                    return k::Term::primitive(k::PrimOp::Less, z, {zero, x});
                };
                const auto leaf = [&]() -> std::optional<k::ProofTerm> {
                    for (std::size_t i = 0; i < 2; ++i) {
                        if (auto vanishes = scaled_zero(op->arguments[i], op->arguments[1 - i]))
                            return with_equality(goal, std::move(vanishes), [&] { return by_arithmetic(goal); }, kept);
                    }
                    return nonlinear_evidence(refuter_, binders_, *facts(), goal);
                };
                const auto next = [&] {
                    return branches(goal, positive(op->arguments[1]), leaf, leaf);
                };
                if (auto proof = branches(goal, positive(op->arguments[0]), next, next))
                    return proof;
            }
            continue;
        }
        for (const bool swap : {false, true}) {
            if (++cancellation_attempts_ > max_attempts)
                return std::nullopt;
            const auto& factor = swap ? pair->second : pair->first;
            const auto& other = swap ? pair->first : pair->second;
            const auto is_zero = k::Term::primitive(k::PrimOp::Equal, z, {factor, zero});
            const auto nonzero = [&] {
                return with_magnitude(factor, [&](const k::Term& magnitude) {
                    return with_magnitude(other, [&](const k::Term& distance) { return close(magnitude, distance); });
                });
            };
            auto proof =
                by_arithmetic(k::predicate(is_zero, false)) ? nonzero() : branches(goal, is_zero, finish, nonzero);
            if (proof)
                return proof;
        }
    }
    return std::nullopt;
}

// SPEC: EQ-007, PROOF-002. A product in a premise is opaque to
// linear arithmetic. When a factor vanishes, transport that premise
// along a proven equality and ask for an arithmetic contradiction.
std::optional<k::ProofTerm> Prover::by_zero_factor(const k::Proposition& goal) {
    constexpr std::size_t max_attempts = 16;
    if (!std::holds_alternative<k::Eq>(goal.node) || operand_depth_ > 0 || operand_branches_ >= max_attempts)
        return std::nullopt;
    const auto known = facts();
    const auto z = k::kMathInteger;
    const auto zero = k::Term::literal(z, 0);
    Candidates candidates;
    for (const auto& fact : *known) {
        const auto* premise = std::get_if<k::Eq>(&fact.proposition.node);
        if (!premise || !candidates.visit(premise->lhs, 0) || !candidates.visit(premise->rhs, 0))
            break;
        for (const auto& factor : candidates.signs) {
            if (operand_branches_ >= max_attempts || !named_by(goal, factor))
                continue;
            auto motive = obligations::rewrite_context(fact.proposition, factor);
            if (!motive || !can_instantiate(*motive, zero))
                continue;
            ++operand_branches_;
            const auto closed = [&]() -> std::optional<k::ProofTerm> {
                auto equal = by_arithmetic(k::Proposition::equality(k::Type{z}, zero, factor));
                if (!equal)
                    return std::nullopt;
                // Introducing the branch moved all hypothesis indices.
                // Obtain the premise again at its current depth.
                auto stated = by_assumption(fact.proposition);
                if (!stated)
                    return std::nullopt;
                auto product = k::instantiate(*motive, zero);
                auto evidence = k::ProofTerm::equality_elimination(k::Type{z}, zero, factor, *motive, std::move(*equal),
                                                                   std::move(*stated));
                auto contradiction = by_arithmetic(k::Proposition::falsity(),
                                                   {{std::move(product), k::Box<k::ProofTerm>{std::move(evidence)}}});
                if (!contradiction)
                    return std::nullopt;
                return k::ProofTerm::falsity_elimination(std::move(*contradiction));
            };
            const auto test = k::Term::primitive(k::PrimOp::Equal, z, {factor, zero});
            ++operand_depth_;
            auto proof = branches(goal, test, closed, [&] { return prove(goal); });
            --operand_depth_;
            if (proof)
                return proof;
        }
        candidates.signs.clear();
    }
    return std::nullopt;
}

// At a leaf of a shift's selection the path may determine the count of
// another shift, including one in a premise. Prove the singleton suggested
// by propagation before substituting it. One linear step must then close
// the leaf, without opening a second tree of count cases.
std::optional<k::ProofTerm> Prover::by_fixed_count(const k::Proposition& goal, const k::Term& count) {
    const auto known = facts();
    const auto next = selection_in(goal, counting_);
    const bool in_premise =
        std::ranges::any_of(*known, [](const auto& fact) { return concludes_with_selection(fact.proposition); });
    if (!next && !in_premise) {
        return std::nullopt;
    }
    std::vector<k::Term> counts{count};
    if (next && next->count && *next->count != count) {
        counts.push_back(*next->count);
    }
    for (const auto& range : operand_ranges(refuter_, binders_, *known, counts)) {
        if (range.low != range.high) {
            continue;
        }
        const k::Type type{range.type};
        const auto value = k::Term::literal(range.type, range.low);
        const auto motive = obligations::rewrite_context(goal, range.term);
        if (!motive && !in_premise) {
            continue;
        }
        auto equal = by_arithmetic(k::Proposition::equality(type, range.term, value));
        if (!equal || (motive && !can_instantiate(*motive, value))) {
            continue;
        }
        auto concrete = motive ? k::instantiate(*motive, value) : goal;
        auto proof = motive ? by_arithmetic(concrete) : std::nullopt;
        if (!proof && in_premise) {
            auto reversed = by_arithmetic(k::Proposition::equality(type, value, range.term));
            if (!reversed) {
                continue;
            }
            auto specialized = *known;
            EvidenceBudget kept{kMaxKeptEvidence};
            const auto cost = evidence_size(*reversed, kMaxKeptEvidence);
            for (auto& fact : specialized) {
                if (!concludes_with_selection(fact.proposition)) {
                    continue;
                }
                auto body = obligations::rewrite_context(fact.proposition, range.term);
                if (body && can_instantiate(*body, value)) {
                    if (!kept.take(cost)) {
                        return std::nullopt;
                    }
                    fact.proposition = k::instantiate(*body, value);
                    fact.evidence = k::Box<k::ProofTerm>{k::ProofTerm::equality_elimination(
                        type, value, range.term, std::move(*body), *reversed, *fact.evidence)};
                }
            }
            proof = by_arithmetic(concrete, specialized);
        }
        if (proof) {
            if (!motive) {
                return proof;
            }
            return k::ProofTerm::equality_elimination(type, range.term, value, *motive, std::move(*equal),
                                                      std::move(*proof));
        }
    }
    return std::nullopt;
}

std::optional<k::ProofTerm> Prover::branches(const k::Proposition& goal, const k::Term& condition, const Branch& yes,
                                             const Branch& no) {
    auto left = under_premise(k::predicate(condition, true), yes);
    if (!left) {
        return std::nullopt;
    }
    auto right = under_premise(k::predicate(condition, false), no);
    if (!right) {
        return std::nullopt;
    }
    return k::ProofTerm::conditional_elimination(k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1),
                                                 k::Term::literal(k::kBoolean, 0), k::shift(goal, 1), std::move(*left),
                                                 std::move(*right));
}

// An interval is a search hint. The end cases include everything outside
// it, so each leaf must prove the exact substitution it uses (EQ-007).
std::optional<k::ProofTerm> Prover::by_interval(const k::Proposition& goal, const OperandRange& range,
                                                EvidenceBudget& kept, std::size_t max_branches) {
    const auto motive = obligations::rewrite_context(goal, range.term);
    if (!motive) {
        return std::nullopt;
    }
    const auto divide = [&](auto&& self, Wide low, Wide high) -> std::optional<k::ProofTerm> {
        if (++operand_branches_ > max_branches) {
            return std::nullopt;
        }
        if (low != high) {
            const Wide mid = low + k::divide(high - low, 2);
            const auto condition =
                k::Term::primitive(k::PrimOp::LessEqual, range.type, {range.term, k::Term::literal(range.type, mid)});
            return branches(
                goal, condition, [&] { return self(self, low, mid); }, [&] { return self(self, mid + 1, high); });
        }
        const auto value = k::Term::literal(range.type, low);
        const k::Type type{range.type};
        auto equal = by_arithmetic(k::Proposition::equality(type, range.term, value));
        if (!equal || !can_instantiate(*motive, value)) {
            return std::nullopt;
        }
        const auto concrete = k::instantiate(*motive, value);
        auto proof = definitional(concrete) ? std::optional{k::ProofTerm::reflexivity()} : by_arithmetic(concrete);
        if (!proof) {
            proof = bitvector_search_ ? by_bitvectors(concrete) : by_operand_cases(concrete);
        }
        if (!proof) {
            return std::nullopt;
        }
        auto leaf =
            k::ProofTerm::equality_elimination(type, range.term, value, *motive, std::move(*equal), std::move(*proof));
        if (!kept.take(evidence_size(leaf, kMaxKeptEvidence))) {
            return std::nullopt;
        }
        return leaf;
    };
    return divide(divide, range.low, range.high);
}

// SPEC: ARITH-006, ARITH-007, CXXTYPE-011. A small range is a search
// hint, not an exhaustive list supplied to the checker. Split on <= at
// each midpoint. The outer leaves include everything outside the guessed
// interval, so even a bad guess cannot discard an execution. Each leaf
// proves the equality used to turn the divisor or factor into a literal.
std::optional<k::ProofTerm> Prover::by_operand_cases(const k::Proposition& goal) {
    constexpr std::size_t max_branches = kMaxOperandBranches;
    const auto* eq = std::get_if<k::Eq>(&goal.node);
    if (!eq || operand_depth_ >= 3 || operand_branches_ >= max_branches) {
        return std::nullopt;
    }
    Candidates candidates;
    if (!candidates.visit(eq->lhs, 0) || !candidates.visit(eq->rhs, 0) || candidates.values.empty()) {
        return std::nullopt;
    }
    ++operand_depth_;
    struct Leave {
        std::size_t& depth;
        ~Leave() {
            --depth;
        }
    } leave{operand_depth_};

    EvidenceBudget kept{kMaxKeptEvidence};
    for (const auto& range : operand_ranges(refuter_, binders_, *facts(), candidates.values)) {
        Wide width = 0;
        if (__builtin_sub_overflow(range.high, range.low, &width) || width >= 32) {
            continue;
        }
        if (auto proof = by_interval(goal, range, kept, max_branches)) {
            return proof;
        }
    }

    // A speculative induction branch may specialize bounded divisors,
    // but must not build another induction proof for a product lemma.
    if (induction_at_)
        return std::nullopt;

    // A quotient used as a divisor must itself be nonzero. Its zero case
    // can contradict the remainder bounds even when neither operand has
    // a small range. Both leaves use existing evidence without recursing.
    for (const auto& quotient : candidates.quotients) {
        if (++operand_branches_ > max_branches) {
            return std::nullopt;
        }
        const auto& type = std::get<k::Prim>(quotient.node).type;
        const auto is_zero = k::Term::primitive(k::PrimOp::Equal, type, {quotient, k::Term::literal(type, 0)});
        const auto arm = [&] {
            if (auto closed = by_arithmetic(goal)) {
                return closed;
            }
            return quotient_evidence(refuter_, binders_, *facts(), goal);
        };
        if (auto proof = branches(goal, is_zero, arm, arm)) {
            return proof;
        }
    }

    // @Z squares and products of either sign. No machine-interval lemma
    // applies here. Each branch uses ordinary natural induction evidence.
    for (const auto& factor : candidates.signs) {
        if (++operand_branches_ > max_branches) {
            return std::nullopt;
        }
        auto sign =
            k::Term::primitive(k::PrimOp::LessEqual, k::kMathInteger, {k::Term::literal(k::kMathInteger, 0), factor});
        // SPEC: ARITH-006, INDUCT-001. A nonnegative factor can
        // vanish. Separate that endpoint when the product must bound
        // another term, so the positive branch can use the distance
        // from one in the natural product lemma.
        if (observations_ && by_arithmetic(k::predicate(sign, true))) {
            sign = k::Term::primitive(k::PrimOp::Less, k::kMathInteger, {k::Term::literal(k::kMathInteger, 0), factor});
        }
        if (by_arithmetic(k::predicate(sign, true)) || by_arithmetic(k::predicate(sign, false))) {
            continue;
        }
        const auto arm = [&] {
            auto proof = nonlinear_evidence(refuter_, binders_, *facts(), goal);
            return proof ? std::move(proof) : by_operand_cases(goal);
        };
        if (auto proof = branches(goal, sign, arm, arm)) {
            return proof;
        }
    }
    return std::nullopt;
}

} // namespace cppl::automation::detail
