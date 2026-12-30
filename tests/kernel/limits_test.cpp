// The limits of docs/KERNEL.md 14. Each admits exactly the amount it states and
// refuses one more, at its default and at a small value, and no limit ever makes
// the kernel accept what it refuses without it: running out is a refusal.

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/kernel_generator.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace {
namespace k = cppl::kernel;
namespace generator = cppl::testing::kernel_generator;

const auto integers = k::Type{k::kMathInteger};
const auto u32 = k::Type::integer(32, k::Signedness::Unsigned);

struct Limit {
    void (*set)(k::CoreLimits&, std::uint32_t);
};

constexpr std::array<Limit, 6> kLimits{{
    {[](k::CoreLimits& limits, std::uint32_t value) { limits.max_normalization_steps = value; }},
    {[](k::CoreLimits& limits, std::uint32_t value) { limits.max_term_depth = value; }},
    {[](k::CoreLimits& limits, std::uint32_t value) { limits.max_polynomial_terms = value; }},
    {[](k::CoreLimits& limits, std::uint32_t value) { limits.max_monomial_degree = value; }},
    {[](k::CoreLimits& limits, std::uint32_t value) { limits.max_arithmetic_facts = value; }},
    {[](k::CoreLimits& limits, std::uint32_t value) { limits.max_certificate_nodes = value; }},
}};

k::Term variable(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term integer(std::int64_t value) {
    return k::Term::literal(k::kMathInteger, value);
}

// `operands` joined by `op` in a tree as shallow as their number allows, so that
// nothing here reaches the limit on depth.
k::Term joined(k::PrimOp op, std::span<const k::Term> operands) {
    if (operands.size() == 1) {
        return operands.front();
    }
    const auto half = operands.size() / 2;
    return k::Term::primitive(op, k::kMathInteger,
                              {joined(op, operands.first(half)), joined(op, operands.subspan(half))});
}

// Whether the two orders of `operands`, whose variables are the two binders, are
// one value under `op`. They are, so only a limit can refuse it.
bool same_in_both_orders(k::PrimOp op, std::vector<k::Term> operands, const k::CoreLimits& limits) {
    const auto forward = joined(op, operands);
    std::ranges::reverse(operands);
    const auto goal = k::Proposition::for_all(
        integers, k::Proposition::for_all(integers, k::Proposition::equality(integers, forward, joined(op, operands))));
    const auto evidence = k::ProofTerm::forall_introduction(
        integers, k::ProofTerm::forall_introduction(integers, k::ProofTerm::reflexivity()));
    return k::check({}, goal, evidence, limits).has_value();
}

// The first `count` of the products x^i * y^j of degree one to twenty-nine, each
// another monomial.
std::vector<k::Term> monomials(std::size_t count) {
    std::vector<k::Term> found;
    for (std::uint32_t i = 0; i < 16 && found.size() < count; ++i) {
        for (std::uint32_t j = i == 0 ? 1 : 0; j < 18 && found.size() < count; ++j) {
            std::vector<k::Term> factors(i, variable(0));
            factors.insert(factors.end(), j, variable(1));
            found.push_back(joined(k::PrimOp::MulWrap, factors));
        }
    }
    return found;
}

std::vector<k::Term> factors(std::size_t count) {
    std::vector<k::Term> found;
    found.reserve(count);
    for (std::size_t i = 0; i < count; ++i) {
        found.push_back(variable(i % 3 == 0 ? 1 : 0));
    }
    return found;
}

k::Proposition less(k::Term lhs, k::Term rhs) {
    return k::predicate(k::Term::primitive(k::PrimOp::Less, k::kMathInteger, {std::move(lhs), std::move(rhs)}), true);
}

// No integer lies between 0 and 1: `certificate` over those two facts and
// `padding` more that say nothing.
bool refutes(k::ArithmeticCertificate certificate, std::size_t padding, const k::CoreLimits& limits) {
    const auto above = less(integer(0), variable(0));
    const auto below = less(variable(0), integer(1));
    const auto idle = less(integer(0), integer(1));
    std::vector<k::ArithmeticFact> facts;
    facts.push_back({above, k::Box<k::ProofTerm>{k::ProofTerm::hypothesis(k::HypothesisIndex{1})}});
    facts.push_back({below, k::Box<k::ProofTerm>{k::ProofTerm::hypothesis(k::HypothesisIndex{0})}});
    for (std::size_t i = 0; i < padding; ++i) {
        facts.push_back({idle, k::Box<k::ProofTerm>{k::ProofTerm::reflexivity()}});
    }
    const auto goal = k::Proposition::for_all(
        integers, k::Proposition::implication(above, k::Proposition::implication(below, k::Proposition::falsity())));
    const auto evidence = k::ProofTerm::forall_introduction(
        integers, k::ProofTerm::implication_introduction(
                      above, k::ProofTerm::implication_introduction(
                                 below, k::ProofTerm::linear_arithmetic(std::move(facts), std::move(certificate)))));
    return k::check({}, goal, evidence, limits).has_value();
}

k::ArithmeticCertificate sum_of_both() {
    return k::ArithmeticCertificate{k::FarkasSum{{{0, 1}, {1, 1}}}};
}

// A complete tree of splits, each on whether the variable is positive, with the
// same refutation at every leaf: 2^(levels + 1) - 1 nodes.
k::ArithmeticCertificate splits(unsigned levels) {
    if (levels == 0) {
        return sum_of_both();
    }
    return k::ArithmeticCertificate{k::IntegerSplit{{{0, 1}},
                                                    0,
                                                    k::Box<k::ArithmeticCertificate>{splits(levels - 1)},
                                                    k::Box<k::ArithmeticCertificate>{splits(levels - 1)}}};
}

// The least value of a limit under which `accepted` holds, up to `most`.
template <class Accepted> std::uint32_t least(std::uint32_t most, const Accepted& accepted) {
    std::uint32_t value = 0;
    while (value < most && !accepted(value)) {
        ++value;
    }
    return value;
}

k::CoreLimits with(std::size_t limit, std::uint32_t value) {
    k::CoreLimits limits;
    kLimits.at(limit).set(limits, value);
    return limits;
}
} // namespace

CPPL_TEST(a_polynomial_has_as_many_terms_as_its_limit_and_no_more) {
    for (const std::uint32_t count : {2u, 3u, 17u, 64u}) {
        CPPL_CHECK(same_in_both_orders(k::PrimOp::AddWrap, monomials(count), with(2, count)));
        CPPL_CHECK(!same_in_both_orders(k::PrimOp::AddWrap, monomials(count), with(2, count - 1)));
    }
    CPPL_CHECK(same_in_both_orders(k::PrimOp::AddWrap, monomials(256), {}));
    CPPL_CHECK(!same_in_both_orders(k::PrimOp::AddWrap, monomials(257), {}));
}

CPPL_TEST(a_monomial_has_as_many_factors_as_its_limit_and_no_more) {
    for (const std::uint32_t count : {2u, 3u, 9u, 32u}) {
        CPPL_CHECK(same_in_both_orders(k::PrimOp::MulWrap, factors(count), with(3, count)));
        CPPL_CHECK(!same_in_both_orders(k::PrimOp::MulWrap, factors(count), with(3, count - 1)));
    }
    CPPL_CHECK(same_in_both_orders(k::PrimOp::MulWrap, factors(64), {}));
    CPPL_CHECK(!same_in_both_orders(k::PrimOp::MulWrap, factors(65), {}));
}

CPPL_TEST(an_arithmetic_step_uses_as_many_facts_as_its_limit_and_no_more) {
    for (const std::uint32_t count : {2u, 3u, 10u}) {
        CPPL_CHECK(refutes(sum_of_both(), count - 2, with(4, count)));
        CPPL_CHECK(!refutes(sum_of_both(), count - 2, with(4, count - 1)));
    }
    CPPL_CHECK(refutes(sum_of_both(), 254, {}));
    CPPL_CHECK(!refutes(sum_of_both(), 255, {}));
}

CPPL_TEST(a_certificate_has_as_many_nodes_as_its_limit_and_no_more) {
    for (unsigned levels = 0; levels <= 6; ++levels) {
        const std::uint32_t nodes = (1u << (levels + 1)) - 1;
        CPPL_CHECK(refutes(splits(levels), 0, with(5, nodes)));
        CPPL_CHECK(!refutes(splits(levels), 0, with(5, nodes - 1)));
    }
    CPPL_CHECK(refutes(splits(13), 0, {}));
    CPPL_CHECK(!refutes(splits(14), 0, {}));
}

// How deep a limit counts a term, a proposition and evidence is the kernel's
// own. One more level needs one more of it, whatever is nested.
CPPL_TEST(every_level_of_nesting_takes_one_of_the_depth) {
    const auto zero = k::Term::literal(u32.integer_type(), 0);
    const auto truth = k::Proposition::equality(u32, zero, zero);
    const auto term = [&](unsigned levels, const k::CoreLimits& limits) {
        auto nested = zero;
        for (unsigned i = 0; i < levels; ++i) {
            nested = k::Term::primitive(k::PrimOp::AddWrap, u32.integer_type(), {std::move(nested), zero});
        }
        return k::check({}, k::Proposition::equality(u32, nested, nested), k::ProofTerm::reflexivity(), limits)
            .has_value();
    };
    const auto premises = [&](unsigned levels, const k::CoreLimits& limits) {
        auto goal = truth;
        auto evidence = k::ProofTerm::reflexivity();
        for (unsigned i = 0; i < levels; ++i) {
            goal = k::Proposition::implication(truth, std::move(goal));
            evidence = k::ProofTerm::implication_introduction(truth, std::move(evidence));
        }
        return k::check({}, goal, evidence, limits).has_value();
    };
    const auto binders = [&](unsigned levels, const k::CoreLimits& limits) {
        auto goal = truth;
        auto evidence = k::ProofTerm::reflexivity();
        for (unsigned i = 0; i < levels; ++i) {
            goal = k::Proposition::for_all(u32, std::move(goal));
            evidence = k::ProofTerm::forall_introduction(u32, std::move(evidence));
        }
        return k::check({}, goal, evidence, limits).has_value();
    };
    const auto exact = [](const auto& nested) {
        std::uint32_t before = 0;
        for (const unsigned levels : {3u, 4u, 5u, 6u}) {
            const auto needed = least(64, [&](std::uint32_t value) { return nested(levels, with(1, value)); });
            CPPL_CHECK(needed < 64);
            CPPL_CHECK(!nested(levels, with(1, needed - 1)));
            if (before != 0) {
                CPPL_CHECK_EQ(needed, before + 1);
            }
            before = needed;
        }
        // What six levels take beyond six is what the rest of the goal takes.
        const auto rest = before - 6;
        CPPL_CHECK(nested(k::CoreLimits{}.max_term_depth - rest, {}));
        CPPL_CHECK(!nested(k::CoreLimits{}.max_term_depth - rest + 1, {}));
    };
    exact(term);
    exact(premises);
    exact(binders);
}

CPPL_TEST(normalization_ends_at_its_budget_with_the_same_result_or_none) {
    k::Context context;
    const auto one = k::Term::literal(u32.integer_type(), 1);
    std::uint32_t before = 0;
    for (std::uint32_t id = 0; id < 12; ++id) {
        const auto parameter = variable(0);
        const auto inner = id == 0 ? parameter : k::Term::call(k::DefId{id - 1}, {parameter});
        CPPL_CHECK(context
                       .define({k::DefId{id},
                                "step" + std::to_string(id),
                                {u32},
                                u32,
                                k::Term::primitive(k::PrimOp::AddWrap, u32.integer_type(), {inner, one})})
                       .has_value());
        const auto call = k::Term::call(k::DefId{id}, {k::Term::literal(u32.integer_type(), 0)});
        const auto expected = k::Term::literal(u32.integer_type(), id + 1);
        const auto needed =
            least(4096, [&](std::uint32_t value) { return k::normalize(context, call, with(0, value)).has_value(); });
        CPPL_CHECK(needed > before);
        CPPL_CHECK(needed < 4096);
        before = needed;
        CPPL_CHECK(k::normalize(context, call, with(0, needed)) == expected);
        CPPL_CHECK(k::normalize(context, call, with(0, needed + 1)) == expected);
        const auto spent = k::normalize(context, call, with(0, needed - 1));
        CPPL_CHECK(!spent.has_value());
        CPPL_CHECK(spent.error().kind == k::CoreErrorKind::NormalizationBudgetExhausted);
    }
}

// Over generated derivations, most of them valid and some broken in one place:
// what is accepted under a limit is accepted under every greater one, the
// default included.
CPPL_TEST(a_limit_only_ever_refuses) {
    constexpr std::array<std::uint32_t, 7> values{0, 1, 2, 3, 6, 16, 64};
    std::array<std::size_t, kLimits.size()> refused{};
    std::size_t accepted = 0;
    for (std::uint64_t seed = 1; seed <= 900; ++seed) {
        generator::SeededChoices choices(seed * 0x9e3779b97f4a7c15ULL);
        const auto sample = generator::generate(choices, static_cast<generator::Mode>(seed % generator::kModeCount));
        const bool holds = k::check(sample.context, sample.goal, sample.proof, {}).has_value();
        accepted += holds ? 1 : 0;
        for (std::size_t limit = 0; limit < kLimits.size(); ++limit) {
            bool admitted = false;
            for (const auto value : values) {
                const bool now = k::check(sample.context, sample.goal, sample.proof, with(limit, value)).has_value();
                const bool kept = now || !admitted;
                CPPL_CHECK(kept);
                admitted = now;
                refused.at(limit) += holds && !now ? 1 : 0;
            }
            const bool sound = holds || !admitted;
            CPPL_CHECK(sound);
        }
    }
    CPPL_CHECK(accepted > 300);
    for (const auto count : refused) {
        CPPL_CHECK(count > 0);
    }
}
