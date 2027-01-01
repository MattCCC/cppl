// SPEC: EQ-005, EQ-010. The producer must preserve the order of variables
// and constraints on which the certificate's indices depend.
#include "arithmetic_checkpoint.hpp"
#include "cppl/kernel/arithmetic_prefix.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/linear_builder.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/arithmetic_comparison.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <ranges>
#include <span>
#include <utility>
#include <vector>

namespace {
namespace k = cppl::kernel;
constexpr k::IntType byte{8, k::Signedness::Signed};
constexpr k::IntType word{32, k::Signedness::Signed};

k::Term var() {
    return k::Term::variable(k::VarIndex{0});
}

k::Proposition equals(k::Term term, k::Wide value) {
    return k::Proposition::equality(k::Type{byte}, std::move(term), k::Term::literal(byte, value));
}

bool agrees(k::ArithmeticPrefix& prefix, const k::Context& context, std::span<const k::Type> locals,
            std::span<const k::Proposition> facts, const k::Proposition& goal, const k::CoreLimits& limits = {}) {
    const auto fresh = k::arithmetic_system(context, facts, goal, limits, locals);
    CPPL_CHECK(cppl::testing::same_arithmetic_result(fresh, prefix.system(context, facts, goal, locals)));
    return fresh.has_value();
}

template <class Table, class Same = std::equal_to<>> bool same_rows(const Table& a, const Table& b, Same same = {}) {
    auto other = b.begin();
    for (const auto& [key, value] : a) {
        if (other == b.end() || b.find(key) != other || !same(value, other->second)) {
            return false;
        }
        ++other;
    }
    return other == b.end();
}

// Both variables of a division may already be registered. A later lookup
// can then succeed even if a checkpoint lost its division history.
CPPL_TEST(arithmetic_checkpoint_restores_every_internal_table) {
    const k::Type locals[]{k::Type{byte}};
    const k::Context context;
    const k::CoreLimits limits;
    k::Builder first(context, locals, limits);
    const auto wide = k::Term::primitive(k::PrimOp::Convert, word, {var()});
    const auto quotient = k::Term::primitive(k::PrimOp::Quotient, byte, {var(), k::Term::literal(byte, 3)});
    for (const auto& fact :
         {k::Proposition::equality(k::Type{word}, wide, k::Term::literal(word, 12)), equals(quotient, 4)}) {
        CPPL_CHECK(k::admit_arithmetic_equality(context, locals, fact, limits).has_value());
        CPPL_CHECK(first.fact(fact).has_value());
    }
    const k::SavedBuilder saved(first);
    CPPL_CHECK(!saved.variables.empty() && !saved.values.empty());
    CPPL_CHECK(!saved.divisions.empty() && !saved.ranges.empty());
    k::Builder next(context, locals, limits);
    saved.restore(next);
    const k::SavedBuilder restored(next);
    CPPL_CHECK(same_rows(saved.variables, restored.variables));
    CPPL_CHECK(same_rows(saved.divisions, restored.divisions));
    CPPL_CHECK(same_rows(saved.ranges, restored.ranges));
    CPPL_CHECK(same_rows(saved.values, restored.values, [](const k::Expression& a, const k::Expression& b) {
        return a.constant == b.constant && same_rows(a.terms, b.terms);
    }));
    CPPL_CHECK(cppl::testing::same_arithmetic_result(first.take(), next.take()));
}

CPPL_TEST(arithmetic_prefix_restores_table_state_and_drops_the_negated_goal) {
    const k::Type locals[]{k::Type{byte}};
    const auto wide = k::Term::primitive(k::PrimOp::Convert, word, {var()});
    const auto quotient = k::Term::primitive(k::PrimOp::Quotient, byte, {var(), k::Term::literal(byte, 3)});
    const auto remainder = k::Term::primitive(k::PrimOp::Remainder, byte, {var(), k::Term::literal(byte, 3)});
    const auto sum = k::Term::primitive(k::PrimOp::AddWrap, byte, {var(), quotient});
    std::vector<k::Proposition> facts{k::Proposition::equality(k::Type{word}, wide, k::Term::literal(word, 12)),
                                      equals(quotient, 4), equals(remainder, 0), equals(sum, 16)};
    k::ArithmeticPrefix prefix;
    const auto goal = equals(var(), 12);
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
    CPPL_CHECK(agrees(prefix, {}, locals, facts, k::Proposition::falsity()));
    facts.push_back(equals(quotient, 1));
    CPPL_CHECK(agrees(prefix, {}, locals, facts, equals(remainder, 2)));
    facts.back() = equals(remainder, 2);
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
    for (int i = 0; i < 36; ++i) {
        facts.push_back(equals(sum, i));
    }
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
    facts.resize(35);
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
    facts.resize(2);
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
    facts[0] = equals(quotient, 1);
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
    prefix.clear();
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
}

CPPL_TEST(arithmetic_prefix_returns_to_the_sequences_it_left) {
    const k::Type locals[]{k::Type{byte}};
    const auto quotient = k::Term::primitive(k::PrimOp::Quotient, byte, {var(), k::Term::literal(byte, 3)});
    const auto sum = k::Term::primitive(k::PrimOp::AddWrap, byte, {var(), quotient});
    k::ArithmeticPrefix prefix;
    const auto goal = equals(var(), 12);
    // More sequences than are kept, each left and returned to, then grown.
    std::vector<std::vector<k::Proposition>> sequences;
    for (int branch = 0; branch < 6; ++branch) {
        std::vector<k::Proposition> facts{equals(quotient, 4)};
        for (int i = 0; i < 6; ++i) {
            facts.push_back(equals(sum, branch * 8 + i));
        }
        sequences.push_back(std::move(facts));
    }
    for (int round = 0; round < 3; ++round) {
        for (auto& facts : sequences) {
            CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
            facts.push_back(equals(quotient, round));
        }
        for (const auto& facts : sequences | std::views::reverse) {
            CPPL_CHECK(agrees(prefix, {}, locals, facts, k::Proposition::falsity()));
        }
    }
    prefix.clear();
    CPPL_CHECK(agrees(prefix, {}, locals, sequences.front(), goal));
}

CPPL_TEST(arithmetic_prefix_owns_the_key_and_checks_bindings_and_definitions) {
    k::ArithmeticPrefix prefix;
    const auto goal = k::Proposition::falsity();
    std::vector<k::Type> locals{k::Type{byte}};
    std::vector<k::Proposition> facts{equals(var(), 0)};
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal));
    locals[0] = k::Type{word};
    CPPL_CHECK(!agrees(prefix, {}, locals, facts, goal));
    locals.clear();
    CPPL_CHECK(!agrees(prefix, {}, locals, facts, goal));
    facts[0] = equals(k::Term::call(k::DefId{0}, {}), 0);
    k::Context context;
    for (int value = 0; value < 3; ++value) {
        context = k::Context{};
        CPPL_CHECK(!agrees(prefix, context, locals, facts, goal));
        CPPL_CHECK(context.define({k::DefId{0}, "f", {}, k::Type{byte}, k::Term::literal(byte, value)}).has_value());
        CPPL_CHECK(agrees(prefix, context, locals, facts, goal));
    }
}

CPPL_TEST(arithmetic_prefix_preserves_admission_order_and_limits) {
    const k::Type locals[]{k::Type{byte}};
    const auto fact = equals(var(), 0);
    const auto malformed = equals(k::Term::primitive(k::PrimOp::AddWrap, byte, {var()}), 1);
    const auto invalid = equals(var(), 128);
    const auto too_deep = equals(k::Term::primitive(k::PrimOp::AddWrap, byte, {var(), var()}), 1);
    const auto goal = k::Proposition::falsity();
    k::CoreLimits limits;
    limits.max_arithmetic_facts = 2;
    k::ArithmeticPrefix prefix(limits);
    std::vector<k::Proposition> facts{fact};
    CPPL_CHECK(agrees(prefix, {}, locals, facts, goal, limits));
    CPPL_CHECK(!agrees(prefix, {}, locals, facts, invalid, limits));
    for (const auto& bad : {invalid, malformed, goal}) {
        facts.push_back(bad);
        CPPL_CHECK(!agrees(prefix, {}, locals, facts, malformed, limits));
        facts.back() = fact;
        CPPL_CHECK(agrees(prefix, {}, locals, facts, fact, limits));
        facts.push_back(bad);
        CPPL_CHECK(!agrees(prefix, {}, locals, facts, invalid, limits));
        facts.resize(1);
    }
    facts.push_back(too_deep);
    for (std::uint32_t depth : {1U, 2U, std::numeric_limits<std::uint32_t>::max()}) {
        limits.max_term_depth = depth;
        for (std::uint64_t budget : {0U, 1U, 2U, 64U}) {
            limits.max_normalization_steps = budget;
            k::ArithmeticPrefix bounded(limits);
            for (std::size_t n : {1U, 2U, 1U, 0U}) {
                const auto part = std::span{facts}.first(n);
                agrees(bounded, {}, locals, part, goal, limits);
                agrees(bounded, {}, locals, part, too_deep, limits);
                CPPL_CHECK(!agrees(bounded, {}, locals, part, malformed, limits));
            }
        }
    }
}

} // namespace
