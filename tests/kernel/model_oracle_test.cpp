// Whatever the kernel accepts is true in an independent finite model of its
// core (docs/KERNEL.md, "Testing"; TRUST.md TCB-CORE-001, TCB-TEST-001).
//
// The derivations come from tests/support/kernel: built rule by rule, with a
// premise either derived or supposed and a deliberate defect at some steps. The
// untrusted refutation search and automation supply candidate evidence for
// arithmetic goals. The kernel decides; kernel_model says whether what it
// accepted can be false. A fixed seed makes every run the same run, and the
// persistent fuzz targets in tests/fuzz search the same space from bytes.
//
// SPEC: SOUND-001 PROOF-001 EQ-001

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/kernel_generator.hpp"
#include "cppl/testing/kernel_model.hpp"
#include "cppl/testing/kernel_oracle.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace gen = cppl::testing::kernel_generator;
namespace model = cppl::testing::kernel_model;
namespace oracle = cppl::testing::kernel_oracle;
using model::Truth;
using model::Wide;

k::IntType u(std::uint16_t width) {
    return k::IntType{width, k::Signedness::Unsigned};
}
k::IntType s(std::uint16_t width) {
    return k::IntType{width, k::Signedness::Signed};
}

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term lit(k::IntType type, Wide value) {
    return k::Term::literal(type, value);
}

void report(const oracle::Statistics& statistics) {
    for (std::size_t mode = 0; mode < gen::kModeCount; ++mode) {
        std::cout << gen::describe(static_cast<gen::Mode>(mode)) << ": " << statistics.generated[mode] << " generated, "
                  << statistics.accepted[mode] << " accepted, " << statistics.decided[mode] << " decided true\n";
    }
    for (std::size_t rule = 0; rule < oracle::kRuleCount; ++rule) {
        CPPL_CHECK(statistics.rules[rule] == statistics.confirmed[rule] + statistics.inconclusive[rule]);
        std::cout << "  " << oracle::rule_name(rule) << "  " << statistics.rules[rule] << " accepted, "
                  << statistics.confirmed[rule] << " decided true, " << statistics.inconclusive[rule]
                  << " inconclusive, " << statistics.rejected_roots[rule] << " rejected roots, "
                  << statistics.corruptions_refused[rule] << " damaged steps refused\n";
    }
}

void run(gen::Mode mode, std::uint64_t seed, unsigned samples, oracle::Statistics& statistics) {
    for (unsigned sample = 0; sample < samples; ++sample) {
        gen::SeededChoices choices(seed * 1000003u + sample);
        const gen::Sample generated = gen::generate(choices, mode);
        if (const auto violation = oracle::examine(generated, statistics, &choices)) {
            std::cerr << "sample " << sample << " of seed " << seed << ": " << *violation << '\n';
            CPPL_CHECK(!violation.has_value());
        }
    }
}

} // namespace

// The oracle is only as good as the model, so the model's machine arithmetic
// is first checked against the host's own on every pair of 8-bit values.
CPPL_TEST(the_model_computes_machine_arithmetic_as_the_host_does) {
    for (int a = -128; a < 128; ++a) {
        for (int b = -128; b < 128; ++b) {
            const auto ua = static_cast<std::uint8_t>(a);
            const auto ub = static_cast<std::uint8_t>(b);
            CPPL_CHECK(model::machine::add(s(8), a, b) == static_cast<std::int8_t>(ua + ub));
            CPPL_CHECK(model::machine::subtract(s(8), a, b) == static_cast<std::int8_t>(ua - ub));
            CPPL_CHECK(model::machine::multiply(s(8), a, b) == static_cast<std::int8_t>(ua * ub));
            CPPL_CHECK(model::machine::add(u(8), ua, ub) == static_cast<std::uint8_t>(ua + ub));
            CPPL_CHECK(model::machine::multiply(u(8), ua, ub) == static_cast<std::uint8_t>(ua * ub));
            if (b != 0) {
                const int quotient = a / b;
                CPPL_CHECK(model::machine::quotient(s(8), a, b) == static_cast<std::int8_t>(quotient));
                CPPL_CHECK(model::machine::remainder(a, b) == a - quotient * b);
                CPPL_CHECK(model::machine::quotient(u(8), ua, ub) == ua / ub);
                CPPL_CHECK(model::machine::remainder(ua, ub) == ua % ub);
            } else {
                CPPL_CHECK(model::machine::quotient(s(8), a, b) == 0);
                CPPL_CHECK(model::machine::remainder(a, b) == a);
            }
            CPPL_CHECK(model::machine::fits(s(8), k::PrimOp::AddFits, a, b) == (a + b >= -128 && a + b <= 127));
            CPPL_CHECK(model::machine::fits(s(8), k::PrimOp::SubFits, a, b) == (a - b >= -128 && a - b <= 127));
            CPPL_CHECK(model::machine::fits(s(8), k::PrimOp::MulFits, a, b) == (a * b >= -128 && a * b <= 127));
        }
    }
    const Wide greatest = (Wide{1} << 64) - 1;
    CPPL_CHECK(model::machine::multiply(u(64), greatest, greatest) == 1);
    CPPL_CHECK(model::machine::quotient(s(64), -(Wide{1} << 63), -1) == -(Wide{1} << 63));
    CPPL_CHECK(model::machine::remainder(-(Wide{1} << 63), -1) == 0);
    CPPL_CHECK(model::machine::wrap(s(64), Wide{1} << 63) == -(Wide{1} << 63));
    CPPL_CHECK(!model::machine::fits(u(64), k::PrimOp::MulFits, greatest, greatest));
}

// `@Z` is the integers: exact, truncating, unknown beyond 128 bits, and
// sampled under a quantifier, never enumerated.
CPPL_TEST(the_model_computes_z_arithmetic_exactly) {
    const k::Context context;
    model::Evaluator evaluator(context, model::Model{});
    const k::IntType z = k::kMathInteger;
    const auto at = [&](k::PrimOp op, k::IntType type, std::vector<k::Term> operands) {
        return evaluator.value(k::Term::primitive(op, type, std::move(operands)), {});
    };
    const Wide two64 = Wide{1} << 64;
    CPPL_CHECK(at(k::PrimOp::AddWrap, z, {lit(z, two64 - 1), lit(z, 1)}) == two64);
    CPPL_CHECK(at(k::PrimOp::SubWrap, z, {lit(z, 0), lit(z, two64)}) == -two64);
    CPPL_CHECK(at(k::PrimOp::MulWrap, z, {lit(z, two64), lit(z, Wide{1} << 62)}) == Wide{1} << 126);
    CPPL_CHECK(!at(k::PrimOp::MulWrap, z, {lit(z, two64), lit(z, two64)}).has_value());
    CPPL_CHECK(at(k::PrimOp::Quotient, z, {lit(z, -7), lit(z, 2)}) == -3);
    CPPL_CHECK(at(k::PrimOp::Remainder, z, {lit(z, -7), lit(z, 2)}) == -1);
    CPPL_CHECK(at(k::PrimOp::Quotient, z, {lit(z, 7), lit(z, 0)}) == 0);
    CPPL_CHECK(at(k::PrimOp::Remainder, z, {lit(z, 7), lit(z, 0)}) == 7);
    CPPL_CHECK(at(k::PrimOp::Quotient, z, {lit(z, -(Wide{1} << 63)), lit(z, -1)}) == Wide{1} << 63);
    CPPL_CHECK(at(k::PrimOp::Less, z, {lit(z, -1), lit(z, two64)}) == 1);
    CPPL_CHECK(at(k::PrimOp::Convert, z, {lit(u(8), 255)}) == 255);
    CPPL_CHECK(at(k::PrimOp::Convert, z, {lit(s(64), -(Wide{1} << 63))}) == -(Wide{1} << 63));
    CPPL_CHECK(at(k::PrimOp::Convert, u(8), {lit(z, -1)}) == 255);
    CPPL_CHECK(at(k::PrimOp::Convert, s(8), {lit(z, 200)}) == -56);
    CPPL_CHECK(!at(k::PrimOp::AddFits, z, {lit(z, 1), lit(z, 1)}).has_value());
    const auto integers = k::Type{z};
    CPPL_CHECK(evaluator.truth(k::Proposition::for_all(integers, k::Proposition::equality(integers, var(0), var(0)))) ==
               Truth::Unknown);
    const auto below_two64 = k::Proposition::equality(
        k::Type{k::kBoolean}, k::Term::primitive(k::PrimOp::Less, z, {var(0), lit(z, two64)}), lit(k::kBoolean, 1));
    CPPL_CHECK(evaluator.truth(k::Proposition::for_all(integers, below_two64)) == Truth::False);
    CPPL_CHECK(evaluator.truth(k::Proposition::exists(integers, below_two64)) == Truth::True);
}

// It decides what it can decide, and says Unknown about what it only samples.
CPPL_TEST(the_model_is_three_valued_and_never_guesses) {
    const k::Context context;
    model::Evaluator evaluator(context, model::Model{});
    const auto small = k::Type{u(2)};
    const auto wide = k::Type{u(32)};
    const auto zero = [](k::IntType type) {
        return lit(type, 0);
    };

    CPPL_CHECK(evaluator.truth(k::Proposition::for_all(small, k::Proposition::equality(small, var(0), var(0)))) ==
               Truth::True);
    CPPL_CHECK(evaluator.truth(k::Proposition::for_all(small, k::Proposition::equality(small, var(0), zero(u(2))))) ==
               Truth::False);
    CPPL_CHECK(evaluator.truth(k::Proposition::falsity()) == Truth::False);
    CPPL_CHECK(evaluator.truth(k::Proposition::implication(k::Proposition::falsity(), k::Proposition::falsity())) ==
               Truth::True);
    // Over a sampled type, a counterexample among the samples decides; their
    // absence does not.
    CPPL_CHECK(evaluator.truth(k::Proposition::for_all(wide, k::Proposition::equality(wide, var(0), var(0)))) ==
               Truth::Unknown);
    CPPL_CHECK(evaluator.truth(k::Proposition::for_all(wide, k::Proposition::equality(wide, var(0), zero(u(32))))) ==
               Truth::False);
    // A sampled premise decides nothing about the implication it supposes.
    const auto sampled = k::Proposition::for_all(wide, k::Proposition::equality(wide, var(0), var(0)));
    CPPL_CHECK(evaluator.truth(k::Proposition::implication(sampled, k::Proposition::falsity())) == Truth::Unknown);
    // An abstract value is one of a carrier of elements, and two of them may
    // differ.
    const auto value = k::Type::value("V", {k::Type{s(4)}});
    CPPL_CHECK(evaluator.truth(k::Proposition::for_all(
                   value, k::Proposition::for_all(value, k::Proposition::equality(value, var(0), var(1))))) ==
               Truth::False);
    // Observations are functions: equal subjects give equal observations.
    CPPL_CHECK(evaluator.truth(k::Proposition::for_all(
                   value, k::Proposition::equality(k::Type{s(4)}, k::Term::project(value, 0, var(0)),
                                                   k::Term::project(value, 0, var(0))))) == Truth::True);
}

CPPL_TEST(the_model_evaluates_keyed_observations_under_binders) {
    const k::Context context;
    model::Evaluator evaluator(context, model::Model{});
    const auto key = k::Type{u(2)};
    const auto value = k::Type{u(3)};
    const auto observations = [&](const k::Type& domain) {
        const auto plus_zero = k::Term::primitive(k::PrimOp::AddWrap, u(2), {var(0), lit(u(2), 0)});
        const auto same = k::Proposition::equality(value, k::Term::element(domain, var(1), var(0)),
                                                   k::Term::element(domain, var(1), plus_zero));
        return evaluator.truth(k::Proposition::for_all(domain, k::Proposition::for_all(key, same)));
    };
    CPPL_CHECK(observations(k::Type::value("cppl:math:lookup", {key, value})) == Truth::True);
    CPPL_CHECK(observations(k::Type::value("unrelated", {key, value})) == Truth::Unknown);
}

CPPL_TEST(proof_minimization_rechecks_the_whole_tree_and_respects_the_trial_cap) {
    using E = k::ProofTerm;
    using P = k::Proposition;
    const k::Type bit{u(1)};
    const auto atom = P::equality(bit, var(0), var(0));
    const auto pair = P::conjunction(atom, atom);
    const auto goal = P::for_all(bit, pair);
    const auto refl = E::reflexivity();
    const auto redundant = E::conjunction_elimination(pair, E::conjunction_introduction(refl, refl), false);
    const auto original = E::forall_introduction(bit, E::conjunction_introduction(redundant, redundant));
    const auto minimal = E::forall_introduction(bit, E::conjunction_introduction(refl, refl));
    const auto accepted = [&](const E& p) {
        return k::check({}, goal, p, {}).has_value();
    };
    CPPL_CHECK(accepted(original));
    CPPL_CHECK(oracle::minimize_proof(original, accepted) == minimal);
    CPPL_CHECK(oracle::minimize_proof(minimal, accepted) == minimal);
    std::size_t attempts = 0;
    const auto never = [&](const E&) {
        ++attempts;
        return false;
    };
    CPPL_CHECK(oracle::minimize_proof(original, never, 0) == original);
    CPPL_CHECK(attempts == 0);
    CPPL_CHECK(oracle::minimize_proof(original, never, 3) == original);
    CPPL_CHECK(attempts == 3);
    const auto bad = E::hypothesis({99});
    const auto corrupt = E::forall_introduction(bit, E::conjunction_introduction(redundant, bad));
    const auto error = k::check({}, goal, corrupt, {});
    CPPL_CHECK(!error);
    const auto same_failure = [&](const E& candidate) {
        const auto result = k::check({}, goal, candidate, {});
        return !result && result.error().kind == error.error().kind && result.error().detail == error.error().detail;
    };
    const auto reduced = oracle::minimize_proof(corrupt, same_failure);
    CPPL_CHECK(reduced != corrupt);
    CPPL_CHECK(same_failure(reduced));
}

CPPL_TEST(quantifier_work_stays_within_the_recorded_enumeration_baseline) {
    // 1.2.0 baseline. Keep these upper bounds stable across machines.
    // The logical charge is exact even when the unused binders cost less.
    const k::Context context;
    using P = k::Proposition;
    const k::Type word{u(4)};
    const auto sample = [&](const char* name, const P& input, Truth expected, std::uint64_t domains,
                            std::uint64_t visits, std::uint64_t budget) {
        model::Evaluator evaluator(context, model::Model{.budget = budget});
        CPPL_CHECK(evaluator.truth(input) == expected);
        const auto work = evaluator.work();
        std::cout << "quantifier-work " << name << " domains=" << work.domains << " assignments=" << work.assignments
                  << " charged=" << work.charged << '\n';
        CPPL_CHECK(work.domains <= domains);
        CPPL_CHECK(work.assignments <= visits);
        CPPL_CHECK(work.charged == budget);
    };
    auto closed = P::equality(word, lit(u(4), 0), lit(u(4), 0));
    for (unsigned n = 0; n < 4; ++n)
        closed = P::for_all(word, std::move(closed));
    sample("independent", closed, Truth::True, 4, 4, 131072);
    sample("last-incomplete", closed, Truth::Unknown, 4, 14, 131071);
    sample("dependent", P::for_all(word, P::exists(word, P::equality(word, var(0), var(1)))), Truth::True, 2, 152, 272);
}

CPPL_TEST(quantifier_frames_refresh_outer_values_and_keep_the_same_evaluation_budget) {
    const k::Context context;
    using P = k::Proposition;
    const k::Type bit{u(1)};
    const auto same = P::equality(bit, var(1), var(0));
    const auto outer_zero = P::equality(bit, var(1), lit(u(1), 0));
    const auto all_have_a_match = P::for_all(bit, P::exists(bit, same));
    model::Evaluator evaluator(context, model::Model{});
    CPPL_CHECK(evaluator.truth(all_have_a_match) == Truth::True);
    CPPL_CHECK(evaluator.truth(P::for_all(bit, P::exists(bit, outer_zero))) == Truth::False);
    CPPL_CHECK(evaluator.truth(P::exists(bit, P::for_all(bit, same))) == Truth::False);
    CPPL_CHECK(evaluator.truth(P::exists(bit, P::for_all(bit, outer_zero))) == Truth::True);
    // The first witness takes one equality, the second takes two.
    model::Evaluator enough(context, model::Model{.budget = 6});
    model::Evaluator short_by_one(context, model::Model{.budget = 5});
    CPPL_CHECK(enough.truth(all_have_a_match) == Truth::True);
    CPPL_CHECK(short_by_one.truth(all_have_a_match) == Truth::Unknown);
    CPPL_CHECK(short_by_one.exhausted());
}

CPPL_TEST(unused_quantifiers_match_explicit_enumeration_at_every_budget_boundary) {
    const k::Context context;
    using P = k::Proposition;
    const k::Type bit{u(1)};
    const k::Type word{u(3)};
    for (const bool universal : {true, false}) {
        const auto test = P::equality(bit, var(0), lit(u(1), universal ? 1 : 0));
        const auto body = universal ? P::exists(bit, test) : P::for_all(bit, test);
        const auto quantified = universal ? P::for_all(word, body) : P::exists(word, body);
        auto explicit_cases = body;
        for (int i = 1; i < 8; ++i)
            explicit_cases = universal ? P::conjunction(explicit_cases, body) : P::disjunction(explicit_cases, body);
        // Eight assignments, each with two comparisons of two terms.
        for (std::uint64_t budget = 0; budget <= 34; ++budget) {
            model::Evaluator direct(context, model::Model{.budget = budget});
            model::Evaluator repeated(context, model::Model{.budget = budget});
            CPPL_CHECK(direct.truth(quantified) == repeated.truth(explicit_cases));
            CPPL_CHECK(direct.exhausted() == repeated.exhausted());
            CPPL_CHECK(direct.exhausted() == (budget < 32));
            // A cached result must leave the same budget for the next goal.
            CPPL_CHECK(direct.value(lit(u(1), 0), {}) == repeated.value(lit(u(1), 0), {}));
        }
    }
}

CPPL_TEST(quantifier_reuse_preserves_short_circuits_sampling_and_empty_domains) {
    const k::Context context;
    using P = k::Proposition;
    const auto yes = P::equality(k::Type{u(1)}, lit(u(1), 1), lit(u(1), 1));
    const auto no = P::falsity();
    const k::Type sampled{u(32)};
    model::Evaluator evaluator(context, model::Model{});
    CPPL_CHECK(evaluator.truth(P::for_all(sampled, yes)) == Truth::Unknown);
    CPPL_CHECK(evaluator.truth(P::exists(sampled, no)) == Truth::Unknown);
    CPPL_CHECK(evaluator.truth(P::for_all(sampled, no)) == Truth::False);
    CPPL_CHECK(evaluator.truth(P::exists(sampled, yes)) == Truth::True);
    model::Evaluator empty(context, model::Model{.abstract_carrier = 0, .budget = 0});
    const auto carrier = k::Type::value("empty", {});
    CPPL_CHECK(empty.truth(P::for_all(carrier, no)) == Truth::True);
    CPPL_CHECK(empty.truth(P::exists(carrier, yes)) == Truth::False);
    CPPL_CHECK(!empty.exhausted());
    // Two terms decide the first witness. No later assignment may be charged.
    model::Evaluator witness(context, model::Model{.budget = 2});
    CPPL_CHECK(witness.truth(P::exists(k::Type{u(4)}, yes)) == Truth::True);
    CPPL_CHECK(!witness.exhausted());
}

CPPL_TEST(quantifier_reuse_does_not_wrap_the_work_counter_or_lose_nested_dependencies) {
    k::Context context;
    using P = k::Proposition;
    const k::Type bit{u(1)};
    const k::DefId identity{17};
    CPPL_CHECK(context.define({identity, "identity", {bit}, bit, var(0)}).has_value());
    const auto outer = k::Term::call(identity, {var(2)});
    const auto selected = k::Term::primitive(k::PrimOp::Select, u(1), {outer, lit(u(1), 1), lit(u(1), 0)});
    const auto test = P::equality(bit, lit(u(1), 0), selected);
    const auto yes = P::implication(P::falsity(), P::falsity());
    const auto nested = P::disjunction(P::falsity(), P::conjunction(yes, P::implication(yes, test)));
    model::Evaluator oracle(context, model::Model{});
    CPPL_CHECK(oracle.truth(P::for_all(bit, P::exists(bit, P::for_all(bit, nested)))) == Truth::False);
    auto closed = P::equality(bit, lit(u(1), 0), lit(u(1), 0));
    auto free_of_terms = yes;
    for (int i = 0; i < 64; ++i) {
        closed = P::for_all(bit, std::move(closed));
        free_of_terms = P::for_all(bit, std::move(free_of_terms));
    }
    model::Evaluator limit(context, model::Model{.budget = std::numeric_limits<std::uint64_t>::max()});
    CPPL_CHECK(limit.truth(free_of_terms) == Truth::True);
    CPPL_CHECK(!limit.exhausted());
    CPPL_CHECK(limit.truth(closed) == Truth::Unknown);
    CPPL_CHECK(limit.exhausted());
    CPPL_CHECK(!limit.value(lit(u(1), 0), {}));
}

CPPL_TEST(accepted_derivations_are_true_in_every_interpretation) {
    oracle::Statistics statistics;
    run(gen::Mode::Derivation, 1, 6000, statistics);
    report(statistics);
    const auto mode = static_cast<std::size_t>(gen::Mode::Derivation);
    // A generator whose output the kernel rejects wholesale would make this
    // test pass without testing anything. It must reach acceptance often, and
    // through every rule.
    CPPL_CHECK(statistics.accepted[mode] * 5 >= statistics.generated[mode]);
    // Nor may it only produce what is accepted: defects are part of the input.
    CPPL_CHECK(statistics.accepted[mode] < statistics.generated[mode]);
    CPPL_CHECK(statistics.decided[mode] * 4 >= statistics.accepted[mode]);
    for (std::size_t rule = 0; rule < oracle::kRuleCount; ++rule) {
        if (statistics.rules[rule] == 0 || statistics.corruptions_refused[rule] == 0) {
            std::cerr << "missing acceptance or rejection for " << oracle::rule_name(rule) << '\n';
        }
        CPPL_CHECK(statistics.rules[rule] > 0);
        CPPL_CHECK(statistics.corruptions_refused[rule] > 0);
    }
}

CPPL_TEST(accepted_arithmetic_is_true_in_every_interpretation) {
    oracle::Statistics statistics;
    run(gen::Mode::Arithmetic, 2, 3000, statistics);
    report(statistics);
    const auto mode = static_cast<std::size_t>(gen::Mode::Arithmetic);
    CPPL_CHECK(statistics.accepted[mode] * 10 >= statistics.generated[mode]);
    CPPL_CHECK(statistics.decided[mode] * 2 >= statistics.accepted[mode]);
}

CPPL_TEST(automation_cannot_make_the_kernel_accept_a_false_goal) {
    oracle::Statistics statistics;
    run(gen::Mode::Automation, 3, 1500, statistics);
    report(statistics);
    const auto mode = static_cast<std::size_t>(gen::Mode::Automation);
    CPPL_CHECK(statistics.accepted[mode] * 10 >= statistics.generated[mode]);
}

CPPL_TEST(normalization_substitution_and_shifting_preserve_meaning) {
    oracle::Statistics statistics;
    for (unsigned sample = 0; sample < 3000; ++sample) {
        gen::SeededChoices choices(0x51ed270b + sample);
        if (const auto violation = oracle::examine_terms(choices, statistics)) {
            std::cerr << "term sample " << sample << ": " << *violation << '\n';
            CPPL_CHECK(!violation.has_value());
        }
    }
    std::cout << statistics.terms << " terms at " << statistics.term_assignments << " assignments\n";
    CPPL_CHECK(statistics.term_assignments > statistics.terms);
}

// The byte-driven choices the fuzz targets use terminate on any input,
// including none, and decide the same sample from the same bytes.
CPPL_TEST(byte_choices_are_total_and_deterministic) {
    constexpr std::array<std::uint8_t, 9> bytes{3, 200, 17, 0, 255, 9, 42, 42, 1};
    const std::span<const std::uint8_t> all(bytes);
    for (std::size_t length = 0; length <= all.size(); ++length) {
        for (std::uint32_t mode = 0; mode < gen::kModeCount; ++mode) {
            gen::ByteChoices first(all.first(length));
            gen::ByteChoices second(all.first(length));
            const auto a = gen::generate(first, static_cast<gen::Mode>(mode));
            const auto b = gen::generate(second, static_cast<gen::Mode>(mode));
            CPPL_CHECK(a.goal == b.goal);
            CPPL_CHECK(a.proof == b.proof);
        }
    }
}

// Exhaust the Boolean fragment with two variables, both literals, every
// equality and one binary connective. The reference takes operand indices,
// never a kernel term. It charges every equality, even for unused binders.
namespace {
struct BitFormula {
    unsigned a;
    unsigned b;
    unsigned c;
    unsigned d;
    unsigned connective;
    unsigned quantifiers;

    bool evaluate(bool x, bool y, unsigned& fuel, bool& exhausted) const {
        const std::array values{false, true, x, y};
        const auto atom = [&](unsigned i, unsigned j) {
            if (fuel < 2) {
                // A last remaining node pays for the left operand.
                fuel = 0;
                exhausted = true;
                return false;
            }
            fuel -= 2;
            return values.at(i) == values.at(j);
        };
        if (connective == 0)
            return atom(a, b) && atom(c, d);
        if (connective == 1)
            return atom(a, b) || atom(c, d);
        return !atom(a, b) || atom(c, d);
    }

    Truth reference(unsigned& fuel, bool& exhausted) const {
        const bool some_x = (quantifiers & 1U) != 0;
        const bool some_y = (quantifiers & 2U) != 0;
        for (bool x : {false, true}) {
            bool inner = !some_y;
            for (bool y : {false, true}) {
                const auto result = evaluate(x, y, fuel, exhausted);
                if (exhausted)
                    return Truth::Unknown;
                if (result == some_y) {
                    inner = some_y;
                    break;
                }
            }
            if (inner == some_x)
                return some_x ? Truth::True : Truth::False;
        }
        return some_x ? Truth::False : Truth::True;
    }
};
} // namespace

CPPL_TEST(optimized_quantifiers_match_explicit_truth_tables_and_exact_fuel) {
    const k::Context context;
    using P = k::Proposition;
    const k::Type bit{k::kBoolean};
    const std::array terms{k::Term::literal(k::kBoolean, 0), k::Term::literal(k::kBoolean, 1),
                           k::Term::variable(k::VarIndex{1}), k::Term::variable(k::VarIndex{0})};
    const auto quantify = [&](bool some, P body) {
        return some ? P::exists(bit, std::move(body)) : P::for_all(bit, std::move(body));
    };
    for (unsigned code = 0; code < 256; ++code) {
        const auto a = code % 4, b = (code / 4) % 4, c = (code / 16) % 4, d = code / 64;
        const auto left = P::equality(bit, terms[a], terms[b]);
        const auto right = P::equality(bit, terms[c], terms[d]);
        const std::array pairs{P::conjunction(left, right), P::disjunction(left, right), P::implication(left, right)};
        for (unsigned op = 0; op < 3; ++op) {
            for (unsigned q = 0; q < 4; ++q) {
                const BitFormula formula{a, b, c, d, op, q};
                const auto goal = quantify((q & 1U) != 0, quantify((q & 2U) != 0, pairs[op]));
                for (unsigned limit = 0; limit <= 17; ++limit) {
                    model::Model settings;
                    settings.budget = limit;
                    model::Evaluator fast(context, settings);
                    unsigned fuel = limit;
                    bool exhausted = false;
                    const auto expected = formula.reference(fuel, exhausted);
                    CPPL_CHECK(fast.truth(goal) == expected);
                    CPPL_CHECK(fast.exhausted() == exhausted);
                    // Probe residual fuel even when both verdicts agree.
                    for (unsigned i = 0; i < fuel; ++i)
                        CPPL_CHECK(fast.value(terms[0], {}).has_value());
                    CPPL_CHECK(!fast.value(terms[0], {}));
                }
            }
        }
    }
}
