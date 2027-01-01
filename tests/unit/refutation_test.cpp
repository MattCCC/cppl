// The refutation search proposes; the kernel decides (refute.hpp). Equalities
// a system states are substituted for one of their unknowns before every pair
// of rows is combined, which keeps the rows a Fourier-Motzkin step leaves no
// more than it was given; where a substitution would leave the core's
// integers, the search combines every pair instead. A row whose unknowns'
// coefficients share a factor its constant does not is rounded, by a split of
// the integers. Each certificate found here is put to the kernel, and a system
// with a solution gets none.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/refutation/refute.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <optional>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;
using Wide = k::Wide;

// `sum(coefficients[i] * x_i) + constant <= 0`.
k::LinearConstraint row(std::initializer_list<Wide> coefficients, Wide constant) {
    k::LinearConstraint constraint;
    std::uint32_t variable = 0;
    for (const Wide coefficient : coefficients) {
        if (coefficient != 0) {
            constraint.terms.emplace_back(variable, coefficient);
        }
        ++variable;
    }
    constraint.constant = constant;
    return constraint;
}

// `sum(coefficients[i] * x_i) + constant == 0`, as the two rows that state it.
void equal(k::ArithmeticSystem& system, std::initializer_list<Wide> coefficients, Wide constant) {
    system.constraints.push_back(row(coefficients, constant));
    k::LinearConstraint opposite = row(coefficients, constant);
    for (auto& term : opposite.terms) {
        term.second = -term.second;
    }
    opposite.constant = -constant;
    system.constraints.push_back(std::move(opposite));
}

k::ArithmeticSystem over(std::size_t variables) {
    k::ArithmeticSystem system;
    system.variables.resize(variables);
    return system;
}

// Each of `variables` unknowns between 0 and `highest`.
void bounded(k::ArithmeticSystem& system, Wide highest) {
    for (std::uint32_t variable = 0; variable < system.variables.size(); ++variable) {
        k::LinearConstraint below;
        below.terms.emplace_back(variable, -1);
        system.constraints.push_back(below);
        k::LinearConstraint above;
        above.terms.emplace_back(variable, 1);
        above.constant = -highest;
        system.constraints.push_back(above);
    }
}

bool refuted(const k::ArithmeticSystem& system) {
    const std::optional<k::ArithmeticCertificate> certificate = cppl::refutation::refute(system);
    return certificate && k::refutes(system, *certificate, k::CoreLimits{}).has_value();
}

// Unknowns a, b, c, d and e between 0 and 1000 that five equalities fix as
// t * (4, 4, 7, 1, 5), with a claim that `a` is at least 4d + `past`.
// Combining every pair of rows multiplies them at each elimination, past the
// search's bound on rows; substituting each equality for one of its unknowns
// leaves no more rows than there were.
k::ArithmeticSystem scaled(Wide past) {
    auto system = over(5);
    bounded(system, 1000);
    equal(system, {1, -2, 1, -3, 0}, 0); // a + c = 2b + 3d
    equal(system, {1, 1, -1, -1, 0}, 0); // a + b = c + d
    equal(system, {2, -1, -1, 3, 0}, 0); // 2a + 3d = b + c
    equal(system, {1, 1, 1, 0, -3}, 0);  // a + b + c = 3e
    equal(system, {2, 1, -1, 5, -2}, 0); // 2a + b + 5d = c + 2e
    system.constraints.push_back(row({-1, 0, 0, 4, 0}, past));
    return system;
}

CPPL_TEST(equalities_are_substituted_before_every_pair_is_combined) {
    CPPL_CHECK(refuted(scaled(1)));
}

CPPL_TEST(a_system_with_a_solution_gets_no_certificate) {
    CPPL_CHECK(!refuted(scaled(0)));
}

// Whether `values` satisfy every constraint of `system`.
bool satisfies(const k::ArithmeticSystem& system, const std::vector<Wide>& values) {
    return std::ranges::all_of(system.constraints, [&](const k::LinearConstraint& constraint) {
        Wide sum = constraint.constant;
        for (const auto& [variable, coefficient] : constraint.terms) {
            sum += coefficient * values[variable];
        }
        return sum <= 0;
    });
}

// x + y = 7 and x >= y + 2 within 0 and 10: a solution reported is one.
CPPL_TEST(a_solution_found_satisfies_the_system) {
    auto system = over(2);
    bounded(system, 10);
    equal(system, {1, 1}, -7);
    system.constraints.push_back(row({-1, 1}, 2));
    const auto outcome = cppl::refutation::examine(system);
    CPPL_CHECK(!outcome.certificate);
    const std::vector<Wide> found = outcome.solution.value_or(std::vector<Wide>{});
    CPPL_CHECK(found.size() == 2);
    CPPL_CHECK(satisfies(system, found));
}

CPPL_TEST(a_refuted_system_has_no_solution) {
    const auto outcome = cppl::refutation::examine(scaled(1));
    CPPL_CHECK(outcome.certificate.has_value());
    CPPL_CHECK(!outcome.solution);
}

// The bounds of the core's integers are no bounds the search negates.
CPPL_TEST(a_row_at_the_least_core_integer_is_read_without_overflow) {
    auto system = over(1);
    system.constraints.push_back(row({1}, std::numeric_limits<Wide>::min()));
    system.constraints.push_back(row({std::numeric_limits<Wide>::min()}, 1));
    const auto outcome = cppl::refutation::examine(system);
    if (outcome.solution) {
        CPPL_CHECK(satisfies(system, *outcome.solution));
    }
}

// An equality whose substitution leaves the core's integers: x0's
// coefficients, coprime and just past 2^64, are multiplied together past
// 2^127 when the equality is substituted for x0 in the row beside it. The
// search then combines every pair of rows instead, which finds the
// contradiction between the bounds of x3 without that product.
CPPL_TEST(a_substitution_past_the_core_integers_falls_back_to_every_pair) {
    const Wide big = (Wide{1} << 64) + 1;
    auto system = over(4);
    equal(system, {big, big + 2, 0, 0}, 0);
    system.constraints.push_back(row({big + 2, big, 1, 0}, 0));
    system.constraints.push_back(row({0, 0, 0, 1}, 0));
    system.constraints.push_back(row({0, 0, 0, -1}, 1));
    CPPL_CHECK(refuted(system));
}

// x = 2^60, y is x or x + 1, and a row that only y = x + 1 satisfies but whose
// products leave the core's integers. No values are reported for it: what the
// search cannot compute it does not call satisfied.
CPPL_TEST(a_row_past_the_core_integers_is_not_called_satisfied) {
    const Wide far = Wide{1} << 60;
    const Wide steep = Wide{1} << 100;
    auto system = over(2);
    equal(system, {1, 0}, -far);
    system.constraints.push_back(row({0, -1}, far));
    system.constraints.push_back(row({0, 1}, -far - 1));
    system.constraints.push_back(row({steep, -steep}, 1));
    CPPL_CHECK(!cppl::refutation::examine(system).solution);
}

// y = 400·q + 0 and y = m·p + r with r between 1 and m - 1, as the kernel
// states a remainder by a constant: unknowns y, q, p and r. Over the rationals
// p = 400q/m - r/m has a solution for every m, so only the integers refute it:
// r is m times 400q/m - p, an integer when m divides 400, and none lies
// strictly between 0 and m. The search splits on that form.
k::ArithmeticSystem multiple_of_400_by(Wide m) {
    auto system = over(4);
    equal(system, {1, -400, 0, 0}, 0);                      // y = 400q
    equal(system, {1, 0, -m, -1}, 0);                       // y = m·p + r
    system.constraints.push_back(row({0, 0, 0, -1}, 1));    // r >= 1
    system.constraints.push_back(row({0, 0, 0, 1}, 1 - m)); // r <= m - 1
    return system;
}

CPPL_TEST(a_multiple_of_400_leaves_no_remainder_by_a_divisor_of_400) {
    CPPL_CHECK(refuted(multiple_of_400_by(4)));
    CPPL_CHECK(refuted(multiple_of_400_by(100)));
    CPPL_CHECK(refuted(multiple_of_400_by(16)));
}

CPPL_TEST(a_multiple_of_400_by_another_modulus_gets_no_certificate) {
    CPPL_CHECK(!refuted(multiple_of_400_by(32)));
    CPPL_CHECK(!refuted(multiple_of_400_by(3)));
}

// x between 0 and 199, and its difference from a label, x - 65536w, a signed
// 16-bit value that is none of 0 to 199, but `allowed` where that is one of
// them. The rows leave the multiple w only 0, which no disjunction says: split
// on in the order stated, each is refuted only once w is known.
k::ArithmeticSystem differs_from_every_label(Wide allowed) {
    constexpr Wide kLabels = 200;
    constexpr Wide kModulus = 65536;
    auto system = over(2);
    system.variables[1].role = k::VariableRole::Wrap;
    system.variables[1].lowest = 1; // no known range
    system.constraints.push_back(row({-1, 0}, 0));
    system.constraints.push_back(row({1, 0}, 1 - kLabels));
    system.constraints.push_back(row({1, -kModulus}, 1 - (kModulus / 2)));
    system.constraints.push_back(row({-1, kModulus}, -(kModulus / 2)));
    for (Wide label = kLabels - 1; label >= 0; --label) {
        if (label != allowed) {
            system.disjunctions.push_back({row({1, -kModulus}, 1 - label), row({-1, kModulus}, 1 + label)});
        }
    }
    return system;
}

CPPL_TEST(a_wrap_the_rows_fix_is_known_before_many_disequalities_are_split_on) {
    CPPL_CHECK(refuted(differs_from_every_label(-1)));
}

k::ArithmeticSystem with_quotient() {
    const k::IntType word{32, k::Signedness::Unsigned};
    auto system = over(2);
    system.variables[0].term = k::Term::primitive(
        k::PrimOp::Quotient, word, {k::Term::variable(k::VarIndex{1}), k::Term::variable(k::VarIndex{0})});
    return system;
}

// 3x - 5y = 1 with x and y each 0 or 1 has rational solutions and no integer
// one, so the values of the quotient x have to be tried. Each bound is stated after a weaker one
// of the same form, which alone would leave x too many values to try.
CPPL_TEST(an_unknown_is_bounded_by_the_strongest_of_the_rows_alike) {
    auto system = with_quotient();
    for (const Wide bound : {Wide{1000000}, Wide{1}}) {
        system.constraints.push_back(row({1, 0}, -bound));
        system.constraints.push_back(row({0, 1}, -bound));
    }
    system.constraints.push_back(row({-1, 0}, 0));
    system.constraints.push_back(row({0, -1}, 0));
    equal(system, {3, -5}, -1);
    CPPL_CHECK(refuted(system));
}

// The projection onto x keeps 64 constraints and combines 64 upper
// with 63 lower bounds on y, including the two sides of the equality.
// Duplicate rows still count towards the 4096-row search limit.
CPPL_TEST(projection_counts_the_original_rows_at_the_limit) {
    auto system = with_quotient();
    auto& rows = system.constraints;
    rows.insert(rows.end(), 63, row({1, 0}, -1));
    rows.push_back(row({-1, 0}, 0));
    rows.insert(rows.end(), 63, row({0, 1}, -1));
    rows.insert(rows.end(), 62, row({0, -1}, 0));
    equal(system, {3, -5}, -1);
    CPPL_CHECK(refuted(system));

    rows.push_back(row({-1, 0}, 0));
    CPPL_CHECK(!cppl::refutation::refute(system));
}

// 4x = 100y is x = 25y, so 3x - 10z = 4 is 75y - 10z = 4, whose left side is a
// multiple of 5. No equality has an unknown of coefficient 1 before 4x = 100y
// is divided by 4.
CPPL_TEST(an_equality_is_divided_by_its_common_factor_before_it_substitutes) {
    auto system = over(3);
    equal(system, {4, -100, 0}, 0);
    equal(system, {3, 0, -10}, -4);
    CPPL_CHECK(refuted(system));

    auto solvable = over(3);
    equal(solvable, {4, -100, 0}, 0);
    equal(solvable, {3, 0, -10}, -5); // x = 25, y = 1, z = 7
    CPPL_CHECK(!refuted(solvable));
}

CPPL_TEST(a_label_left_out_of_the_disequalities_leaves_a_solution) {
    CPPL_CHECK(!refuted(differs_from_every_label(100)));
}

} // namespace
