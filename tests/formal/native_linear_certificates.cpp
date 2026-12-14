// Exercise the actual refutes entrypoint (all three certificate constructors),
// independent of the builder and of the Coq reference checker.
#include "cppl/kernel/linear.hpp"

#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
using k::ArithmeticCertificate;
ArithmeticCertificate sum(std::initializer_list<std::pair<std::uint32_t, k::Wide>> rows) {
    return ArithmeticCertificate{k::FarkasSum{{rows}}};
}
k::LinearConstraint row(std::initializer_list<std::pair<std::uint32_t, k::Wide>> ts, k::Wide c) {
    return k::LinearConstraint{{ts}, c};
}
int main() {
    k::CoreLimits lim;
    std::size_t cases = 0;
    const auto test = [&](const k::ArithmeticSystem& sys, const ArithmeticCertificate& cert, bool expected) {
        assert(k::refutes(sys, cert, lim).has_value() == expected);
        ++cases;
    };
    k::ArithmeticSystem system;
    system.variables.push_back({k::VariableRole::Value, k::kMathInteger, k::Term::literal(k::kMathInteger, 0)});
    // Native map and repeated coefficient lists have the same meaning.
    for (k::Wide a = 1; a <= 12; ++a) {
        for (k::Wide factor = 1; factor <= 12; ++factor) {
            system.constraints = {row({{0, 2 * a}}, 0), row({{0, -2 * a}}, 1)};
            test(system, sum({{0, factor}, {1, factor}}), true);
            system.constraints = {row({{0, a}, {0, a}, {0, 0}}, 0), row({{0, -a}, {0, -a}}, 1)};
            test(system, sum({{0, factor}, {1, factor}}), true);
            test(system, sum({{0, factor}, {1, factor + 1}}), false);
            test(system, sum({{1, factor}, {0, factor}}), false);
            test(system, sum({{0, factor}, {0, factor}}), false);
            test(system, sum({{0, 0}, {1, factor}}), false);
            test(system, sum({{0, -1}, {1, factor}}), false);
            test(system, sum({{0, factor}, {2, factor}}), false);
        }
    }
    // Integer-only split of 2*x=2*t+1; both branches contradictory.
    for (std::int64_t t = -32; t <= 32; ++t) {
        system.constraints = {row({{0, 2}}, -2 * t - 1), row({{0, -2}}, 2 * t + 1)};
        auto low = sum({{1, 1}, {2, 2}}), high = sum({{0, 1}, {2, 2}});
        auto split = ArithmeticCertificate{k::IntegerSplit{{{0, 1}}, -t, k::Box{low}, k::Box{high}}};
        lim.max_certificate_nodes = 3;
        lim.max_term_depth = 1;
        test(system, split, true);
        lim.max_certificate_nodes = 2;
        test(system, split, false);
        lim.max_certificate_nodes = 3;
        lim.max_term_depth = 0;
        test(system, split, false);
        lim.max_term_depth = 1;
        test(system, ArithmeticCertificate{k::IntegerSplit{{{0, 1}}, -t, k::Box{high}, k::Box{low}}}, false);
    }
    // A disjunction is refuted only if both members are refuted.
    system.constraints.clear();
    const auto leaf = sum({{0, 1}});
    const auto disj = ArithmeticCertificate{k::DisjunctionCases{0, k::Box{leaf}, k::Box{leaf}}};
    lim.max_certificate_nodes = 3;
    for (int i = 1; i <= 16; ++i) {
        system.disjunctions = {std::array{row({}, i), row({}, 17 - i)}};
        test(system, disj, true);
        system.disjunctions = {std::array{row({}, i), row({}, 0)}};
        test(system, disj, false);
        system.disjunctions = {std::array{row({}, 0), row({}, i)}};
        test(system, disj, false);
    }
    system.disjunctions.clear();
    test(system, disj, false);
    // Overflow must refuse even if a later entry could cancel it.
    const auto maximum = static_cast<k::Wide>((k::WideUnsigned{1} << 127) - 1);
    const auto minimum = -maximum - 1;
    system.constraints = {row({}, maximum)};
    test(system, sum({{0, 1}}), true);
    test(system, sum({{0, 2}}), false);
    system.constraints = {row({}, minimum)};
    test(system, sum({{0, 2}}), false);
    system.constraints = {row({}, maximum), row({}, 1), row({}, -1)};
    test(system, sum({{0, 1}, {1, 1}, {2, 1}}), false);
    system.constraints = {row({{0, maximum}, {0, 1}, {0, -1}}, 1), row({{0, -maximum}}, 0)};
    test(system, sum({{0, 1}, {1, 1}}), false);
    system.constraints = {row({}, 1)};
    lim.max_certificate_nodes = 0;
    test(system, leaf, false);
    lim.max_certificate_nodes = 1;
    test(system, leaf, true);
    test(system, sum({}), false);
    std::cout << cases << " actual refutes verdicts passed\n";
}
