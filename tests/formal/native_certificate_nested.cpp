// Actual production refutes regression: shared node budget, active-row stack,
// branch rejection and signed widening at both int64 endpoints.
#include "cppl/kernel/linear.hpp"

#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
using Cert = k::ArithmeticCertificate;
Cert leaf(std::uint32_t position) {
    return Cert{k::FarkasSum{{{position, 1}}}};
}
Cert full_tree(std::uint32_t depth, std::uint32_t current, bool bad_last) {
    if (depth == 0) {
        return leaf(bad_last ? current + 1 : current);
    }
    auto l = full_tree(depth - 1, current + 1, false);
    auto r = full_tree(depth - 1, current + 1, bad_last);
    return Cert{k::DisjunctionCases{0, k::Box{std::move(l)}, k::Box{std::move(r)}}};
}
int main() {
    k::CoreLimits limits;
    k::ArithmeticSystem sys;
    // The base row is deliberately not contradictory. Each descended row
    // is contradictory; a leaf has to name exactly the last active position.
    sys.constraints = {{{}, 0}};
    sys.disjunctions = {{{k::LinearConstraint{{}, 1}, k::LinearConstraint{{}, 2}}}};
    std::size_t cases = 0;
    const auto test = [&](const Cert& cert, bool expected) {
        assert(k::refutes(sys, cert, limits).has_value() == expected);
        ++cases;
    };
    for (std::uint32_t d = 1; d <= 8; ++d) {
        const auto n = (std::uint32_t{1} << (d + 1)) - 1;
        auto good = full_tree(d, 0, false);
        auto bad = full_tree(d, 0, true);
        limits.max_certificate_nodes = n;
        limits.max_term_depth = d;
        test(good, true);
        test(bad, false); // cannot refer to a popped sibling constraint
        limits.max_certificate_nodes = n - 1;
        test(good, false);
        limits.max_certificate_nodes = n;
        limits.max_term_depth = d - 1;
        test(good, false);
        limits.max_certificate_nodes = std::numeric_limits<std::uint32_t>::max();
        limits.max_term_depth = std::numeric_limits<std::uint32_t>::max();
        test(good, true);
        test(bad, false);
    }
    // The first branch is contradictory while the second is not. A stale
    // active row from the first would spuriously discharge the second.
    sys.disjunctions = {{{k::LinearConstraint{{}, 1}, k::LinearConstraint{{}, 0}}}};
    limits.max_certificate_nodes = 3;
    limits.max_term_depth = 1;
    test(full_tree(1, 0, false), false);
    // Both int64 endpoints widen before negation. A base contradiction makes
    // either split row unnecessary as evidence, but both must be constructed.
    sys.variables = {{k::VariableRole::Value, k::kMathInteger, k::Term::literal(k::kMathInteger, 0)}};
    sys.constraints = {{{}, 1}};
    for (auto k0 : {std::numeric_limits<std::int64_t>::min(), std::numeric_limits<std::int64_t>::max()}) {
        for (auto a : {std::numeric_limits<std::int64_t>::min(), std::numeric_limits<std::int64_t>::max()}) {
            test(Cert{k::IntegerSplit{{{0, a}}, k0, k::Box{leaf(0)}, k::Box{leaf(0)}}}, true);
            test(Cert{k::IntegerSplit{{{0, a}, {0, 1}}, k0, k::Box{leaf(0)}, k::Box{leaf(0)}}}, false);
            test(Cert{k::IntegerSplit{{{1, a}}, k0, k::Box{leaf(0)}, k::Box{leaf(0)}}}, false);
        }
    }
    std::cout << cases << " nested production refutes verdicts passed\n";
}
