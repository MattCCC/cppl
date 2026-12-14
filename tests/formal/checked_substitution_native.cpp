// Standalone native regression for kernel/src/substitution.cpp; no Coq required.
#include "cppl/kernel/substitution.hpp"

#include <cassert>
#include <cstdint>
#include <limits>
#include <vector>

using namespace cppl::kernel;

namespace {
constexpr auto high = std::numeric_limits<std::uint32_t>::max();
const Type boolean{kBoolean};
const Type binary64 = Type::floating(FloatFormat::Binary64);
const Type record = Type::value("T", {boolean});
const Type array = Type::indexed(boolean, 4);

Term v(std::uint32_t i) {
    return Term::variable(VarIndex{i});
}
Proposition eq(Term a, Term b) {
    return Proposition::equality(boolean, a, b);
}

template <class F> void refuses(F run) {
    bool caught = false;
    try {
        run();
    } catch (const SubstitutionOverflow&) {
        caught = true;
    }
    assert(caught);
}

// Every term alternative; no well-formedness assumption is used by this test.
std::vector<Term> terms(std::uint32_t i) {
    return {v(i),
            Term::literal(kBoolean, 1),
            Term::call(DefId{7}, {v(i)}),
            Term::primitive(PrimOp::Not, kBoolean, {v(i)}),
            Term::project(record, 0, v(i)),
            Term::element(array, v(i), v(i)),
            Term::float_literal(FloatFormat::Binary64, 0),
            Term::float_primitive(FloatOp::FNeg, binary64, {v(i)})};
}

std::vector<Proposition> propositions(std::uint32_t i) {
    const auto p = eq(v(i), v(i));
    const auto b = eq(v(i + 1), v(0));
    return {p,
            Proposition::for_all(boolean, b),
            Proposition::exists(boolean, b),
            Proposition::implication(p, p),
            Proposition::conjunction(p, p),
            Proposition::disjunction(p, p),
            Proposition::falsity()};
}
} // namespace

int main() {
    assert(shift(v(high), 0) == v(high));
    assert(shift(v(high - 1), 1) == v(high));
    assert(shift(v(0), high) == v(high));
    assert(shift(v(high - 1), 1, high) == v(high - 1));
    refuses([] { (void)shift(v(high), 1); });
    refuses([] { (void)shift(v(1), high); });
    assert(instantiate(v(high), v(0), high) == v(high));
    assert(instantiate(v(high), v(0), high - 1) == v(high - 1));
    assert(instantiate(v(high - 1), v(0), high) == v(high - 1));
    refuses([] { (void)instantiate(v(1), v(high), 1); });
    refuses([] { (void)shift(Proposition::for_all(boolean, Proposition::falsity()), 1, high); });
    refuses([] { (void)shift(Proposition::exists(boolean, Proposition::falsity()), 1, high); });
    refuses([] { (void)instantiate(Proposition::for_all(boolean, Proposition::falsity()), v(0), high); });
    refuses([] { (void)instantiate(Proposition::exists(boolean, Proposition::falsity()), v(0), high); });
    assert(shift(Proposition::for_all(boolean, Proposition::falsity()), 0, high) ==
           Proposition::for_all(boolean, Proposition::falsity()));

    const auto a = terms(2), b = terms(5), c = terms(7);
    for (std::size_t i = 0; i < a.size(); ++i) {
        assert(shift(a[i], 3) == b[i]);
        assert(instantiate(a[i], v(5), 2) == c[i]);
    }
    const auto overflowing = terms(high);
    for (std::size_t i : {0U, 2U, 3U, 4U, 5U, 7U}) {
        refuses([&] { (void)shift(overflowing[i], 1); });
    }
    const auto p = propositions(0), q = propositions(3), r = propositions(5);
    for (std::size_t i = 0; i < p.size(); ++i) {
        assert(shift(p[i], 3) == q[i]);
        assert(instantiate(p[i], v(5)) == r[i]);
    }
    // Capture avoidance: the inner binder stays #0; the witness is lifted.
    const auto nested = Proposition::for_all(boolean, Proposition::exists(boolean, eq(v(2), v(0))));
    assert(instantiate(nested, v(4)) == Proposition::for_all(boolean, Proposition::exists(boolean, eq(v(6), v(0)))));
    refuses([&] { (void)instantiate(nested, v(high)); });
    // Deep copies have distinct storage, and mutation of a copy cannot change the original.
    auto copy = nested;
    assert(copy == nested);
    const auto& original_body = *std::get<Forall>(nested.node).body;
    const auto& copied_body = *std::get<Forall>(copy.node).body;
    assert(&original_body != &copied_body);
    copy = Proposition::falsity();
    assert(copy != nested);
}
