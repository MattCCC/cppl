// Exercise the actual public Builder and native typing together. These are
// malformed host inputs, not merely failures of the final proof checker.
#include "cppl/kernel/linear.hpp"

#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <utility>
#include <vector>

namespace k = cppl::kernel;
int main() {
    const k::IntType i8{8, k::Signedness::Signed};
    const k::IntType u8{8, k::Signedness::Unsigned};
    const k::Type I{i8};
    const k::Type U{u8};
    const k::Type B{k::kBoolean};
    const k::Type locals[]{I, U}; // outermost first
    const auto x = k::Term::variable(k::VarIndex{1});
    const auto y = k::Term::variable(k::VarIndex{0});
    const auto zero = k::Term::literal(i8, 0);
    const auto uzero = k::Term::literal(u8, 0);
    const auto eq = [&](k::Term a, k::Term b) {
        return k::Proposition::equality(I, std::move(a), std::move(b));
    };
    const auto valid = eq(x, zero);
    const auto valid_y = k::Proposition::equality(U, y, uzero);
    const auto falsehood = k::Proposition::falsity();
    k::Context context;
    assert(context.define({k::DefId{7}, "identity", {I}, I, k::Term::variable(k::VarIndex{0})}));
    const auto call = k::Term::call(k::DefId{7}, {x});
    const auto good_call = eq(call, x);
    assert(k::arithmetic_system(context, {}, valid, {}, locals));
    assert(k::arithmetic_system(context, {}, valid_y, {}, locals));
    assert(k::arithmetic_system(context, {}, good_call, {}, locals));
    assert(!k::arithmetic_system(context, {}, valid, {})); // no implicit variables
    const k::Type reversed[]{U, I};
    assert(!k::arithmetic_system(context, {}, valid, {}, reversed));
    assert(!k::arithmetic_system(context, {}, valid_y, {}, reversed));

    const k::IntType malformed{128, k::Signedness::Signed};
    const k::IntType bad_sign{8, static_cast<k::Signedness>(255)};
    const std::vector<k::Proposition> invalid{
        eq(y, zero),
        eq(zero, y),
        eq(k::Term::variable(k::VarIndex{2}), zero),
        eq(k::Term::literal(i8, 128), zero),
        eq(zero, k::Term::literal(i8, -129)),
        eq(k::Term::call(k::DefId{8}, {}), zero),
        eq(k::Term::call(k::DefId{7}, {}), zero),
        eq(k::Term::call(k::DefId{7}, {y}), zero),
        eq(k::Term::primitive(k::PrimOp::AddWrap, i8, {x}), zero),
        eq(k::Term::primitive(static_cast<k::PrimOp>(255), i8, {}), zero),
        k::Proposition::equality(B, k::Term::literal(k::kBoolean, 2), k::Term::literal(k::kBoolean, 0)),
        k::Proposition::equality(k::Type{malformed}, zero, zero),
        k::Proposition::equality(k::Type{bad_sign}, zero, zero),
        k::Proposition::equality(k::Type::floating(k::FloatFormat::Binary64),
                                 k::Term::float_literal(k::FloatFormat::Binary64, 0),
                                 k::Term::float_literal(k::FloatFormat::Binary64, 0)),
        k::Proposition::for_all(I, valid),
        k::Proposition::conjunction(valid, valid_y)};
    for (const auto& bad : invalid) {
        assert(!k::arithmetic_system(context, {}, bad, {}, locals));
        // Every position is checked, even if an earlier fact is contradictory.
        const auto contradiction = eq(zero, k::Term::literal(i8, 1));
        const k::Proposition first[]{bad, contradiction};
        const k::Proposition last[]{contradiction, bad};
        assert(!k::arithmetic_system(context, first, falsehood, {}, locals));
        assert(!k::arithmetic_system(context, last, falsehood, {}, locals));
    }
    const k::Proposition facts[]{valid, valid_y};
    assert(k::arithmetic_system(context, facts, falsehood, {}, locals));
    const k::Proposition false_fact[]{falsehood};
    assert(!k::arithmetic_system(context, false_fact, falsehood, {}, locals));
    const auto empty = k::arithmetic_system(context, {}, falsehood, {}, locals);
    assert(empty && empty->variables.empty() && empty->constraints.empty() && empty->disjunctions.empty());
    k::CoreLimits limits;
    limits.max_arithmetic_facts = 1;
    assert(!k::arithmetic_system(context, facts, falsehood, limits, locals));
    limits.max_term_depth = 0;
    assert(!k::arithmetic_system(context, {}, good_call, limits, locals));
    assert(k::arithmetic_system(context, {}, valid, limits, locals));
    limits.max_term_depth = std::numeric_limits<std::uint32_t>::max();
    assert(!k::arithmetic_system(context, {}, falsehood, limits, locals));
    std::cout << "public Builder admission: " << invalid.size() * 3 << " malformed input positions refused\n";
}
