// SPEC: SCHEMA-010, SCHEMA-026.
// Existential witnesses of typed Laws over @Fin<n> and @N: the reduced goal
// keeps the bound of the witness together with its property.
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

namespace {
using N = cppl::artifact::SchemaNode;
} // namespace

CPPL_TEST(typed_finite_witness_preserves_the_strict_bound_and_shifts_outer_variables) {
    namespace k = cppl::kernel;
    using P = k::Proposition;
    using T = k::Term;
    const N upper{"ref", 0}, local{"ref", 1}, index{"value", 0, {local}};
    const N bound{"fin", 0, {upper}};
    const auto project = [&](const N& test) {
        const N goal{"some", 0, {bound, test}};
        const N context{"context", 0, {N{"natural"}}};
        return cppl::artifact::reduce_schema(
            cppl::artifact::encode_schema({"numeric", 0, {context, N{"given"}, goal, N{"direct"}}}), {});
    };
    const auto claim = project(N{"eq", 0, {index, upper}});
    const auto z = k::kMathInteger;
    const auto v = T::variable({0}), n = T::variable({1});
    const auto nonnegative = k::predicate(T::primitive(k::PrimOp::LessEqual, z, {T::literal(z, 0), v}), true);
    const auto below = k::predicate(T::primitive(k::PrimOp::Less, z, {v, n}), true);
    const auto property = P::equality(k::Type{z}, v, n);
    const auto body = P::conjunction(P::conjunction(nonnegative, below), property);
    const auto goal = P::for_all(k::Type{z}, P::implication(nonnegative, P::exists(k::Type{z}, body)));
    CPPL_CHECK(claim && claim->goal == goal);
    CPPL_CHECK(!project(N{"eq", 0, {index, local}}));
    CPPL_CHECK(!project(N{"lt", 0, {N{"value", 0, {upper}}, upper}}));
    CPPL_CHECK(!project(N{"some", 0, {N{"natural"}, N{"eq", 0, {index, N{"ref", 2}}}}}));
}

CPPL_TEST(typed_natural_witness_preserves_the_explicit_bound_and_shifts_outer_variables) {
    namespace k = cppl::kernel;
    using P = k::Proposition;
    using T = k::Term;
    const N upper{"ref", 0}, index{"ref", 1};
    const auto project = [&](const N& test) {
        const N goal{"some", 0, {N{"natural"}, test}};
        const N context{"context", 0, {N{"natural"}}};
        return cppl::artifact::reduce_schema(
            cppl::artifact::encode_schema({"numeric", 0, {context, N{"given"}, goal, N{"direct"}}}), {});
    };
    const auto claim = project(N{"and", 0, {N{"lt", 0, {index, upper}}, N{"eq", 0, {index, upper}}}});
    const auto z = k::kMathInteger;
    const auto v = T::variable({0}), n = T::variable({1});
    const auto nonnegative = k::predicate(T::primitive(k::PrimOp::LessEqual, z, {T::literal(z, 0), v}), true);
    const auto below = k::predicate(T::primitive(k::PrimOp::Less, z, {v, n}), true);
    const auto property = P::equality(k::Type{z}, v, n);
    const auto body = P::conjunction(nonnegative, P::conjunction(below, property));
    const auto goal = P::for_all(k::Type{z}, P::implication(nonnegative, P::exists(k::Type{z}, body)));
    CPPL_CHECK(claim && claim->goal == goal);
    CPPL_CHECK(!project(N{"eq", 0, {index, N{"ref", 2}}}));
    CPPL_CHECK(!project(N{"lt", 0, {N{"value", 0, {upper}}, upper}}));
    CPPL_CHECK(!project(N{"some", 0, {N{"natural"}, N{"eq", 0, {index, N{"ref", 2}}}}}));
}
