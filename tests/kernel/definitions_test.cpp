// SPEC: DEP-001 DEP-002 DEP-003 DEP-006 DEP-007 DEP-009 REFINEOBL-002
// SPEC: TERMINATION-001 TERMINATION-002 TERMINATION-007 SOUND-001
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstdint>
#include <limits>
#include <utility>
#include <vector>

namespace {
namespace k = cppl::kernel;
using P = k::Proposition;
using T = k::Term;
const k::Type z{k::kMathInteger};
const k::Type bit{k::kBoolean};
const std::array pair_types{z, z};

T var(std::uint32_t i) {
    return T::variable(k::VarIndex{i});
}
T num(k::Wide n) {
    return T::literal(k::kMathInteger, n);
}
T add(T a, T b) {
    return T::primitive(k::PrimOp::AddWrap, k::kMathInteger, {std::move(a), std::move(b)});
}
P eq(T a, T b) {
    return P::equality(z, std::move(a), std::move(b));
}
bool refl(const k::Context& context, const P& goal) {
    return k::check(context, goal, k::ProofTerm::reflexivity(), {}).has_value();
}

// f(0,x,y) = x, f(k+1,x,y) = f(k,x,y) + k + y.
k::RecursiveDefinition recurrence() {
    return {{z, z}, z, var(1), add(var(0), add(var(1), var(2)))};
}
} // namespace

CPPL_TEST(family_application_preserves_outer_indices_self_and_nested_binders) {
    const k::Context context;
    const std::array parameters{z, z, z};
    const std::array indices{var(0), var(1)};
    const auto body = P::for_all(z, P::exists(z, P::conjunction(eq(var(4), var(2)), eq(var(3), var(0)))));
    const auto instance = k::apply_family(context, pair_types, parameters, body, indices);
    CPPL_CHECK(instance.has_value());
    CPPL_CHECK(instance->carrier == z);
    CPPL_CHECK(instance->membership ==
               P::for_all(z, P::exists(z, P::conjunction(eq(var(3), var(2)), eq(var(4), var(0))))));
    const auto expanded = k::expand_membership(context, parameters, body, std::array{var(0), var(1), num(5)});
    CPPL_CHECK(expanded.has_value());
    CPPL_CHECK(*expanded == k::instantiate(instance->membership, num(5)));
    CPPL_CHECK(*expanded == P::for_all(z, P::exists(z, P::conjunction(eq(var(2), num(5)), eq(var(3), var(0))))));
}

CPPL_TEST(family_formation_never_establishes_membership) {
    const k::Context context;
    const auto body = eq(var(1), var(0));
    const auto instance = k::apply_family(context, {}, pair_types, body, std::array{num(4)});
    CPPL_CHECK(instance.has_value());
    CPPL_CHECK(refl(context, k::instantiate(instance->membership, num(4))));
    CPPL_CHECK(!refl(context, k::instantiate(instance->membership, num(3))));
    const auto empty = k::apply_family(context, {}, pair_types, P::falsity(), std::array{num(4)});
    CPPL_CHECK(empty.has_value());
    CPPL_CHECK(!refl(context, empty->membership));
}

CPPL_TEST(family_checks_even_unused_arguments_and_refuses_malformed_declarations) {
    const k::Context context;
    const auto body = eq(var(0), var(0));
    const std::array one{num(1)};
    CPPL_CHECK(!k::apply_family(context, {}, pair_types, body, {}));
    CPPL_CHECK(!k::apply_family(context, {}, {}, body, {}));
    CPPL_CHECK(!k::apply_family(context, {}, pair_types, body, std::array{T::literal(k::kBoolean, 1)}));
    CPPL_CHECK(!k::apply_family(context, {}, pair_types, body, std::array{var(0)}));
    CPPL_CHECK(!k::apply_family(context, {}, pair_types, body, std::array{T::call(k::DefId{9}, {})}));
    CPPL_CHECK(!k::apply_family(context, pair_types, pair_types, eq(var(2), var(0)), one));
    CPPL_CHECK(!k::apply_family(context, {}, std::array{z, bit}, body, one));
    CPPL_CHECK(!k::expand_membership(context, pair_types, body, one));
    CPPL_CHECK(!k::expand_membership(context, {}, body, {}));
    const std::array invalid{z, k::Type::integer(0, k::Signedness::Unsigned)};
    CPPL_CHECK(!k::apply_family(context, {}, invalid, P::falsity(), one));
    CPPL_CHECK(!k::expand_membership(context, pair_types, eq(var(1), var(0)),
                                     std::array{var(std::numeric_limits<std::uint32_t>::max()), num(0)}));
    auto quantified = k::Forall{z, k::Box<P>{body}};
    const auto saved = std::move(quantified.body);
    const auto damaged = P{std::move(quantified)};
    CPPL_CHECK(saved.get_if() != nullptr);
    CPPL_CHECK(!k::apply_family(context, {}, pair_types, damaged, one));
}

CPPL_TEST(family_expansion_is_bounded_before_copying) {
    const k::Context context;
    auto body = eq(var(0), var(0));
    for (unsigned i = 0; i < 10; ++i)
        body = P::conjunction(body, body);
    auto actual = num(0);
    for (unsigned i = 0; i < 9; ++i)
        actual = add(actual, actual);
    CPPL_CHECK(!k::expand_membership(context, pair_types, body, std::array{num(4), actual}));
    auto deep = eq(var(1), var(0));
    for (unsigned i = 0; i < 257; ++i)
        deep = P::for_all(z, std::move(deep));
    CPPL_CHECK(!k::apply_family(context, {}, pair_types, deep, std::array{num(1)}));
    std::vector<k::Type> many(34, z);
    std::vector<T> args(33, num(1));
    CPPL_CHECK(!k::apply_family(context, {}, many, body, args));
    many.pop_back();
    args.pop_back();
    CPPL_CHECK(k::apply_family(context, {}, many, eq(var(32), var(0)), args).has_value());
}

CPPL_TEST(family_instances_match_exhaustive_byte_membership_and_wide_boundaries) {
    const k::Context context;
    for (const std::uint16_t width : std::array<std::uint16_t, 4>{8, 16, 32, 64}) {
        const k::IntType word{width, k::Signedness::Unsigned};
        const k::Type carrier{word};
        const auto limit = (k::Wide{1} << width) - 1;
        const auto actual = [&](k::Wide n) {
            return T::literal(word, n);
        };
        const auto body = P::equality(carrier, var(0), T::primitive(k::PrimOp::AddWrap, word, {var(1), actual(1)}));
        const auto cases = width == 8 ? 256 : 4;
        const auto sample = [&](int i) -> k::Wide {
            return width == 8 || i < 2 ? i : limit - (3 - i);
        };
        for (int i = 0; i < cases; ++i) {
            const auto idx = sample(i);
            const auto family =
                k::apply_family(context, {}, std::array{carrier, carrier}, body, std::array{actual(idx)});
            CPPL_CHECK(family.has_value());
            for (int j = 0; j < cases; ++j) {
                const auto value = sample(j);
                const auto goal = k::instantiate(family->membership, actual(value));
                CPPL_CHECK(refl(context, goal) == (value == (idx == limit ? 0 : idx + 1)));
            }
        }
    }
}

CPPL_TEST(recursive_specializations_match_an_independent_iteration_at_every_rank) {
    k::Context context;
    const auto id = k::define_recursive(context, k::DefId{7}, recurrence(), k::kMaxExpandedRank);
    CPPL_CHECK(id.has_value());
    CPPL_CHECK(id->value == 8 + k::kMaxExpandedRank);
    CPPL_CHECK(context.definition_count() == k::kMaxExpandedRank + 2);
    for (int x = -2; x <= 2; ++x) {
        k::Wide expected = x;
        for (std::uint32_t rank = 0; rank <= k::kMaxExpandedRank; ++rank) {
            const auto term = T::call(k::DefId{8 + rank}, {num(x), num(-3)});
            CPPL_CHECK(refl(context, eq(term, num(expected))));
            CPPL_CHECK(!refl(context, eq(term, num(expected + 1))));
            expected += static_cast<k::Wide>(rank) - 3;
        }
    }
}

CPPL_TEST(recursion_rejects_bad_ranks_cycles_and_malformed_equations_even_at_zero) {
    k::Context context;
    const k::DefId first{10};
    CPPL_CHECK(!k::define_recursive(context, first, recurrence(), -1));
    CPPL_CHECK(!k::define_recursive(context, first, recurrence(), k::kMaxExpandedRank + 1));
    constexpr auto last = std::numeric_limits<std::uint32_t>::max();
    CPPL_CHECK(!k::define_recursive(context, k::DefId{last - 1}, recurrence(), 1));
    auto bad = recurrence();
    bad.parameters.resize(33, z);
    CPPL_CHECK(!k::define_recursive(context, first, bad, 0));
    bad = recurrence();
    bad.step = var(4);
    CPPL_CHECK(!k::define_recursive(context, first, bad, 0));
    bad.step = T::literal(k::kBoolean, 0);
    CPPL_CHECK(!k::define_recursive(context, first, bad, 0));
    bad.step = add(num(1), T::call(first, {var(3), var(2), var(1), var(0)}));
    CPPL_CHECK(!k::define_recursive(context, first, bad, 1));
    bad = recurrence();
    bad.base = T::call(first, {var(1), var(0), num(0), num(1)});
    CPPL_CHECK(!k::define_recursive(context, first, bad, 0));
    bad.base = T::literal(k::kBoolean, 0);
    CPPL_CHECK(!k::define_recursive(context, first, bad, 0));
    CPPL_CHECK(context.definition_count() == 0);
    const auto highest = k::define_recursive(context, k::DefId{last - 1}, recurrence(), 0);
    CPPL_CHECK(highest.has_value());
    CPPL_CHECK(highest->value == last);
    CPPL_CHECK(refl(context, eq(T::call(*highest, {num(9), num(2)}), num(9))));
}

CPPL_TEST(recursive_admission_is_atomic_and_invalidates_old_acceptances_only_on_commit) {
    k::Context context;
    CPPL_CHECK(context.define({k::DefId{15}, "existing", {}, z, num(7)}).has_value());
    const auto before = k::check(context, eq(num(1), num(1)), k::ProofTerm::reflexivity(), {});
    CPPL_CHECK(before.has_value());
    CPPL_CHECK(!k::define_recursive(context, k::DefId{10}, recurrence(), 5));
    CPPL_CHECK(context.definition_count() == 1);
    CPPL_CHECK(before->matches_context(context));
    CPPL_CHECK(k::define_recursive(context, k::DefId{10}, recurrence(), 3).has_value());
    CPPL_CHECK(!before->matches_context(context));
    CPPL_CHECK(refl(context, eq(T::call(k::DefId{15}, {}), num(7))));
}
