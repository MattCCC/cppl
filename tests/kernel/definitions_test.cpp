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
#include <string>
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
    const auto expanded =
        k::expand_membership(context, pair_types, parameters, body, std::array{var(0), var(1), num(5)});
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
    CPPL_CHECK(!k::expand_membership(context, {}, pair_types, body, one));
    CPPL_CHECK(!k::expand_membership(context, {}, {}, body, {}));
    const std::array invalid{z, k::Type::integer(0, k::Signedness::Unsigned)};
    CPPL_CHECK(!k::apply_family(context, {}, invalid, P::falsity(), one));
    CPPL_CHECK(!k::expand_membership(context, {}, pair_types, eq(var(1), var(0)),
                                     std::array{var(std::numeric_limits<std::uint32_t>::max()), num(0)}));
    auto quantified = k::Forall{z, k::Box<P>{body}};
    const auto saved = std::move(quantified.body);
    const auto damaged = P{std::move(quantified)};
    CPPL_CHECK(saved.get_if() != nullptr);
    CPPL_CHECK(!k::apply_family(context, {}, pair_types, damaged, one));
}

CPPL_TEST(membership_checks_even_erased_indices_and_carrier) {
    const k::Context context;
    const auto body = P::falsity();
    const auto args = std::array{var(1), var(0)};
    CPPL_CHECK(k::expand_membership(context, pair_types, pair_types, body, args).has_value());
    CPPL_CHECK(!k::expand_membership(context, std::array{bit, z}, pair_types, body, args));
    CPPL_CHECK(!k::expand_membership(context, std::array{z, bit}, pair_types, body, args));
    CPPL_CHECK(!k::expand_membership(context, std::array{z}, pair_types, body, args));
    CPPL_CHECK(!k::expand_membership(context, {}, pair_types, body, std::array{num(0), T::literal(k::kBoolean, 0)}));
    CPPL_CHECK(
        !k::lowering::open_membership(context, pair_types, body, std::array{var(0), T::literal(k::kBoolean, 0)}));
}

CPPL_TEST(open_lowering_preserves_the_types_of_erased_and_converted_arguments) {
    const k::Context context;
    const auto body = eq(var(0), var(0));
    const auto domain = eq(var(1), var(1));
    const auto member = k::lowering::open_membership(context, pair_types, body, std::array{var(0), num(2)}, domain);
    CPPL_CHECK(member.has_value());
    CPPL_CHECK(member->domain == eq(var(0), var(0)));
    CPPL_CHECK(member->member == P::conjunction(eq(num(2), num(2)), eq(var(0), var(0))));
    const auto refl_proof = k::ProofTerm::reflexivity();
    const auto evidence = k::ProofTerm::conjunction_introduction(refl_proof, refl_proof);
    const auto under = [&](const P& goal, const k::Type& binder) {
        return k::check(context, P::for_all(binder, goal), k::ProofTerm::forall_introduction(binder, evidence), {})
            .has_value();
    };
    CPPL_CHECK(under(member->member, z));
    CPPL_CHECK(!under(member->member, bit));
    const auto convert = T::primitive(k::PrimOp::Convert, k::kMathInteger, {var(1)});
    const auto converted =
        k::lowering::open_membership(context, pair_types, eq(convert, convert), std::array{var(0), num(2)});
    CPPL_CHECK(converted.has_value());
    CPPL_CHECK(under(converted->member, z));
    CPPL_CHECK(!under(converted->member, bit));
    const auto nested = P::for_all(z, eq(var(1), var(1)));
    const auto kept = k::lowering::open_membership(context, pair_types, nested, std::array{var(0), var(1)});
    CPPL_CHECK(kept && kept->member == P::conjunction(P::for_all(z, eq(var(2), var(2))), eq(var(0), var(0))));
}

CPPL_TEST(family_and_recursion_preflight_nested_types_and_cumulative_work) {
    k::Context context;
    const auto heavy = k::Type::indexed(k::Type::value(std::string(8192, 'x')), 2);
    auto body = P::for_all(heavy, P::falsity());
    for (unsigned i = 0; i < 8; ++i)
        body = P::conjunction(body, body);
    const auto too_big = k::apply_family(context, {}, pair_types, body, std::array{num(1)});
    CPPL_CHECK(!too_big);
    CPPL_CHECK(too_big.error().kind == k::CoreErrorKind::DepthLimitExceeded);
    const k::RecursiveDefinition large{{heavy}, heavy, var(0), var(0)};
    const auto rejected = k::define_recursive(context, k::DefId{0}, large, k::kMaxExpandedRank);
    CPPL_CHECK(!rejected);
    CPPL_CHECK(rejected.error().kind == k::CoreErrorKind::DepthLimitExceeded);
    CPPL_CHECK(context.definition_count() == 0);
    const std::vector<k::Type> many(33, z);
    auto wide = eq(var(32), var(0));
    for (unsigned i = 0; i < 8; ++i)
        wide = P::conjunction(wide, wide);
    auto big = num(1);
    for (unsigned i = 0; i < 8; ++i)
        big = add(big, big);
    std::vector<T> args(32, num(1));
    args.front() = big;
    const auto cumulative = k::apply_family(context, {}, many, wide, args);
    CPPL_CHECK(!cumulative);
    CPPL_CHECK(cumulative.error().kind == k::CoreErrorKind::DepthLimitExceeded);
}

CPPL_TEST(family_expansion_is_bounded_before_copying) {
    const k::Context context;
    auto body = eq(var(0), var(0));
    for (unsigned i = 0; i < 10; ++i)
        body = P::conjunction(body, body);
    auto actual = num(0);
    for (unsigned i = 0; i < 9; ++i)
        actual = add(actual, actual);
    CPPL_CHECK(!k::expand_membership(context, {}, pair_types, body, std::array{num(4), actual}));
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

// SPEC: EQ-002 EQ-007 FORALL-001 DEP-007 REFINE-015 REFINEOBL-002
// Follow one open term through typing, reduction, substitution, family
// application and proof checking. The oracle computes with ordinary small
// integers, independently of the kernel's normal form and binder order.
CPPL_TEST(reduction_and_specialization_preserve_the_type_and_meaning_of_an_open_family) {
    k::Context context;
    const k::IntType word{3, k::Signedness::Unsigned};
    const k::Type carrier{word};
    const auto literal = [&](int n) {
        return T::literal(word, n);
    };
    const auto successor = [&](T x) {
        return T::primitive(k::PrimOp::AddWrap, word, {std::move(x), literal(1)});
    };
    const k::DefId choose{1};
    const auto body = T::primitive(k::PrimOp::Select, word, {var(2), successor(var(1)), var(0)});
    CPPL_CHECK(context.define({choose, "choose", {bit, carrier, carrier}, carrier, body}).has_value());

    // R(flag, index) = { self | forall y. choose(flag, index, y) = choose(flag, self, y) }.
    const auto selected = [&](T x) {
        return T::call(choose, {var(3), std::move(x), var(0)});
    };
    const auto predicate = P::for_all(carrier, P::equality(carrier, selected(var(2)), selected(var(1))));
    const std::array parameters{bit, carrier, carrier};
    const std::array locals{carrier, bit};
    const auto family = k::apply_family(context, locals, parameters, predicate, std::array{var(0), successor(var(1))});
    CPPL_CHECK(family.has_value());
    CPPL_CHECK(!k::apply_family(context, locals, parameters, predicate, std::array{var(1), var(0)}));
    const auto open = T::call(choose, {var(0), successor(var(1)), var(1)});
    const auto normal = k::normalize(context, open);
    CPPL_CHECK(normal.has_value());
    CPPL_CHECK(k::type_of(context, locals, open) == carrier);
    CPPL_CHECK(k::type_of(context, locals, *normal) == carrier);
    CPPL_CHECK(k::normalize(context, *normal) == *normal);
    CPPL_CHECK(!k::type_of(context, locals, T::call(choose, {var(1), var(0), var(1)})));
    k::CoreLimits exhausted;
    exhausted.max_normalization_steps = 0;
    CPPL_CHECK(!k::normalize(context, open, exhausted));

    const auto proof = k::ProofTerm::forall_introduction(carrier, k::ProofTerm::reflexivity());
    for (int x = 0; x < 8; ++x) {
        for (int flag = 0; flag < 2; ++flag) {
            const auto specialize = [&](const auto& expression) {
                return k::instantiate(k::instantiate(expression, literal(x), 1), T::literal(k::kBoolean, flag));
            };
            const auto expected = literal(flag != 0 ? (x + 2) % 8 : x);
            for (const auto& term : {specialize(open), specialize(*normal)}) {
                CPPL_CHECK(k::type_of(context, {}, term) == carrier);
                CPPL_CHECK(k::normalize(context, term) == expected);
            }
            for (int value = 0; value < 8; ++value) {
                const auto goal = specialize(k::instantiate(family->membership, literal(value)));
                const bool valid = flag == 0 || value == (x + 1) % 8;
                CPPL_CHECK(k::check(context, goal, proof, {}).has_value() == valid);
                CPPL_CHECK(!k::check(context, goal, proof, exhausted));
            }
        }
    }
}

CPPL_TEST(families_keep_their_carrier_and_observation_indices_under_shadowing) {
    const k::Context context;
    const auto record = k::Type::value("Cell", {z, bit});
    const auto cells = k::Type::indexed(record, 4);
    const auto read = [&](T array, T at) {
        return T::project(record, 0, T::element(cells, std::move(array), std::move(at)));
    };
    const auto body = P::exists(z, eq(read(var(2), var(1)), var(0)));
    const auto applied = k::apply_family(context, std::array{cells}, std::array{cells, z}, body, std::array{var(0)});
    CPPL_CHECK(applied.has_value());
    CPPL_CHECK(applied->carrier == z);
    CPPL_CHECK(k::instantiate(applied->membership, num(3)) == P::exists(z, eq(read(var(1), num(3)), var(0))));
    // Same projection types do not change the nominal identity of the index.
    const auto other = k::Type::indexed(k::Type::value("OtherCell", {z, bit}), 4);
    CPPL_CHECK(!k::apply_family(context, std::array{other}, std::array{cells, z}, body, std::array{var(0)}));
    const auto no_indices = k::apply_family(context, {}, std::array{z}, eq(var(0), num(7)), {});
    CPPL_CHECK(no_indices.has_value());
    CPPL_CHECK(refl(context, k::instantiate(no_indices->membership, num(7))));
    CPPL_CHECK(!refl(context, k::instantiate(no_indices->membership, num(8))));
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

CPPL_TEST(recursive_definitions_use_all_parameter_slots_and_the_last_available_id) {
    k::Context context;
    constexpr auto last = std::numeric_limits<std::uint32_t>::max();
    const k::DefId first{last - k::kMaxExpandedRank - 1};
    // Base uses the outermost parameter. Step uses the innermost
    // parameter and the previous result, skipping the rank binder.
    const k::RecursiveDefinition definition{std::vector<k::Type>(32, z), z, var(31), add(var(0), var(2))};
    const auto id = k::define_recursive(context, first, definition, k::kMaxExpandedRank);
    CPPL_CHECK(id.has_value());
    CPPL_CHECK(id->value == last);
    std::vector<T> args(32, num(99));
    args.front() = num(-7);
    args.back() = num(3);
    const auto result = T::call(*id, args);
    CPPL_CHECK(refl(context, eq(result, num(-7 + 3 * static_cast<k::Wide>(k::kMaxExpandedRank)))));
    args.pop_back();
    CPPL_CHECK(!k::type_of(context, {}, T::call(*id, args)));
    k::CoreLimits tiny;
    tiny.max_normalization_steps = 1;
    CPPL_CHECK(!k::normalize(context, result, tiny));
}

CPPL_TEST(recursive_machine_results_wrap_and_collisions_roll_back_at_every_row) {
    const k::IntType byte{8, k::Signedness::Signed};
    const auto literal = [&](int n) {
        return T::literal(byte, n);
    };
    const k::RecursiveDefinition definition{
        {}, k::Type{byte}, literal(127), T::primitive(k::PrimOp::AddWrap, byte, {var(0), literal(1)})};
    k::Context context;
    const auto id = k::define_recursive(context, k::DefId{0}, definition, 2);
    CPPL_CHECK(id.has_value());
    CPPL_CHECK(k::normalize(context, T::call(k::DefId{2}, {})) == literal(-128));
    CPPL_CHECK(k::normalize(context, T::call(*id, {})) == literal(-127));
    CPPL_CHECK(!refl(context, P::equality(k::Type{byte}, T::call(*id, {}), literal(127))));
    for (std::uint32_t collision = 0; collision < 4; ++collision) {
        k::Context occupied;
        const k::DefId reserved{collision};
        CPPL_CHECK(occupied.define({reserved, "prior", {}, z, num(17)}).has_value());
        const auto call = T::call(reserved, {});
        const auto before = k::check(occupied, eq(call, num(17)), k::ProofTerm::reflexivity(), {});
        CPPL_CHECK(before.has_value());
        const auto failed = k::define_recursive(occupied, k::DefId{0}, definition, 2);
        CPPL_CHECK(!failed.has_value());
        CPPL_CHECK(failed.error().kind == k::CoreErrorKind::DuplicateDefinition);
        CPPL_CHECK(occupied.definition_count() == 1);
        CPPL_CHECK(before->matches_context(occupied));
        CPPL_CHECK(k::normalize(occupied, call) == num(17));
    }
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

// All depth-one introduction proofs over pairs of Boolean equalities
// under two binders. Try every pair again with the two variables renamed,
// an additional binder, a context extension and a damaged premise.
CPPL_TEST(exhaustive_boolean_introductions_preserve_scope_and_reject_bad_twins) {
    using E = k::ProofTerm;
    const k::Context empty;
    k::Context extended;
    CPPL_CHECK(extended.define({k::DefId{7}, "spare", {}, z, num(0)}).has_value());
    const std::array terms{T::literal(k::kBoolean, 0), T::literal(k::kBoolean, 1), var(0), var(1)};
    const auto bad = E::hypothesis(k::HypothesisIndex{1});
    const auto refl_proof = E::reflexivity();
    for (unsigned code = 0; code < 256; ++code) {
        const auto a = code % 4, b = (code / 4) % 4, c = (code / 16) % 4, d = code / 64;
        for (bool rename : {false, true}) {
            const auto term = [&](unsigned i) {
                return terms[(rename && i >= 2) ? 5 - i : i];
            };
            const auto left = P::equality(bit, term(a), term(b));
            const auto right = P::equality(bit, term(c), term(d));
            const auto substituted = k::instantiate(k::instantiate(left, terms[0]), terms[1]);
            const auto close = [&](unsigned i) {
                return i < 2 ? terms[i] : terms[rename ? 3 - i : i - 2];
            };
            CPPL_CHECK(substituted == P::equality(bit, close(a), close(b)));
            const auto exercise = [&](P body, E proof, E damaged, bool expected) {
                const auto goal = P::for_all(bit, P::for_all(bit, std::move(body)));
                const auto bind = [&](E p) {
                    return E::forall_introduction(bit, E::forall_introduction(bit, std::move(p)));
                };
                const auto good = bind(std::move(proof));
                CPPL_CHECK(k::check(empty, goal, good, {}).has_value() == expected);
                CPPL_CHECK(k::check(extended, goal, good, {}).has_value() == expected);
                CPPL_CHECK(!k::check(extended, goal, bind(std::move(damaged)), {}));
                const auto weakened = P::for_all(z, goal);
                CPPL_CHECK(k::check(extended, weakened, E::forall_introduction(z, good), {}).has_value() == expected);
                CPPL_CHECK(!k::check(empty, weakened, E::forall_introduction(bit, good), {}));
            };
            exercise(P::conjunction(left, right), E::conjunction_introduction(refl_proof, refl_proof),
                     E::conjunction_introduction(refl_proof, bad), a == b && c == d);
            for (bool use_right : {false, true})
                exercise(P::disjunction(left, right), E::disjunction_introduction(refl_proof, use_right),
                         E::disjunction_introduction(bad, use_right), use_right ? c == d : a == b);
            exercise(P::implication(left, right),
                     E::implication_introduction(left, E::hypothesis(k::HypothesisIndex{0})),
                     E::implication_introduction(left, bad), a == c && b == d);
        }
    }
}
