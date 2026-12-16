// The mathematical integers `@Z` in the kernel (SPEC.md 19.1, ARITH-001;
// KERNEL.md 2-5, 9, 12; RFC 0026).
//
// `@Z` is the integer type of width 0, signed: every integer is a value, and
// wrapping into it is the identity. The primitives keep their definitions, so
// at `@Z` addition, subtraction and multiplication are exact, order is the
// order of the integers, `convert` into `@Z` is exact and `convert` out of it
// wraps. Representability is not a primitive of `@Z`, and `int(0, unsigned)` is
// no type at all.
//
// Every test calls the real kernel API and builds its evidence by hand. Each
// rule is exercised with valid evidence that must be accepted and the nearest
// invalid evidence that must be refused; in particular, a claim true of `@Z` and
// false of a machine type is refused at the machine type, a fold that would
// leave the magnitude the kernel holds is refused rather than wrapped, and a
// false claim has no small certificate the kernel accepts.

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

namespace {

namespace k = cppl::kernel;

const k::IntType kZ = k::kMathInteger;
const k::IntType kU8{8, k::Signedness::Unsigned};
const k::IntType kI8{8, k::Signedness::Signed};
const k::IntType kU64{64, k::Signedness::Unsigned};

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

k::Term lit(const k::IntType& type, k::Wide value) {
    return k::Term::literal(type, value);
}

k::Term prim(k::PrimOp op, const k::IntType& type, std::vector<k::Term> operands) {
    return k::Term::primitive(op, type, std::move(operands));
}

k::Term add(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return prim(k::PrimOp::AddWrap, type, {std::move(lhs), std::move(rhs)});
}

k::Term sub(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return prim(k::PrimOp::SubWrap, type, {std::move(lhs), std::move(rhs)});
}

k::Term mul(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return prim(k::PrimOp::MulWrap, type, {std::move(lhs), std::move(rhs)});
}

k::Term to(const k::IntType& type, k::Term operand) {
    return prim(k::PrimOp::Convert, type, {std::move(operand)});
}

k::Proposition eq(const k::IntType& type, k::Term lhs, k::Term rhs) {
    return k::Proposition::equality(k::Type{type}, std::move(lhs), std::move(rhs));
}

// The condition `op(a, b)` holds.
k::Proposition holds(k::PrimOp op, const k::IntType& type, k::Term a, k::Term b) {
    return eq(k::kBoolean, prim(op, type, {std::move(a), std::move(b)}), lit(k::kBoolean, 1));
}

k::Proposition over(const k::IntType& type, k::Proposition body) {
    return k::Proposition::for_all(k::Type{type}, std::move(body));
}

bool accepted(const k::Proposition& goal, const k::ProofTerm& proof) {
    return k::check({}, goal, proof, k::CoreLimits{}).has_value();
}

std::optional<k::RejectionKind> rejection(const k::Proposition& goal, const k::ProofTerm& proof) {
    const auto result = k::check({}, goal, proof, k::CoreLimits{});
    if (result.has_value())
        return std::nullopt;
    return result.error().kind;
}

// `forall x : T. refl`.
k::ProofTerm by_reflexivity(const k::IntType& type) {
    return k::ProofTerm::forall_introduction(k::Type{type}, k::ProofTerm::reflexivity());
}

// A Farkas sum of the system's standing constraints with multipliers 1 to 3,
// found by trying them all: an untrusted producer in miniature, whose answer
// only the kernel's certificate checker decides.
std::optional<k::ArithmeticCertificate> small_farkas(const k::ArithmeticSystem& system) {
    const std::size_t count = system.constraints.size();
    if (count > 9)
        return std::nullopt;
    std::size_t combinations = 1;
    for (std::size_t index = 0; index < count; ++index)
        combinations *= 4;
    for (std::size_t code = 1; code < combinations; ++code) {
        std::vector<std::pair<std::uint32_t, k::Wide>> multipliers;
        std::size_t rest = code;
        for (std::uint32_t position = 0; position < count; ++position, rest /= 4) {
            if (rest % 4 != 0)
                multipliers.emplace_back(position, static_cast<k::Wide>(rest % 4));
        }
        k::ArithmeticCertificate certificate{k::FarkasSum{multipliers}};
        if (k::refutes(system, certificate, k::CoreLimits{}).has_value())
            return certificate;
    }
    return std::nullopt;
}

// Closes `forall x : T. premises -> goal` by linear arithmetic over the
// premises, with the first small certificate the kernel's own checker takes for
// the system the kernel states. None when there is none.
std::optional<k::ProofTerm> linear_proof(const k::IntType& type, const std::vector<k::Proposition>& premises,
                                         const k::Proposition& goal) {
    const std::vector<k::Type> locals{k::Type{type}};
    const auto system = k::arithmetic_system({}, premises, goal, k::CoreLimits{}, locals);
    if (!system)
        return std::nullopt;
    auto certificate = small_farkas(*system);
    if (!certificate)
        return std::nullopt;
    std::vector<k::ArithmeticFact> facts;
    for (std::size_t index = 0; index < premises.size(); ++index) {
        const auto hypothesis = static_cast<std::uint32_t>(premises.size() - 1 - index);
        facts.push_back(k::ArithmeticFact{
            premises[index], k::Box<k::ProofTerm>{k::ProofTerm::hypothesis(k::HypothesisIndex{hypothesis})}});
    }
    k::ProofTerm body = k::ProofTerm::linear_arithmetic(std::move(facts), std::move(*certificate));
    for (std::size_t index = premises.size(); index > 0; --index)
        body = k::ProofTerm::implication_introduction(premises[index - 1], std::move(body));
    return k::ProofTerm::forall_introduction(k::Type{type}, std::move(body));
}

k::Proposition stated(const std::vector<k::Proposition>& premises, k::Proposition goal) {
    for (std::size_t index = premises.size(); index > 0; --index)
        goal = k::Proposition::implication(premises[index - 1], std::move(goal));
    return goal;
}

// The claim is proved by the small certificate found for it, and the kernel
// accepts exactly that proof.
bool proved(const k::IntType& type, const std::vector<k::Proposition>& premises, const k::Proposition& goal) {
    const auto proof = linear_proof(type, premises, goal);
    return proof.has_value() && accepted(over(type, stated(premises, goal)), *proof);
}

} // namespace

// ---- the type ----

CPPL_TEST(z_is_a_supported_type_and_int_zero_unsigned_is_not) {
    CPPL_CHECK(k::is_supported(kZ));
    CPPL_CHECK(k::is_unbounded(kZ));
    CPPL_CHECK(!k::is_machine(kZ));
    CPPL_CHECK(!k::is_supported(k::IntType{0, k::Signedness::Unsigned}));
    CPPL_CHECK(!k::is_supported(k::IntType{65, k::Signedness::Signed}));
    CPPL_CHECK(k::describe(kZ) == "z");
    // A binder of the unsupported type makes the goal malformed.
    const k::IntType natural{0, k::Signedness::Unsigned};
    CPPL_CHECK(rejection(over(natural, eq(natural, var(0), var(0))), by_reflexivity(natural)) ==
               k::RejectionKind::MalformedProposition);
}

CPPL_TEST(z_literals_beyond_every_machine_type_are_values_up_to_the_magnitude_the_kernel_holds) {
    const k::Wide big = k::Wide{1} << 100;
    CPPL_CHECK(accepted(eq(kZ, lit(kZ, big), lit(kZ, big)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(accepted(eq(kZ, lit(kZ, k::kUnboundedMagnitude), lit(kZ, k::kUnboundedMagnitude)),
                        k::ProofTerm::reflexivity()));
    // -2^127 is a Wide but beyond the magnitude: a malformed literal.
    const k::Wide least = -k::kUnboundedMagnitude - 1;
    CPPL_CHECK(rejection(eq(kZ, lit(kZ, least), lit(kZ, least)), k::ProofTerm::reflexivity()) ==
               k::RejectionKind::MalformedProposition);
}

CPPL_TEST(z_and_a_machine_type_are_different_types) {
    CPPL_CHECK(rejection(eq(kZ, lit(kU8, 1), lit(kZ, 1)), k::ProofTerm::reflexivity()) ==
               k::RejectionKind::MalformedProposition);
    CPPL_CHECK(rejection(over(kZ, eq(kI8, var(0), var(0))), by_reflexivity(kZ)) ==
               k::RejectionKind::MalformedProposition);
    CPPL_CHECK(rejection(over(kZ, eq(kZ, add(kZ, var(0), lit(kI8, 1)), var(0))), by_reflexivity(kZ)) ==
               k::RejectionKind::MalformedProposition);
}

CPPL_TEST(representability_is_not_a_primitive_of_z) {
    for (const auto op : {k::PrimOp::AddFits, k::PrimOp::SubFits, k::PrimOp::MulFits}) {
        const auto goal = over(kZ, eq(k::kBoolean, prim(op, kZ, {var(0), lit(kZ, 1)}), lit(k::kBoolean, 1)));
        CPPL_CHECK(rejection(goal, by_reflexivity(kZ)) == k::RejectionKind::MalformedProposition);
    }
    // Negation stays a primitive of u1 alone.
    CPPL_CHECK(rejection(over(kZ, eq(kZ, prim(k::PrimOp::Not, kZ, {var(0)}), var(0))), by_reflexivity(kZ)) ==
               k::RejectionKind::MalformedProposition);
}

// ---- normalization ----

CPPL_TEST(z_ring_identities_hold_by_reflexivity) {
    // z + 1 - 1 == z, (z + 1) * (z + 1) == z * z + 2 * z + 1.
    CPPL_CHECK(
        accepted(over(kZ, eq(kZ, sub(kZ, add(kZ, var(0), lit(kZ, 1)), lit(kZ, 1)), var(0))), by_reflexivity(kZ)));
    const k::Term succ = add(kZ, var(0), lit(kZ, 1));
    const k::Term square = add(kZ, add(kZ, mul(kZ, var(0), var(0)), mul(kZ, lit(kZ, 2), var(0))), lit(kZ, 1));
    CPPL_CHECK(accepted(over(kZ, eq(kZ, mul(kZ, succ, succ), square)), by_reflexivity(kZ)));
    // A wrong identity is refused.
    CPPL_CHECK(rejection(over(kZ, eq(kZ, mul(kZ, succ, succ), add(kZ, square, lit(kZ, 1)))), by_reflexivity(kZ)) ==
               k::RejectionKind::NotDefinitionallyEqual);
}

CPPL_TEST(z_arithmetic_is_exact_where_machine_arithmetic_wraps) {
    // 2^64 * 2^62 is 2^126 at z; at u64 it is 0.
    const k::Wide two64 = k::Wide{1} << 64;
    CPPL_CHECK(accepted(eq(kZ, mul(kZ, lit(kZ, two64), lit(kZ, k::Wide{1} << 62)), lit(kZ, k::Wide{1} << 126)),
                        k::ProofTerm::reflexivity()));
    // 255 + 1 is 256 at z, never 0.
    CPPL_CHECK(accepted(eq(kZ, add(kZ, lit(kZ, 255), lit(kZ, 1)), lit(kZ, 256)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(rejection(eq(kZ, add(kZ, lit(kZ, 255), lit(kZ, 1)), lit(kZ, 0)), k::ProofTerm::reflexivity()) ==
               k::RejectionKind::NotDefinitionallyEqual);
    // -1 is a value of z, not the maximum of anything.
    CPPL_CHECK(accepted(eq(kZ, sub(kZ, lit(kZ, 0), lit(kZ, 1)), lit(kZ, -1)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(rejection(eq(kZ, sub(kZ, lit(kZ, 0), lit(kZ, 1)), lit(kZ, (k::Wide{1} << 64) - 1)),
                         k::ProofTerm::reflexivity()) == k::RejectionKind::NotDefinitionallyEqual);
}

CPPL_TEST(a_z_fold_leaving_the_magnitude_rejects_rather_than_wraps) {
    const k::Proposition sum = eq(kZ, add(kZ, lit(kZ, k::kUnboundedMagnitude), lit(kZ, 1)), lit(kZ, 0));
    CPPL_CHECK(rejection(sum, k::ProofTerm::reflexivity()) == k::RejectionKind::CoreFailure);
    const k::Term huge = lit(kZ, k::Wide{1} << 100);
    CPPL_CHECK(rejection(eq(kZ, mul(kZ, huge, huge), lit(kZ, 0)), k::ProofTerm::reflexivity()) ==
               k::RejectionKind::CoreFailure);
    // A coefficient overflowing under a variable rejects too.
    CPPL_CHECK(rejection(over(kZ, eq(kZ, mul(kZ, mul(kZ, var(0), huge), huge), var(0))), by_reflexivity(kZ)) ==
               k::RejectionKind::CoreFailure);
    // The magnitude itself negates exactly.
    CPPL_CHECK(accepted(eq(kZ, sub(kZ, lit(kZ, 0), lit(kZ, k::kUnboundedMagnitude)), lit(kZ, -k::kUnboundedMagnitude)),
                        k::ProofTerm::reflexivity()));
}

CPPL_TEST(z_order_folds_only_literals_and_identical_operands) {
    const auto normal = [](const k::Term& term) {
        const auto result = k::normalize({}, term, k::CoreLimits{});
        CPPL_CHECK(result.has_value());
        return *result;
    };
    CPPL_CHECK(normal(prim(k::PrimOp::Less, kZ, {lit(kZ, -5), lit(kZ, 3)})) == lit(k::kBoolean, 1));
    CPPL_CHECK(normal(prim(k::PrimOp::Less, kZ, {var(0), var(0)})) == lit(k::kBoolean, 0));
    // At i8 nothing is below -128 and nothing above 127; at z both stay open.
    CPPL_CHECK(normal(prim(k::PrimOp::Less, kI8, {var(0), lit(kI8, -128)})) == lit(k::kBoolean, 0));
    CPPL_CHECK(normal(prim(k::PrimOp::Less, kZ, {var(0), lit(kZ, -128)})) ==
               prim(k::PrimOp::Less, kZ, {var(0), lit(kZ, -128)}));
    CPPL_CHECK(normal(prim(k::PrimOp::Less, kI8, {lit(kI8, 127), var(0)})) == lit(k::kBoolean, 0));
    CPPL_CHECK(normal(prim(k::PrimOp::Less, kZ, {lit(kZ, 127), var(0)})) ==
               prim(k::PrimOp::Less, kZ, {lit(kZ, 127), var(0)}));
    // Nor is any value a least or greatest value of z: not zero, not the
    // edges of i64.
    for (const k::Wide edge : {k::Wide{0}, k::Wide{-1}, -(k::Wide{1} << 63), (k::Wide{1} << 63) - 1}) {
        CPPL_CHECK(normal(prim(k::PrimOp::Less, kZ, {var(0), lit(kZ, edge)})) ==
                   prim(k::PrimOp::Less, kZ, {var(0), lit(kZ, edge)}));
        CPPL_CHECK(normal(prim(k::PrimOp::Less, kZ, {lit(kZ, edge), var(0)})) ==
                   prim(k::PrimOp::Less, kZ, {lit(kZ, edge), var(0)}));
    }
}

CPPL_TEST(z_division_is_total_and_truncating) {
    const auto quot = [](k::Wide a, k::Wide b) {
        return prim(k::PrimOp::Quotient, kZ, {lit(kZ, a), lit(kZ, b)});
    };
    const auto rem = [](k::Wide a, k::Wide b) {
        return prim(k::PrimOp::Remainder, kZ, {lit(kZ, a), lit(kZ, b)});
    };
    CPPL_CHECK(accepted(eq(kZ, quot(-7, 2), lit(kZ, -3)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(accepted(eq(kZ, rem(-7, 2), lit(kZ, -1)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(accepted(eq(kZ, quot(7, 0), lit(kZ, 0)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(accepted(eq(kZ, rem(7, 0), lit(kZ, 7)), k::ProofTerm::reflexivity()));
    // The floor quotient is not the one.
    CPPL_CHECK(rejection(eq(kZ, quot(-7, 2), lit(kZ, -4)), k::ProofTerm::reflexivity()) ==
               k::RejectionKind::NotDefinitionallyEqual);
    // Beyond 64 bits.
    const k::Wide big = (k::Wide{1} << 100) + 1;
    CPPL_CHECK(accepted(eq(kZ, quot(big, 2), lit(kZ, k::Wide{1} << 99)), k::ProofTerm::reflexivity()));
    // Over -1 a quotient is the exact negation: nothing wraps at z.
    CPPL_CHECK(
        accepted(over(kZ, eq(kZ, prim(k::PrimOp::Quotient, kZ, {var(0), lit(kZ, -1)}), sub(kZ, lit(kZ, 0), var(0)))),
                 by_reflexivity(kZ)));
    CPPL_CHECK(accepted(eq(kZ, quot(k::kUnboundedMagnitude, -1), lit(kZ, -k::kUnboundedMagnitude)),
                        k::ProofTerm::reflexivity()));
}

CPPL_TEST(an_integer_past_the_magnitude_folds_to_no_other_integer) {
    // Typing refuses a literal of -2^127 at z. Folding it alone keeps its value,
    // and dividing it, whose quotient by -1 is 2^127, fails.
    const k::Wide least = -k::kUnboundedMagnitude - 1;
    const auto normal = [](const k::Term& term) {
        return k::normalize({}, term, k::CoreLimits{});
    };
    CPPL_CHECK(normal(to(kZ, lit(kZ, least))) == lit(kZ, least));
    for (const auto op : {k::PrimOp::Quotient, k::PrimOp::Remainder}) {
        for (const k::Wide divisor : {k::Wide{1}, k::Wide{-1}, k::Wide{2}}) {
            CPPL_CHECK(!normal(prim(op, kZ, {lit(kZ, least), lit(kZ, divisor)})).has_value());
        }
    }
    // Every product of two integers is an integer, however large.
    const k::Term huge = lit(kZ, k::Wide{1} << 100);
    CPPL_CHECK(normal(prim(k::PrimOp::MulFits, kZ, {huge, huge})) == lit(k::kBoolean, 1));
}

CPPL_TEST(conversion_into_z_is_exact_and_out_of_z_wraps) {
    // Of literals: u8 255 is 255 at z; i8 -1 is -1; z 256 is 0 at u8 and z -1
    // is 2^64 - 1 at u64.
    CPPL_CHECK(accepted(eq(kZ, to(kZ, lit(kU8, 255)), lit(kZ, 255)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(accepted(eq(kZ, to(kZ, lit(kI8, -1)), lit(kZ, -1)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(accepted(eq(kU8, to(kU8, lit(kZ, 256)), lit(kU8, 0)), k::ProofTerm::reflexivity()));
    CPPL_CHECK(
        accepted(eq(kU64, to(kU64, lit(kZ, -1)), lit(kU64, (k::Wide{1} << 64) - 1)), k::ProofTerm::reflexivity()));
    // Of a variable: the sum of two converted u8 values is not reduced.
    const k::Term x = to(kZ, var(0));
    CPPL_CHECK(accepted(over(kU8, eq(kZ, add(kZ, x, x), mul(kZ, lit(kZ, 2), x))), by_reflexivity(kU8)));
    // A conversion of z to z stays a term, and a conversion's operand may be z.
    CPPL_CHECK(accepted(over(kZ, eq(kU8, to(kU8, var(0)), to(kU8, var(0)))), by_reflexivity(kZ)));
}

// ---- linear arithmetic ----

CPPL_TEST(a_claim_true_of_z_and_false_of_a_machine_type_is_proved_only_at_z) {
    // z < z + 1 holds of every integer; x < x + 1 fails at u8's maximum.
    const auto at = [](const k::IntType& type) {
        return holds(k::PrimOp::Less, type, var(0), add(type, var(0), lit(type, 1)));
    };
    CPPL_CHECK(proved(kZ, {}, at(kZ)));
    CPPL_CHECK(!linear_proof(kU8, {}, at(kU8)).has_value());
    // The certificate z's system takes is refused for u8's.
    const std::vector<k::Type> z_locals{k::Type{kZ}};
    const auto z_system = k::arithmetic_system({}, {}, at(kZ), k::CoreLimits{}, z_locals);
    CPPL_CHECK(z_system.has_value());
    const auto certificate = small_farkas(*z_system);
    CPPL_CHECK(certificate.has_value());
    const auto u8_goal = over(kU8, at(kU8));
    CPPL_CHECK(rejection(u8_goal, k::ProofTerm::forall_introduction(
                                      k::Type{kU8}, k::ProofTerm::linear_arithmetic({}, *certificate))) ==
               k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(a_z_value_variable_is_unbounded) {
    // The system for `z <= 255` states no range of z: one variable, and only
    // the negated goal.
    const std::vector<k::Type> locals{k::Type{kZ}};
    const auto goal = holds(k::PrimOp::LessEqual, kZ, var(0), lit(kZ, 255));
    const auto system = k::arithmetic_system({}, {}, goal, k::CoreLimits{}, locals);
    CPPL_CHECK(system.has_value());
    CPPL_CHECK_EQ(system->variables.size(), std::size_t{1});
    CPPL_CHECK_EQ(system->constraints.size(), std::size_t{1});
    // ... so the claim, false of z = 256, has no certificate; at u8 it holds.
    CPPL_CHECK(!linear_proof(kZ, {}, goal).has_value());
    CPPL_CHECK(proved(kU8, {}, holds(k::PrimOp::LessEqual, kU8, var(0), lit(kU8, 255))));
}

CPPL_TEST(a_z_sum_has_no_wrap_variable) {
    // z + z + 3 is one expression over one variable, with no multiple of a
    // modulus and no bound.
    const std::vector<k::Type> locals{k::Type{kZ}};
    const auto goal = eq(kZ, add(kZ, add(kZ, var(0), var(0)), lit(kZ, 3)), lit(kZ, 3));
    const auto system = k::arithmetic_system({}, {}, goal, k::CoreLimits{}, locals);
    CPPL_CHECK(system.has_value());
    CPPL_CHECK_EQ(system->variables.size(), std::size_t{1});
    CPPL_CHECK(system->variables[0].role == k::VariableRole::Value);
    CPPL_CHECK(system->constraints.empty());
    CPPL_CHECK_EQ(system->disjunctions.size(), std::size_t{1});
}

CPPL_TEST(a_machine_value_converted_into_z_keeps_its_range) {
    // forall x : u8. @Z(x) <= 255, and @Z(x) + 1 > @Z(x) without wrapping.
    const k::Term x = to(kZ, var(0));
    CPPL_CHECK(proved(kU8, {}, holds(k::PrimOp::LessEqual, kZ, x, lit(kZ, 255))));
    CPPL_CHECK(proved(kU8, {}, holds(k::PrimOp::Less, kZ, x, add(kZ, x, lit(kZ, 1)))));
    // An i8 value converted into z is at least -128, and not at least -127.
    const k::Term y = to(kZ, var(0));
    CPPL_CHECK(proved(kI8, {}, holds(k::PrimOp::LessEqual, kZ, lit(kZ, -128), y)));
    CPPL_CHECK(!linear_proof(kI8, {}, holds(k::PrimOp::LessEqual, kZ, lit(kZ, -127), y)).has_value());
}

CPPL_TEST(a_z_value_converted_to_a_machine_type_is_reduced_by_a_multiple_of_its_modulus) {
    // forall z : z. 0 <= z && z <= 255 -> @Z(u8(z)) == z, from the premises;
    // without the upper premise it is false (z = 256) and has no certificate.
    const k::Term back = to(kZ, to(kU8, var(0)));
    const k::Proposition low = holds(k::PrimOp::LessEqual, kZ, lit(kZ, 0), var(0));
    const k::Proposition high = holds(k::PrimOp::LessEqual, kZ, var(0), lit(kZ, 255));
    const k::Proposition round_trip = eq(kZ, back, var(0));
    const std::vector<k::Type> locals{k::Type{kZ}};
    const std::vector<k::Proposition> premises{low, high};
    const auto system = k::arithmetic_system({}, premises, round_trip, k::CoreLimits{}, locals);
    CPPL_CHECK(system.has_value());
    bool wraps = false;
    for (const auto& variable : system->variables)
        wraps = wraps || variable.role == k::VariableRole::Wrap;
    CPPL_CHECK(wraps);
    CPPL_CHECK(!linear_proof(kZ, {low}, round_trip).has_value());
    CPPL_CHECK(!linear_proof(kZ, {high}, round_trip).has_value());
}

CPPL_TEST(a_z_remainder_by_a_constant_is_bounded_with_the_dividend_sign) {
    const k::Term r = prim(k::PrimOp::Remainder, kZ, {var(0), lit(kZ, 3)});
    CPPL_CHECK(proved(kZ, {}, holds(k::PrimOp::LessEqual, kZ, r, lit(kZ, 2))));
    CPPL_CHECK(proved(kZ, {}, holds(k::PrimOp::LessEqual, kZ, lit(kZ, -2), r)));
    // It is not always at least 0: -1 % 3 is -1.
    CPPL_CHECK(!linear_proof(kZ, {}, holds(k::PrimOp::LessEqual, kZ, lit(kZ, 0), r)).has_value());
}

// ---- other rules at z ----

CPPL_TEST(an_existential_over_z_takes_a_witness_no_machine_type_holds) {
    const k::Wide big = k::Wide{1} << 100;
    const k::Proposition body = eq(kZ, var(0), lit(kZ, big));
    const k::Proposition goal = k::Proposition::exists(k::Type{kZ}, body);
    CPPL_CHECK(accepted(
        goal, k::ProofTerm::existential_introduction(k::Type{kZ}, lit(kZ, big), body, k::ProofTerm::reflexivity())));
    CPPL_CHECK(rejection(goal, k::ProofTerm::existential_introduction(k::Type{kZ}, lit(kZ, big + 1), body,
                                                                      k::ProofTerm::reflexivity())) ==
               k::RejectionKind::NotDefinitionallyEqual);
}

CPPL_TEST(z_has_no_unsigned_induction_principle) {
    const k::Proposition body = eq(kZ, var(0), var(0));
    CPPL_CHECK(
        rejection(over(kZ, body), k::ProofTerm::unsigned_induction(
                                      k::Type{kZ}, k::ProofTerm::reflexivity(),
                                      k::ProofTerm::forall_introduction(k::Type{kZ}, k::ProofTerm::reflexivity()))) ==
        k::RejectionKind::ProofShapeMismatch);
}

CPPL_TEST(conditional_elimination_selects_between_z_values) {
    // forall z : z. (z < 0 ? 0 - z : z) >= 0, case by case.
    const k::Term condition = prim(k::PrimOp::Less, kZ, {var(0), lit(kZ, 0)});
    const k::Term negated = sub(kZ, lit(kZ, 0), var(0));
    const k::Term selected = prim(k::PrimOp::Select, kZ, {condition, negated, var(0)});
    const k::Proposition goal = holds(k::PrimOp::LessEqual, kZ, lit(kZ, 0), selected);
    // Both arms by linear arithmetic from the arm's condition.
    const auto arm = [](const k::Term& value, bool negative) -> std::optional<k::ProofTerm> {
        const k::Proposition premise =
            eq(k::kBoolean, prim(k::PrimOp::Less, kZ, {var(0), lit(kZ, 0)}), lit(k::kBoolean, negative ? 1 : 0));
        const k::Proposition claim = holds(k::PrimOp::LessEqual, kZ, lit(kZ, 0), value);
        const auto proof = linear_proof(kZ, {premise}, claim);
        if (!proof)
            return std::nullopt;
        // linear_proof binds its own forall; take its body.
        return *std::get<k::ForallIntroduction>(proof->node).body;
    };
    const auto first = arm(negated, true);
    const auto second = arm(var(0), false);
    CPPL_CHECK(first.has_value() && second.has_value());
    const k::Proposition motive = holds(k::PrimOp::LessEqual, kZ, lit(kZ, 0), var(0));
    const k::ProofTerm split =
        k::ProofTerm::conditional_elimination(k::Type{kZ}, condition, negated, var(0), motive, *first, *second);
    CPPL_CHECK(accepted(over(kZ, goal), k::ProofTerm::forall_introduction(k::Type{kZ}, split)));
}
