// The terms the lowering states for `<<`, `>>`, `&`, `|`, `^` and `~`
// (compiler/obligations/src/bits.cpp), checked against the host's own
// operators.
//
// Each term is built over opaque variables, so the lowering takes the path it
// takes for an unknown operand: a constant mask as remainder runs, two unknowns
// bit by bit, a count that is not a constant as a selection over every count.
// The literal values are then substituted and the kernel normalizes the
// result. Where C++ defines the operation and the verifier's obligations hold,
// the normal form must be the literal the host computes; a different literal
// would mean the lowering states a value the program does not compute. Widths
// 32 and 64 use the host's native types and operators; every other width is
// the same arithmetic reduced into its two's-complement range. Operands are
// drawn from a fixed seed, so a failure reproduces.

#include "bits.hpp"
#include "coverage_bit_values.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/expr.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace k = cppl::kernel;
namespace bits = cppl::obligations::detail;
using Wide = k::Wide;

bool is_signed(const k::IntType& type) {
    return type.signedness == k::Signedness::Signed;
}

Wide least(const k::IntType& type) {
    return is_signed(type) ? -(Wide{1} << (type.width - 1)) : Wide{0};
}

Wide most(const k::IntType& type) {
    return is_signed(type) ? (Wide{1} << (type.width - 1)) - 1 : (Wide{1} << type.width) - 1;
}

Wide reduce(const k::IntType& type, Wide value) {
    const k::WideUnsigned modulus = k::WideUnsigned{1} << type.width;
    const auto residue = static_cast<Wide>(static_cast<k::WideUnsigned>(value) & (modulus - 1u));
    return is_signed(type) && residue > most(type) ? residue - static_cast<Wide>(modulus) : residue;
}

// A fixed-seed xorshift generator: the same operands on every run.
class Draw {
  public:
    Wide next(const k::IntType& type) {
        state_ ^= state_ << 13u;
        state_ ^= state_ >> 7u;
        state_ ^= state_ << 17u;
        return reduce(type, static_cast<Wide>(state_));
    }

  private:
    std::uint64_t state_ = 0x9E3779B97F4A7C15ull;
};

// The values every width is tried at: its extremes, the small ones, the
// alternating and single-bit patterns, and drawn ones.
std::vector<Wide> operands(const k::IntType& type, Draw& draw) {
    std::vector<Wide> values{least(type),
                             most(type),
                             0,
                             reduce(type, 1),
                             reduce(type, -1),
                             most(type) / 2,
                             reduce(type, static_cast<Wide>(0x5555555555555555ull)),
                             reduce(type, static_cast<Wide>(0xAAAAAAAAAAAAAAAAull)),
                             reduce(type, Wide{1} << (type.width - 1))};
    for (unsigned position = 0; position < type.width; position += 7) {
        values.push_back(reduce(type, Wide{1} << position));
        values.push_back(reduce(type, (Wide{1} << position) - 1));
    }
    for (int index = 0; index < 6; ++index) {
        values.push_back(draw.next(type));
    }
    return values;
}

k::Term var(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

// The normal form of `term` with #0 := inner and, where given, #1 := outer.
std::optional<Wide> evaluate(const k::Term& term, Wide inner, const k::IntType& inner_type,
                             std::optional<std::pair<Wide, k::IntType>> outer = std::nullopt) {
    k::Term closed = k::instantiate(term, k::Term::literal(inner_type, inner));
    if (outer) {
        closed = k::instantiate(closed, k::Term::literal(outer->second, outer->first));
    }
    const k::Context none;
    const auto normal = k::normalize(none, closed);
    if (!normal) {
        return std::nullopt;
    }
    if (const auto* folded = std::get_if<k::Literal>(&normal->node)) {
        return folded->value;
    }
    return std::nullopt;
}

// ---- the host's operators ----------------------------------------------------

Wide host_bitwise(bits::BitOperation operation, const k::IntType& type, Wide a, Wide b) {
    if (type.width == 64 || type.width == 32) {
        const auto apply = [&](auto x, auto y) -> Wide {
            switch (operation) {
                case bits::BitOperation::And:
                    return static_cast<Wide>(x & y);
                case bits::BitOperation::Or:
                    return static_cast<Wide>(x | y);
                case bits::BitOperation::Xor:
                    return static_cast<Wide>(x ^ y);
            }
            return 0;
        };
        if (type.width == 64) {
            return is_signed(type) ? apply(static_cast<std::int64_t>(a), static_cast<std::int64_t>(b))
                                   : apply(static_cast<std::uint64_t>(a), static_cast<std::uint64_t>(b));
        }
        return is_signed(type) ? apply(static_cast<std::int32_t>(a), static_cast<std::int32_t>(b))
                               : apply(static_cast<std::uint32_t>(a), static_cast<std::uint32_t>(b));
    }
    const auto x = static_cast<k::WideUnsigned>(a);
    const auto y = static_cast<k::WideUnsigned>(b);
    switch (operation) {
        case bits::BitOperation::And:
            return reduce(type, static_cast<Wide>(x & y));
        case bits::BitOperation::Or:
            return reduce(type, static_cast<Wide>(x | y));
        case bits::BitOperation::Xor:
            return reduce(type, static_cast<Wide>(x ^ y));
    }
    return 0;
}

// Whether the verifier lets the shift's value be used: a count below the width
// and, for a signed type, a nonnegative operand and, shifting left, a result
// the type holds. Every such shift is defined in every C++ mode.
bool admitted(bool left, const k::IntType& type, Wide value, unsigned count) {
    if (count >= type.width) {
        return false;
    }
    if (!is_signed(type)) {
        return true;
    }
    return value >= 0 && (!left || value <= (most(type) >> count));
}

Wide host_shift(bool left, const k::IntType& type, Wide value, unsigned count) {
    if (type.width == 64) {
        if (is_signed(type)) {
            const auto x = static_cast<std::int64_t>(value);
            return left ? static_cast<Wide>(x << count) : static_cast<Wide>(x >> count);
        }
        const auto x = static_cast<std::uint64_t>(value);
        return left ? static_cast<Wide>(x << count) : static_cast<Wide>(x >> count);
    }
    if (type.width == 32) {
        if (is_signed(type)) {
            const auto x = static_cast<std::int32_t>(value);
            return left ? static_cast<Wide>(x << count) : static_cast<Wide>(x >> count);
        }
        const auto x = static_cast<std::uint32_t>(value);
        return left ? static_cast<Wide>(x << count) : static_cast<Wide>(x >> count);
    }
    const Wide scale = Wide{1} << count;
    return left ? reduce(type, value * scale) : value / scale;
}

std::vector<k::IntType> every_type() {
    std::vector<k::IntType> types;
    for (std::uint16_t width = 1; width <= 64; ++width) {
        types.push_back(k::IntType{width, k::Signedness::Unsigned});
        types.push_back(k::IntType{width, k::Signedness::Signed});
    }
    return types;
}

std::string where(const std::string& what, const k::IntType& type, Wide a, Wide b) {
    return what + " at " + k::describe(k::Type{type}) + " (" + k::describe(a) + ", " + k::describe(b) + ")";
}

void expect_value(const std::optional<Wide>& actual, Wide expected, const std::string& what) {
    if (!actual) {
        ::cppl::testing::fail(__FILE__, __LINE__, what + ": the term does not normalize to a literal");
    }
    if (*actual != expected) {
        ::cppl::testing::fail(__FILE__, __LINE__,
                              what + ": the term denotes " + k::describe(*actual) + " and C++ computes " +
                                  k::describe(expected));
    }
}

} // namespace

// Two unknown operands are decomposed bit by bit. Substituting any two values
// must give exactly the host's `&`, `|` and `^`, at every width, signed or not.
//
// SPEC: ARITH-005, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037
CPPL_TEST(bitwise_of_two_unknowns_is_the_host_operation_at_every_width) {
    Draw draw;
    for (const k::IntType& type : every_type()) {
        const std::vector<Wide> values = operands(type, draw);
        for (const auto operation : {bits::BitOperation::And, bits::BitOperation::Or, bits::BitOperation::Xor}) {
            const k::Term term = bits::bitwise(operation, type, var(1), var(0));
            for (std::size_t index = 0; index + 1 < values.size(); index += 3) {
                const Wide a = values[index];
                const Wide b = values[index + 1];
                expect_value(evaluate(term, b, type, std::pair{a, type}), host_bitwise(operation, type, a, b),
                             where("two unknowns", type, a, b));
            }
        }
    }
}

// SPEC: ARITH-005, CONSTRUCT-036, CONSTRUCT-037. Compare both independent
// lowerings, including expressions which differ in just the subtracted term.
CPPL_TEST(bit_cancellation_requires_the_entire_intersection) {
    using B = cppl::vir::BinaryOp;
    using O = bits::BitOperation;
    namespace coverage = cppl::obligations::detail::coverage_bits;
    for (const auto& t : every_type()) {
        const auto a = var(1);
        const auto b = var(0);
        CPPL_CHECK(bits::bitwise(O::Xor, t, a, a) == k::Term::literal(t, 0));
        CPPL_CHECK(coverage::bitwise(B::BitXor, t, a, a) == k::Term::literal(t, 0));
        if (is_signed(t))
            continue;
        const auto pair = bits::bitwise(O::Xor, t, a, b);
        CPPL_CHECK(bits::bitwise(O::Xor, t, a, pair) == b);
        CPPL_CHECK(bits::bitwise(O::Xor, t, pair, b) == a);
        CPPL_CHECK(coverage::bitwise(B::BitXor, t, pair, a) == b);
        CPPL_CHECK(coverage::bitwise(B::BitXor, t, b, pair) == a);
    }
    const k::IntType t{8, k::Signedness::Unsigned};
    auto almost = bits::bitwise(O::Xor, t, var(1), var(0));
    auto& rhs = std::get<k::Prim>(almost.node).arguments[1];
    std::get<k::Prim>(rhs.node).arguments[1] = k::Term::literal(t, 0);
    const auto still_xor = bits::bitwise(O::Xor, t, almost, var(0));
    CPPL_CHECK(still_xor == coverage::bitwise(B::BitXor, t, almost, var(0)));
    expect_value(evaluate(still_xor, 1, t, std::pair{Wide{1}, t}), 3, "missing intersection");
}

CPPL_TEST(bit_runs_must_be_disjoint_before_addition) {
    using B = cppl::vir::BinaryOp;
    using O = bits::BitOperation;
    using P = k::PrimOp;
    namespace coverage = cppl::obligations::detail::coverage_bits;
    const k::IntType t{8, k::Signedness::Unsigned};
    const auto rem = [&](unsigned index, Wide divisor) {
        return k::Term::primitive(P::Remainder, t, {var(index), k::Term::literal(t, divisor)});
    };
    const auto check = [&](const k::Term& upper, const k::Term& lower, bool disjoint, Wide expected) {
        const auto term = bits::bitwise(O::Or, t, upper, lower);
        CPPL_CHECK(term == coverage::bitwise(B::BitOr, t, upper, lower));
        CPPL_CHECK((std::get<k::Prim>(term.node).op == P::AddWrap) == disjoint);
        expect_value(evaluate(term, 17, t, std::pair{Wide{7}, t}), expected, "separated runs");
    };
    const auto run = [&](Wide high, Wide low, unsigned index) {
        return k::Term::primitive(P::SubWrap, t, {rem(0, high), rem(index, low)});
    };
    check(run(32, 8, 0), rem(1, 8), true, 23);
    check(run(32, 8, 1), rem(1, 8), false, 15);
    check(run(15, 8, 0), rem(1, 8), false, 7);
    check(run(30, 5, 0), rem(1, 5), false, 15);
    check(run(32, 4, 0), rem(1, 8), false, 23);
}

// A constant operand is a mask: the value's bits are kept, set or flipped by
// remainder runs. Every mask pattern, on either side of the operator.
//
// SPEC: ARITH-005, CONSTRUCT-021, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037
CPPL_TEST(bitwise_with_a_constant_mask_is_the_host_operation_at_every_width) {
    Draw draw;
    for (const k::IntType& type : every_type()) {
        const std::vector<Wide> values = operands(type, draw);
        const std::vector<Wide> masks = operands(type, draw);
        for (const auto operation : {bits::BitOperation::And, bits::BitOperation::Or, bits::BitOperation::Xor}) {
            for (const Wide mask : masks) {
                const k::Term right = bits::bitwise(operation, type, var(0), k::Term::literal(type, mask));
                const k::Term left = bits::bitwise(operation, type, k::Term::literal(type, mask), var(0));
                for (std::size_t index = 0; index < values.size(); index += 2) {
                    const Wide value = values[index];
                    const Wide expected = host_bitwise(operation, type, value, mask);
                    expect_value(evaluate(right, value, type), expected, where("value with mask", type, value, mask));
                    expect_value(evaluate(left, value, type), expected, where("mask with value", type, mask, value));
                }
            }
        }
    }
}

// Two literal operands fold to the host's result directly, and `~x`, which
// the bridge states as `x ^ ~0`, is the greatest value less `x` unsigned and
// `-1 - x` signed, at the extremes included.
//
// SPEC: CONSTRUCT-021
CPPL_TEST(complement_and_folded_constants_are_the_host_operation) {
    Draw draw;
    for (const k::IntType& type : every_type()) {
        const k::Term inverted =
            bits::bitwise(bits::BitOperation::Xor, type, var(0), k::Term::literal(type, reduce(type, -1)));
        for (const Wide value : operands(type, draw)) {
            const Wide expected = is_signed(type) ? -1 - value : most(type) - value;
            expect_value(evaluate(inverted, value, type), expected, where("complement", type, value, -1));
            for (const auto operation : {bits::BitOperation::And, bits::BitOperation::Or, bits::BitOperation::Xor}) {
                const k::Term folded =
                    bits::bitwise(operation, type, k::Term::literal(type, value), k::Term::literal(type, most(type)));
                const auto constant = bits::constant_value(folded);
                CPPL_CHECK(constant.has_value());
                expect_value(constant, host_bitwise(operation, type, value, most(type)),
                             where("two constants", type, value, most(type)));
            }
        }
    }
}

// A shift by a constant count, at every count below the width: where the
// verifier admits the shift, the product or quotient by the power of two is
// the host's `<<` or `>>`.
//
// SPEC: ARITH-005, CONSTRUCT-033, CONSTRUCT-034, DEFINEDBEHAVIOR-004, DEFINEDBEHAVIOR-005
CPPL_TEST(shift_by_a_constant_is_the_host_shift_wherever_it_is_admitted) {
    Draw draw;
    const k::IntType count_type{32, k::Signedness::Signed};
    std::size_t compared = 0;
    for (const k::IntType& type : every_type()) {
        const std::vector<Wide> values = operands(type, draw);
        for (unsigned count = 0; count < type.width; ++count) {
            for (const bool left : {true, false}) {
                const k::Term term =
                    bits::shifted(left, false, type, var(0), count_type, k::Term::literal(count_type, count));
                for (const Wide value : values) {
                    if (!admitted(left, type, value, count)) {
                        continue;
                    }
                    expect_value(evaluate(term, value, type), host_shift(left, type, value, count),
                                 where(left ? "left shift" : "right shift", type, value, count));
                    ++compared;
                }
            }
        }
    }
    // The admission filter must leave most shifts to compare, signed ones too.
    CPPL_CHECK(compared > 20000);
}

// C++20 defines a shift of every operand by a count below the width: a left
// shift is the product reduced, a signed right shift rounds down. This test
// is itself C++23, so the host's operators are that definition, negative
// operands and results the type cannot hold included.
//
// SPEC: ARITH-005, ARITH-014, DEFINEDBEHAVIOR-004
CPPL_TEST(shift_of_every_operand_is_the_host_shift_from_cplusplus_20) {
    Draw draw;
    const k::IntType count_type{32, k::Signedness::Signed};
    std::size_t negative = 0;
    for (const k::IntType& type : {k::IntType{32, k::Signedness::Signed}, k::IntType{32, k::Signedness::Unsigned},
                                   k::IntType{64, k::Signedness::Signed}, k::IntType{64, k::Signedness::Unsigned}}) {
        const std::vector<Wide> values = operands(type, draw);
        for (unsigned count = 0; count < type.width; ++count) {
            for (const bool left : {true, false}) {
                const k::Term term =
                    bits::shifted(left, true, type, var(0), count_type, k::Term::literal(count_type, count));
                for (const Wide value : values) {
                    expect_value(evaluate(term, value, type), host_shift(left, type, value, count),
                                 where(left ? "C++20 left shift" : "C++20 right shift", type, value, count));
                    negative += value < 0 ? 1U : 0U;
                }
            }
        }
    }
    CPPL_CHECK(negative > 1000);
}

// A count that is not a constant selects among the powers of two by its value.
// Every count is tried through the selection, for counts of a signed, an
// unsigned and a narrow type: a narrow count type reaches only the counts it
// can hold, and those must still select their own power.
//
// SPEC: ARITH-005, DEFINEDBEHAVIOR-004
CPPL_TEST(shift_by_an_unknown_count_selects_the_counted_power) {
    Draw draw;
    const std::vector<k::IntType> count_types{
        k::IntType{32, k::Signedness::Signed}, k::IntType{64, k::Signedness::Unsigned},
        k::IntType{8, k::Signedness::Unsigned}, k::IntType{4, k::Signedness::Signed}};
    std::size_t compared = 0;
    for (const k::IntType& type : every_type()) {
        const std::vector<Wide> values = operands(type, draw);
        for (const k::IntType& count_type : count_types) {
            for (const bool left : {true, false}) {
                const k::Term term = bits::shifted(left, false, type, var(1), count_type, var(0));
                for (unsigned count = 0; count < type.width && count <= most(count_type); ++count) {
                    for (std::size_t index = count % 3; index < values.size(); index += 5) {
                        const Wide value = values[index];
                        if (!admitted(left, type, value, count)) {
                            continue;
                        }
                        expect_value(
                            evaluate(term, count, count_type, std::pair{value, type}),
                            host_shift(left, type, value, count),
                            where(left ? "left shift by unknown" : "right shift by unknown", type, value, count));
                        ++compared;
                    }
                }
            }
        }
    }
    CPPL_CHECK(compared > 5000);
}

// The bound a signed left shift owes, `x <= max >> k`, holds of a nonnegative
// operand exactly when `x * 2^k` is a value of the type: never weaker, which
// would admit an overflow, and never stronger, which would refuse a defined
// shift.
//
// SPEC: DEFINEDBEHAVIOR-005
CPPL_TEST(signed_left_shift_bound_is_exactly_representability) {
    Draw draw;
    for (std::uint16_t width = 1; width <= 64; ++width) {
        const k::IntType type{width, k::Signedness::Signed};
        for (const Wide value : operands(type, draw)) {
            if (value < 0) {
                continue;
            }
            for (std::uint16_t count = 0; count < width; ++count) {
                const bool bounded = value <= bits::greatest_shifted(type, count);
                const bool fits = value * (Wide{1} << count) <= most(type);
                if (bounded != fits) {
                    ::cppl::testing::fail(__FILE__, __LINE__, where("signed left shift bound", type, value, count));
                }
            }
        }
    }
}

// An operand that is not a constant is never folded into one: the lowering
// keeps what it does not know unknown, and folds only what the kernel's own
// normalization decides.
//
// SPEC: ARITH-005
CPPL_TEST(an_unknown_operand_is_not_folded_into_a_constant) {
    const k::IntType type{32, k::Signedness::Unsigned};
    CPPL_CHECK(!bits::constant_value(bits::bitwise(bits::BitOperation::And, type, var(0), k::Term::literal(type, 255)))
                    .has_value());
    CPPL_CHECK(!bits::constant_value(bits::bitwise(bits::BitOperation::Or, type, var(1), var(0))).has_value());
    CPPL_CHECK(
        !bits::constant_value(bits::shifted(true, false, type, var(0), type, k::Term::literal(type, 3))).has_value());
    CPPL_CHECK(
        !bits::constant_value(bits::shifted(false, false, type, k::Term::literal(type, 64), type, var(0))).has_value());
    // `x & 0` is 0 for every `x`: that the normalization decides, which is no
    // guess.
    CPPL_CHECK_EQ(bits::constant_value(bits::bitwise(bits::BitOperation::And, type, var(0), k::Term::literal(type, 0))),
                  std::optional<Wide>{0});
}
