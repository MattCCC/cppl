// Evaluation order, value categories and library functions on integers, as
// each probe of probes/expressions.cpp states its result.
#include "integer.hpp"
#include "rows.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <string>
#include <utility>
#include <vector>

namespace semantics::reference {

namespace {

const Integer word = Integer::power_of_two(32);

Integer as_unsigned(const Integer& value, std::size_t bits) {
    return value.modulo_power(bits);
}
Integer as_signed(const Integer& value, std::size_t bits) {
    const Integer wrapped = value.modulo_power(bits);
    return wrapped >= Integer::power_of_two(bits - 1) ? wrapped - Integer::power_of_two(bits) : wrapped;
}

// The number of digits of the binary numeral, [bit.pow.two]/5.
std::int64_t width_of(const Integer& value) {
    std::int64_t width = 0;
    while (Integer::power_of_two(static_cast<std::size_t>(width)) <= value)
        ++width;
    return width;
}

Outcome log_then(const Events& events, const Integer& scale, const Integer& value) {
    return Outcome::value(events.number() * scale + value);
}

void order_of_operands(Rows& rows) {
    for (std::int64_t a = 0; a < 3; ++a)
        for (std::int64_t b = 0; b < 3; ++b) {
            // [expr.ass]/1: the right operand is sequenced before the left.
            Events right_first;
            right_first << 2 << 1;
            if (b == 0)
                rows.state("assignment_order", {a}, log_then(right_first, 16, a));
            rows.state("compound_assignment_order", {a, b}, log_then(right_first, 16, a + b));
            // [expr.shift]/4: the left operand is sequenced before the right.
            Events left_first;
            left_first << 1 << 2;
            rows.state("shift_operand_order", {a, b}, log_then(left_first, 16, a * (std::int64_t{1} << b)));
            // [dcl.init.list]/4: the clauses of a braced list in order.
            rows.state("braced_order", {a, b}, log_then(left_first, 256, a * 16 + b));
            // [intro.execution]/10, [expr.call]/8: these two orders are open.
            rows.state(Tier::Formal, "additive_operand_order", {a, b},
                       {log_then(left_first, 16, a + b), log_then(right_first, 16, a + b)});
            rows.state(Tier::Formal, "argument_order", {a, b},
                       {log_then(left_first, 256, a * 16 + b), log_then(right_first, 256, a * 16 + b)});
        }
    // [class.base.init]/13.3: members in the order of their declarations.
    Events members;
    members << 1 << 2;
    rows.state("member_initialization_order", {}, log_then(members, 256, 3 * 16 + 5));
}

void selected_operands(Rows& rows) {
    for (std::int64_t a = 0; a < 2; ++a)
        for (std::int64_t b = 0; b < 2; ++b)
            for (std::int64_t c = 0; c < 2; ++c) {
                // [expr.log.and]/1, [expr.log.or]/1
                Events events;
                events << 1;
                if (a == 1)
                    events << 2;
                events << 3;
                if (b == 0)
                    events << 4;
                events << (a == 1 && b == 1 ? 5 : 6) << (b == 1 || c == 1 ? 7 : 8);
                rows.value("logical_short_circuit", {a, b, c}, events.number());
                // [expr.cond]/1: one of the last two operands is evaluated.
                Events one;
                one << (a == 1 ? 1 : 2);
                rows.state("conditional_one_arm", {a, b, c}, log_then(one, 16, a == 1 ? b : c));
                rows.value("defaulted_equality", {a, b, c}, a == b && b == c ? 2 : 1);
            }
    // [expr.cond]/7: both operands become unsigned, whichever is chosen.
    for (const std::int64_t value : std::initializer_list<std::int64_t>{-1, 0, 1, 2147483647, -2147483648})
        for (std::int64_t a = 0; a < 2; ++a)
            rows.value("conditional_common_type", {a, value}, as_unsigned(value, 32));
    for (const std::int64_t a : {0, 1})
        for (const std::int64_t value : {0, 1, 255})
            rows.value("conditional_literal_arm", {a, value}, a != 0 ? 7 : value);
    // [expr.cond]/4, /7: no conversion is needed for the first; an lvalue and a
    // prvalue of one type make a prvalue, which the assignment after it leaves.
    for (const std::int64_t a : {0, 1})
        for (const std::int64_t value : {0, 1, 255}) {
            rows.value("conditional_deduced_arm", {a, value}, a != 0 ? 7 : value);
            rows.value("conditional_makes_value", {a, value}, a != 0 ? value : 7);
        }
}

void initialization(Rows& rows) {
    for (const std::int64_t value : {0, 1, 255}) {
        // [class.base.init]/9, [dcl.init.aggr]/5
        rows.value("default_member_initializer", {value}, Integer(value * 256 + 11) * 65536 + (7 * 256 + 11));
        // [dcl.fct.default]/1
        for (const std::int64_t scale : {0, 1, 5})
            rows.value("default_argument", {value, scale}, Integer(value * 3) * word + value * scale);
        // [over.match.best]: an exact match is better than a conversion.
        rows.value("overload_resolution", {value}, 0x123);
    }
    // [dcl.enum]/5, [conv.integral]: Red, Green and Blue are 0, 1 and 2.
    for (std::int64_t a = 0; a < 2; ++a)
        for (std::int64_t b = 0; b < 2; ++b) {
            const std::int64_t left = a == 0 ? 0 : 2;
            const std::int64_t right = b == 0 ? 1 : 2;
            rows.value("enumeration_conversion", {a, b}, left * 4 + right * 16 + (left == right ? 1 : 0));
        }
    // [lex.icon]/3: the first type of the list that has the value.
    const std::array<Integer, 8> literals{Integer(-1), word - 1, Integer::power_of_two(64) - 1, 0, word.quotient(2), 97,
                                          1,           1000000};
    for (std::size_t i = 0; i < literals.size(); ++i)
        rows.value("literal_types", {static_cast<std::int64_t>(i)}, literals[i]);
    rows.value("wide_literal", {}, 2147483648);
    // [expr.pre.incr]: uint8_t wraps, int32_t must not overflow.
    const Integer least = -Integer::power_of_two(31);
    for (const std::int64_t a : {0, 1, 254, 255})
        for (const Integer& b : {least, least + 1, least + 2, Integer(0), Integer(5)}) {
            const Integer small = as_unsigned(a + 1, 8);
            rows.state("increment_and_decrement", {a, b},
                       b - 2 < least ? Outcome::undefined() : Outcome::value(small * word * 16 + (b - 2)));
        }
}

void library(Rows& rows, Random random, std::int64_t samples) {
    std::vector<Integer> wide{0, 1, 2, 3, 127, 128};
    for (const std::size_t bits : {31U, 32U, 63U})
        for (const std::int64_t offset : {-1, 0, 1})
            wide.push_back(Integer::power_of_two(bits) + offset);
    wide.push_back(Integer::power_of_two(64) - 1);
    const auto bit_width = [&](Tier tier, const Integer& value) {
        rows.state(tier, "library_bit_width", {value},
                   {Outcome::value(width_of(value) * 256 + width_of(as_unsigned(value, 32)))});
    };
    for (const Integer& value : wide)
        bit_width(Tier::Formal, value);

    const auto pair = [&](Tier tier, const Integer& a, const Integer& b) {
        const bool less = a < b;
        // [alg.min.max], [swappable.requirements]
        rows.state(tier, "library_extrema", {a, b}, {Outcome::value(less ? b - a : a - b)});
        rows.state(tier, "library_swap", {a, b}, {Outcome::value(as_unsigned(b, 32) * word + as_unsigned(a, 32))});
        // [expr.spaceship]/4, [compare.syn]: lt 1, gt 2, eq 4, neq 8, lteq 16, less 32.
        const std::int64_t order = less ? 1 + 8 + 16 + 32 : a == b ? 4 + 16 : 2 + 8;
        rows.state(tier, "three_way_comparison", {a, b}, {Outcome::value(order)});
    };
    const Integer least = -Integer::power_of_two(63);
    const std::array<Integer, 5> corners{least, Integer(-1), Integer(0), Integer(1), -least - 1};
    for (const Integer& a : corners)
        for (const Integer& b : corners)
            pair(Tier::Formal, a, b);
    for (std::int64_t i = 0; i < samples; ++i) {
        const Integer a = as_signed(static_cast<std::int64_t>(random.next()), 64);
        const Integer b = as_signed(static_cast<std::int64_t>(random.next()), 64);
        pair(Tier::Host, a, b);
        bit_width(Tier::Host, as_unsigned(a, static_cast<std::size_t>(random.below(64)) + 1));
    }
    // [numeric.limits.members]/4
    const std::array<Integer, 4> limits{word - 1, -least - 1, Integer::power_of_two(64) - 1,
                                        Integer::power_of_two(64) - 1};
    for (std::size_t i = 0; i < limits.size(); ++i)
        rows.value("library_limits", {static_cast<std::int64_t>(i)}, limits[i]);
}

} // namespace

void expressions(Rows& rows, Random random, std::int64_t samples) {
    order_of_operands(rows);
    selected_operands(rows);
    initialization(rows);
    library(rows, random, samples);
}

} // namespace semantics::reference
