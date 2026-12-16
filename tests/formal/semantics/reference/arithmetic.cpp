// Integer arithmetic of ISO C++23 on integers of any size.
//
//   [basic.fundamental]/1-2, 5  the values of the integer types, two's complement
//   [conv.prom], [conv.integral], [conv.bool]  promotion and conversion
//   [expr.arith.conv]  the common type of two operands
//   [expr.pre]/4       a result its type has no value for is undefined
//   [expr.add], [expr.mul]/4, [expr.shift]/1-3, [expr.bit.and], [expr.xor], [expr.or]
//   [expr.rel], [expr.eq], [expr.ass]/6, [expr.unary.op], [expr.pre.incr]
//
// char is signed and int has 32 bits, as on every target the kernel is built
// for. The overflow builtins are GCC's and Clang's documented contract: the
// exact result, whether it fits the object, and the object holding it wrapped.
#include "integer.hpp"
#include "rows.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace semantics::reference {

namespace {

struct IntegerType {
    std::string name;
    std::size_t bits; // value bits, the sign included
    bool is_signed;
    int rank; // [conv.rank]
};

const std::array<IntegerType, 12> types{{{"bool", 1, false, 0},
                                         {"char", 8, true, 1},
                                         {"i8", 8, true, 1},
                                         {"i16", 16, true, 2},
                                         {"i32", 32, true, 3},
                                         {"i64", 64, true, 4},
                                         {"i128", 128, true, 5},
                                         {"u8", 8, false, 1},
                                         {"u16", 16, false, 2},
                                         {"u32", 32, false, 3},
                                         {"u64", 64, false, 4},
                                         {"u128", 128, false, 5}}};

Integer least(const IntegerType& type) {
    return type.is_signed ? -Integer::power_of_two(type.bits - 1) : Integer(0);
}
Integer greatest(const IntegerType& type) {
    return Integer::power_of_two(type.is_signed ? type.bits - 1 : type.bits) - 1;
}
bool holds(const IntegerType& type, const Integer& value) {
    return least(type) <= value && value <= greatest(type);
}

// [conv.integral]/3: the value of the type congruent modulo 2^bits.
// [conv.bool]: to bool, whether the value is not zero.
Integer converted(const IntegerType& type, const Integer& value) {
    if (type.name == "bool")
        return value.zero() ? 0 : 1;
    const Integer wrapped = value.modulo_power(type.bits);
    return type.is_signed && wrapped > greatest(type) ? wrapped - Integer::power_of_two(type.bits) : wrapped;
}

const IntegerType& named(const std::string& name) {
    for (const auto& type : types)
        if (type.name == name)
            return type;
    std::abort();
}

// Every type of lower rank than int converts to int, which has all its values.
const IntegerType& promoted(const IntegerType& type) {
    return type.rank < 3 ? named("i32") : type;
}

// [expr.arith.conv]/1.3 for promoted operands.
const IntegerType& common(const IntegerType& a, const IntegerType& b) {
    if (a.is_signed == b.is_signed)
        return a.rank >= b.rank ? a : b;
    const IntegerType& with_sign = a.is_signed ? a : b;
    const IntegerType& without = a.is_signed ? b : a;
    if (without.rank >= with_sign.rank)
        return without;
    // Every signed type here has more bits than an unsigned one of lower rank.
    return with_sign;
}

struct Typed {
    const IntegerType* type;
    Integer value;
};

std::optional<Typed> computed(const IntegerType& type, const Integer& exact) {
    if (!type.is_signed)
        return Typed{&type, exact.modulo_power(type.bits)};
    if (!holds(type, exact))
        return std::nullopt;
    return Typed{&type, exact};
}

Integer bitwise(const IntegerType& type, std::int64_t operation, const Integer& x, const Integer& y) {
    const Integer left = x.modulo_power(type.bits);
    const Integer right = y.modulo_power(type.bits);
    Integer result;
    for (std::size_t i = 0; i < type.bits; ++i) {
        const bool a = left.bit(i);
        const bool b = right.bit(i);
        const bool set = operation == 7 ? a && b : operation == 8 ? a || b : a != b;
        if (set)
            result = result + Integer::power_of_two(i);
    }
    return converted(type, result);
}

// Operations 0..9 are + - * / % << >> & | ^.
std::optional<Typed> binary(std::int64_t operation, const Typed& a, const Typed& b) {
    if (operation == 5 || operation == 6) {
        // The type is that of the promoted left operand alone.
        const IntegerType& type = promoted(*a.type);
        if (b.value.negative() || b.value >= Integer(static_cast<std::int64_t>(type.bits)))
            return std::nullopt;
        std::size_t count = 0;
        while (Integer(static_cast<std::int64_t>(count)) < b.value)
            ++count;
        const Integer power = Integer::power_of_two(count);
        if (operation == 5)
            return Typed{&type, converted(type, a.value * power)};
        // x / 2^count rounded towards negative infinity.
        Integer quotient = a.value.quotient(power);
        if (a.value.negative() && !(quotient * power == a.value))
            quotient = quotient - 1;
        return Typed{&type, quotient};
    }
    const IntegerType& type = common(promoted(*a.type), promoted(*b.type));
    const Integer x = converted(type, a.value);
    const Integer y = converted(type, b.value);
    switch (operation) {
        case 0:
            return computed(type, x + y);
        case 1:
            return computed(type, x - y);
        case 2:
            return computed(type, x * y);
        case 3:
        case 4:
            // If a/b has no value in the type, both a/b and a%b are undefined.
            if (y.zero() || !computed(type, x.quotient(y)))
                return std::nullopt;
            return computed(type, operation == 3 ? x.quotient(y) : x.rest(y));
        default:
            return Typed{&type, bitwise(type, operation, x, y)};
    }
}

// What a probe returns: the value converted to the signed 128-bit type.
Outcome returned(const std::optional<Integer>& value) {
    return value ? Outcome::value(converted(named("i128"), *value)) : Outcome::undefined();
}

std::optional<Integer> selected(std::int64_t operation, const Typed& a, const Typed& b) {
    if (operation < 10) {
        const auto result = binary(operation, a, b);
        return result ? std::optional(result->value) : std::nullopt;
    }
    if (operation < 16) {
        const IntegerType& type = common(promoted(*a.type), promoted(*b.type));
        const Integer x = converted(type, a.value);
        const Integer y = converted(type, b.value);
        const std::array<bool, 6> answers{x == y, !(x == y), x<y, x <= y, x> y, x >= y};
        return answers.at(static_cast<std::size_t>(operation - 10)) ? 1 : 0;
    }
    if (operation < 26) {
        const auto result = binary(operation - 16, a, b);
        return result ? std::optional(converted(*a.type, result->value)) : std::nullopt;
    }
    if (operation < 28)
        return converted(*b.type, a.value);
    const std::int64_t which = (operation - 28) % 3;
    const Integer exact = which == 0 ? a.value + b.value : which == 1 ? a.value - b.value : a.value * b.value;
    if (operation < 31)
        return holds(*a.type, exact) ? 0 : 1;
    return converted(*a.type, exact);
}

std::vector<Integer> corners(const IntegerType& type) {
    std::vector<Integer> result{0, 1, least(type), greatest(type)};
    if (type.is_signed)
        result.emplace_back(-1);
    return result;
}

// Corners, their neighbours and the shift counts around every width.
std::vector<Integer> neighbours(const IntegerType& type) {
    std::vector<Integer> result;
    for (const Integer& corner : corners(type))
        for (const std::int64_t offset : {-2, -1, 0, 1, 2})
            result.push_back(corner + offset);
    for (const std::int64_t width : {7, 8, 15, 16, 31, 32, 63, 64, 127, 128})
        result.emplace_back(width);
    return result;
}

Integer arbitrary(const IntegerType& type, Random& random) {
    Integer bits;
    for (int i = 0; i < 3; ++i)
        bits = bits * Integer::power_of_two(48) + static_cast<std::int64_t>(random.next() >> 16U);
    // Short values as often as long ones.
    const auto kept = static_cast<std::size_t>(random.below(static_cast<std::int64_t>(type.bits)) + 1);
    return converted(type, bits.modulo_power(kept));
}

class Pairs {
  public:
    Pairs(Rows& rows, const IntegerType& a, const IntegerType& b) : rows_(rows), a_(a), b_(b) {}

    void state(Tier tier, std::int64_t operation, const Integer& x, const Integer& y) {
        if (operation >= 28 && a_.name == "bool")
            return;
        if (!holds(a_, x) || !holds(b_, y) || !seen_.insert({operation, x.text() + " " + y.text()}).second)
            return;
        rows_.state(tier, "arithmetic_" + a_.name + "_" + b_.name, {operation, x, y},
                    {returned(selected(operation, {&a_, x}, {&b_, y}))});
    }

  private:
    Rows& rows_;
    const IntegerType& a_;
    const IntegerType& b_;
    std::set<std::pair<std::int64_t, std::string>> seen_;
};

void unary(Rows& rows, const IntegerType& type, Tier tier, const Integer& x) {
    const IntegerType& wider = promoted(type);
    const std::string probe = "unary_" + type.name;
    const auto negated = computed(wider, -x);
    rows.state(tier, probe, {0, x}, {returned(negated ? std::optional(negated->value) : std::nullopt)});
    // ~x is -x - 1 in two's complement.
    rows.state(tier, probe, {1, x}, {returned(converted(wider, -x - 1))});
    rows.state(tier, probe, {2, x}, {returned(Integer(x.zero() ? 1 : 0))});
    rows.state(tier, probe, {3, x}, {returned(Integer(x.zero() ? 0 : 1))});
    if (type.name == "bool")
        return;
    // ++x is x += 1.
    for (const std::int64_t step : {1, -1}) {
        const auto result = binary(step == 1 ? 0 : 1, {&type, x}, {&named("i32"), 1});
        rows.state(tier, probe, {step == 1 ? 4 : 5, x},
                   {returned(result ? std::optional(converted(type, result->value)) : std::nullopt)});
    }
}

} // namespace

void arithmetic(Rows& rows, Random random, std::int64_t samples) {
    constexpr std::int64_t operations = 34;
    for (const auto& a : types) {
        for (const auto& b : types) {
            Pairs pairs(rows, a, b);
            const std::int64_t width = static_cast<std::int64_t>(promoted(a).bits);
            for (std::int64_t operation = 0; operation < operations; ++operation) {
                const bool shift = operation == 5 || operation == 6 || operation == 21 || operation == 22;
                const bool conversion = operation == 26 || operation == 27;
                for (const Integer& x : corners(a)) {
                    if (shift)
                        for (const Integer& y :
                             {Integer(-1), Integer(0), Integer(1), Integer(width - 1), Integer(width)})
                            pairs.state(Tier::Formal, operation, x, y);
                    else
                        for (const Integer& y : conversion ? std::vector<Integer>{0} : corners(b))
                            pairs.state(Tier::Formal, operation, x, y);
                }
                const std::vector<Integer> none{0};
                for (const Integer& x : neighbours(a))
                    for (const Integer& y : conversion ? none : shift ? neighbours(b) : corners(b))
                        pairs.state(Tier::Host, operation, x, y);
                if (!conversion)
                    for (const Integer& x : corners(a))
                        for (const Integer& y : neighbours(b))
                            pairs.state(Tier::Host, operation, x, y);
                for (std::int64_t i = 0; i < samples; ++i) {
                    const Integer x = arbitrary(a, random);
                    const Integer y = shift ? Integer(random.below(width)) : arbitrary(b, random);
                    pairs.state(Tier::Host, operation, x, conversion ? Integer(0) : y);
                }
            }
        }
    }
    // Every pair of 8-bit operands.
    for (const char* const a : {"i8", "u8"})
        for (const char* const b : {"i8", "u8"}) {
            Pairs pairs(rows, named(a), named(b));
            for (const std::int64_t operation : {2, 3, 4, 8, 18})
                for (Integer x = least(named(a)); x <= greatest(named(a)); x = x + 1)
                    for (Integer y = least(named(b)); y <= greatest(named(b)); y = y + 1)
                        pairs.state(Tier::Host, operation, x, y);
        }
    for (const auto& type : types) {
        std::set<std::string> seen;
        for (const Integer& x : corners(type))
            if (seen.insert(x.text()).second)
                unary(rows, type, Tier::Formal, x);
        for (const Integer& x : neighbours(type))
            if (holds(type, x) && seen.insert(x.text()).second)
                unary(rows, type, Tier::Host, x);
    }
}

} // namespace semantics::reference
