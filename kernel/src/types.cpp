#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <string>

namespace cppl::kernel {

namespace {

bool is_supported_width(const IntType& type) {
    return type.width >= 1 && type.width <= 64;
}

using Unsigned = WideUnsigned;

// The absolute value of `value` as a magnitude, correct for the least Wide too.
Unsigned magnitude(Wide value) {
    const auto bits = static_cast<Unsigned>(value);
    return value < 0 ? ~bits + 1 : bits;
}

// Restoring long division on magnitudes, one bit at a time above 64 bits.
void divide_magnitudes(Unsigned numerator, Unsigned denominator, Unsigned& quotient, Unsigned& rest) {
    if ((numerator >> 64) == 0 && (denominator >> 64) == 0) {
        const auto low_numerator = static_cast<std::uint64_t>(numerator);
        const auto low_denominator = static_cast<std::uint64_t>(denominator);
        quotient = low_numerator / low_denominator;
        rest = low_numerator % low_denominator;
        return;
    }

    quotient = 0;
    rest = 0;
    for (int bit = 127; bit >= 0; --bit) {
        rest = (rest << 1) | ((numerator >> bit) & 1);
        if (rest >= denominator) {
            rest -= denominator;
            quotient |= Unsigned{1} << bit;
        }
    }
}

} // namespace

// C++'s quotient, truncated toward zero, which is also the quotient of `@Z` and
// `@N` (SPEC.md ARITH-007, SPEC.md CXXTYPE-011).
Wide divide(Wide numerator, Wide denominator) {
    Unsigned quotient = 0;
    Unsigned rest = 0;
    divide_magnitudes(magnitude(numerator), magnitude(denominator), quotient, rest);
    const bool negative = (numerator < 0) != (denominator < 0);
    return static_cast<Wide>(negative ? ~quotient + 1 : quotient);
}

Wide remainder(Wide numerator, Wide denominator) {
    Unsigned quotient = 0;
    Unsigned rest = 0;
    divide_magnitudes(magnitude(numerator), magnitude(denominator), quotient, rest);
    return static_cast<Wide>(numerator < 0 ? ~rest + 1 : rest);
}

bool is_machine(const IntType& type) {
    return is_supported_width(type) &&
           (type.signedness == Signedness::Signed || type.signedness == Signedness::Unsigned);
}

bool is_unbounded(const IntType& type) {
    return type == kMathInteger;
}

bool is_supported(const IntType& type) {
    return is_machine(type) || is_unbounded(type);
}

bool is_supported(const Type& type) {
    std::size_t nodes = 0;
    const auto valid = [&](auto&& self, const Type& current, unsigned depth) -> bool {
        if (++nodes > 4096 || depth > 64)
            return false;
        if (current.is_integer())
            return is_supported(current.integer_type());
        if (current.is_float()) {
            const FloatFormat format = std::get<FloatType>(current.node).format;
            return format == FloatFormat::Binary32 || format == FloatFormat::Binary64;
        }
        if (current.is_indexed()) {
            const auto& indexed = std::get<IndexedType>(current.node);
            // A domain of no components admits no observation, and a malformed
            // one carrying other than a single element type is not a type.
            if (indexed.element.size() != 1 || indexed.extent <= 0)
                return false;
            return self(self, indexed.element[0], depth + 1);
        }
        const auto& value = std::get<ValueType>(current.node);
        if (value.identity.empty() || value.identity.size() > 4096 || value.projections.size() > 256)
            return false;
        for (const auto& projection : value.projections)
            if (!self(self, projection, depth + 1))
                return false;
        return true;
    };
    return valid(valid, type, 0);
}

Wide minimum_value(const IntType& type) {
    if (!is_machine(type) || type.signedness == Signedness::Unsigned) {
        return 0;
    }
    return -(Wide{1} << (type.width - 1));
}

Wide maximum_value(const IntType& type) {
    if (!is_machine(type)) {
        return 0;
    }
    if (type.signedness == Signedness::Signed) {
        return (Wide{1} << (type.width - 1)) - 1;
    }
    return (Wide{1} << type.width) - 1;
}

bool is_representable(const IntType& type, Wide value) {
    // The bound on the integers this core represents (SPEC.md CXXTYPE-014,
    // KERNEL.md 3): past it a value is refused, never wrapped.
    if (is_unbounded(type)) {
        return value >= -kUnboundedMagnitude && value <= kUnboundedMagnitude;
    }
    if (!is_machine(type)) {
        return false;
    }
    return value >= minimum_value(type) && value <= maximum_value(type);
}

Wide wrap_into(const IntType& type, Wide value) {
    if (is_unbounded(type)) {
        return value;
    }
    if (!is_machine(type)) {
        return 0;
    }
    const auto modulus = static_cast<Unsigned>(Wide{1} << type.width);
    const auto truncated = static_cast<Unsigned>(value) & (modulus - 1u);
    if (type.signedness == Signedness::Signed && truncated >= (modulus >> 1)) {
        return static_cast<Wide>(truncated) - static_cast<Wide>(modulus);
    }
    return static_cast<Wide>(truncated);
}

std::string describe(Wide value) {
    if (value == 0) {
        return "0";
    }
    Unsigned rest = magnitude(value);
    std::string digits;
    while (rest != 0) {
        digits.push_back(static_cast<char>('0' + static_cast<int>(rest % 10u)));
        rest /= 10u;
    }
    if (value < 0) {
        digits.push_back('-');
    }
    return {digits.rbegin(), digits.rend()};
}

std::string describe(const IntType& type) {
    // No machine type prints as `z`, so the printed forms of distinct types
    // stay distinct (KERNEL.md 2).
    if (is_unbounded(type)) {
        return "z";
    }
    std::string text = type.signedness == Signedness::Signed ? "i" : "u";
    text += std::to_string(type.width);
    return text;
}

std::string describe(FloatFormat format) {
    switch (format) {
        case FloatFormat::Binary32:
            return "binary32";
        case FloatFormat::Binary64:
            return "binary64";
    }
    return "binary?";
}

std::string describe(const Type& type) {
    if (type.is_integer()) {
        return describe(type.integer_type());
    }
    // No integer type prints as `float`, so the printed forms stay distinct.
    if (type.is_float()) {
        return "float(" + describe(std::get<FloatType>(type.node).format) + ")";
    }
    if (type.is_indexed()) {
        const auto& indexed = std::get<IndexedType>(type.node);
        const std::string element = indexed.element.size() == 1 ? describe(indexed.element[0]) : "?";
        return "indexed[" + describe(indexed.extent) + "]{" + element + "}";
    }
    const auto& value = std::get<ValueType>(type.node);
    std::string result = "value[" + std::to_string(value.identity.size()) + ":" + value.identity + "]{";
    for (const auto& projection : value.projections)
        result += describe(projection) + ";";
    return result + "}";
}

} // namespace cppl::kernel
