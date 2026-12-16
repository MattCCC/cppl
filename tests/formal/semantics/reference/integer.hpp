#pragma once

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

// Integers of any size, for expectations that must not rely on the machine
// arithmetic they are about. A magnitude of base 2^32 digits, least first,
// without leading zeros, and a sign that zero never has.
namespace semantics::reference {

class Integer {
  public:
    Integer() = default;
    // NOLINTNEXTLINE(google-explicit-constructor): an integer literal is an Integer
    Integer(std::int64_t value) : negative_(value < 0) {
        auto magnitude = static_cast<std::uint64_t>(value);
        if (negative_)
            magnitude = 0 - magnitude;
        while (magnitude != 0) {
            digits_.push_back(static_cast<std::uint32_t>(magnitude & 0xffffffffU));
            magnitude >>= 32U;
        }
    }

    [[nodiscard]] static Integer power_of_two(std::size_t exponent) {
        Integer result;
        result.digits_.assign(exponent / 32 + 1, 0);
        result.digits_.back() = std::uint32_t{1} << (exponent % 32);
        return result;
    }

    [[nodiscard]] bool negative() const {
        return negative_;
    }
    [[nodiscard]] bool zero() const {
        return digits_.empty();
    }

    friend Integer operator-(Integer value) {
        value.negative_ = !value.negative_ && !value.zero();
        return value;
    }
    friend Integer operator+(const Integer& a, const Integer& b) {
        if (a.negative_ == b.negative_)
            return make(a.negative_, sum(a.digits_, b.digits_));
        const int order = compare(a.digits_, b.digits_);
        if (order == 0)
            return {};
        return order > 0 ? make(a.negative_, difference(a.digits_, b.digits_))
                         : make(b.negative_, difference(b.digits_, a.digits_));
    }
    friend Integer operator-(const Integer& a, const Integer& b) {
        return a + (-b);
    }
    friend Integer operator*(const Integer& a, const Integer& b) {
        std::vector<std::uint32_t> digits(a.digits_.size() + b.digits_.size(), 0);
        for (std::size_t i = 0; i < a.digits_.size(); ++i) {
            std::uint64_t carry = 0;
            for (std::size_t j = 0; j < b.digits_.size() || carry != 0; ++j) {
                const std::uint64_t factor = j < b.digits_.size() ? b.digits_[j] : 0;
                const std::uint64_t digit = digits[i + j] + static_cast<std::uint64_t>(a.digits_[i]) * factor + carry;
                digits[i + j] = static_cast<std::uint32_t>(digit & 0xffffffffU);
                carry = digit >> 32U;
            }
        }
        return make(a.negative_ != b.negative_, std::move(digits));
    }

    friend bool operator==(const Integer&, const Integer&) = default;
    friend bool operator<(const Integer& a, const Integer& b) {
        if (a.negative_ != b.negative_)
            return a.negative_;
        const int order = compare(a.digits_, b.digits_);
        return a.negative_ ? order > 0 : order < 0;
    }
    friend bool operator>(const Integer& a, const Integer& b) {
        return b < a;
    }
    friend bool operator<=(const Integer& a, const Integer& b) {
        return !(b < a);
    }
    friend bool operator>=(const Integer& a, const Integer& b) {
        return !(a < b);
    }

    // The quotient truncated toward zero. The divisor is not zero.
    [[nodiscard]] Integer quotient(const Integer& divisor) const {
        std::vector<std::uint32_t> result(digits_.size(), 0);
        std::vector<std::uint32_t> rest;
        for (std::size_t bit = digits_.size() * 32; bit-- > 0;) {
            rest = sum(rest, rest);
            if ((digits_[bit / 32] >> (bit % 32) & 1U) != 0)
                rest = sum(rest, {1});
            if (compare(rest, divisor.digits_) >= 0) {
                rest = difference(rest, divisor.digits_);
                result[bit / 32] |= std::uint32_t{1} << (bit % 32);
            }
        }
        return make(negative_ != divisor.negative_, std::move(result));
    }
    // What the truncated quotient leaves.
    [[nodiscard]] Integer rest(const Integer& divisor) const {
        return *this - quotient(divisor) * divisor;
    }
    // The representative of the value modulo 2^bits in [0, 2^bits).
    [[nodiscard]] Integer modulo_power(std::size_t bits) const {
        const Integer modulus = power_of_two(bits);
        const Integer remaining = rest(modulus);
        return remaining.negative() ? remaining + modulus : remaining;
    }
    // Bit `position` of a value that is not negative.
    [[nodiscard]] bool bit(std::size_t position) const {
        return position / 32 < digits_.size() && (digits_[position / 32] >> (position % 32) & 1U) != 0;
    }

    [[nodiscard]] std::string text() const {
        if (zero())
            return "0";
        std::string result;
        std::vector<std::uint32_t> remaining = digits_;
        while (!remaining.empty()) {
            std::uint64_t carry = 0;
            for (std::size_t i = remaining.size(); i-- > 0;) {
                const std::uint64_t digit = (carry << 32U) | remaining[i];
                remaining[i] = static_cast<std::uint32_t>(digit / 10);
                carry = digit % 10;
            }
            trim(remaining);
            result.push_back(static_cast<char>('0' + carry));
        }
        if (negative_)
            result.push_back('-');
        std::reverse(result.begin(), result.end());
        return result;
    }

  private:
    using Digits = std::vector<std::uint32_t>;

    static void trim(Digits& digits) {
        while (!digits.empty() && digits.back() == 0)
            digits.pop_back();
    }
    static Integer make(bool negative, Digits digits) {
        trim(digits);
        Integer result;
        result.negative_ = negative && !digits.empty();
        result.digits_ = std::move(digits);
        return result;
    }
    static int compare(const Digits& a, const Digits& b) {
        if (a.size() != b.size())
            return a.size() < b.size() ? -1 : 1;
        for (std::size_t i = a.size(); i-- > 0;)
            if (a[i] != b[i])
                return a[i] < b[i] ? -1 : 1;
        return 0;
    }
    static Digits sum(const Digits& a, const Digits& b) {
        Digits result;
        std::uint64_t carry = 0;
        for (std::size_t i = 0; i < a.size() || i < b.size() || carry != 0; ++i) {
            carry += static_cast<std::uint64_t>(i < a.size() ? a[i] : 0) + (i < b.size() ? b[i] : 0);
            result.push_back(static_cast<std::uint32_t>(carry & 0xffffffffU));
            carry >>= 32U;
        }
        return result;
    }
    // a - b for a >= b.
    static Digits difference(const Digits& a, const Digits& b) {
        Digits result;
        std::uint64_t borrow = 0;
        for (std::size_t i = 0; i < a.size(); ++i) {
            const std::uint64_t taken = (i < b.size() ? b[i] : 0) + borrow;
            borrow = a[i] < taken ? 1 : 0;
            result.push_back(static_cast<std::uint32_t>((borrow << 32U) + a[i] - taken));
        }
        trim(result);
        return result;
    }

    Digits digits_;
    bool negative_ = false;
};

} // namespace semantics::reference
