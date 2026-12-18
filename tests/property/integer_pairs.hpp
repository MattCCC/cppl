#pragma once

#include <limits>
#include <type_traits>

// Independent arithmetic for operands up to 64 bits. All differences and
// sums fit in a signed 128-bit integer, even for unsigned inputs. Only the
// unsigned product can exceed its positive range.
namespace integer_pairs {

template <typename T, typename Wide> struct Expected {
    std::make_unsigned_t<T> bits;
    bool overflow;
    T clamped;

    constexpr explicit Expected(Wide exact)
        : bits(static_cast<std::make_unsigned_t<T>>(exact)),
          overflow(exact < low || exact > high),
          clamped(static_cast<T>(exact < low    ? low
                                 : exact > high ? high
                                                : exact)) {}

  private:
    static constexpr Wide low = std::numeric_limits<T>::min();
    static constexpr Wide high = std::numeric_limits<T>::max();
};

template <typename T, typename Test> bool check(T a, T b, Test test) {
    static_assert(sizeof(T) <= 8);
    using Product = std::conditional_t<std::is_signed_v<T>, __int128, unsigned __int128>;
    return test(a, b, Expected<T, __int128>(static_cast<__int128>(a) + b),
                Expected<T, __int128>(static_cast<__int128>(a) - b),
                Expected<T, Product>(static_cast<Product>(a) * static_cast<Product>(b)));
}

template <typename T, typename Test> bool pairs(Test test) {
    constexpr T low = std::numeric_limits<T>::min();
    constexpr T high = std::numeric_limits<T>::max();
    if constexpr (sizeof(T) == 1) {
        for (int a = low; a <= high; ++a) {
            for (int b = low; b <= high; ++b) {
                if (!check(static_cast<T>(a), static_cast<T>(b), test)) {
                    return false;
                }
            }
        }
    } else {
        constexpr T edges[] = {
            low,     low + 1,  high,        high - 1, 0, 1, 2, static_cast<T>(-1), static_cast<T>(-2),
            low / 2, high / 2, high / 2 + 1};
        for (T a : edges) {
            for (T b : edges) {
                if (!check(a, b, test)) {
                    return false;
                }
            }
        }
    }
    return true;
}

template <typename Test> bool all(Test test) {
    return pairs<char>(test) && pairs<signed char>(test) && pairs<unsigned char>(test) && pairs<short>(test) &&
           pairs<unsigned short>(test) && pairs<int>(test) && pairs<unsigned>(test) && pairs<long>(test) &&
           pairs<unsigned long>(test) && pairs<long long>(test) && pairs<unsigned long long>(test);
}

} // namespace integer_pairs
