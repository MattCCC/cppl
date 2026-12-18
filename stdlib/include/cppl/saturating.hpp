#pragma once

#include <cppl/integer.hpp>
#include <limits>

namespace cppl {

// SPEC: ARITH-015 to ARITH-017. Choose the endpoint by the sign of
// the exact result. The stored low bits can have the opposite sign.
template <class T> struct Saturating {
    static_assert(detail::machine_integer<T>, "Saturating requires an unqualified machine integer");

    static pure constexpr T add(T a, T b) noexcept {
        T residue = a;
        if (__builtin_add_overflow(a, b, &residue)) {
            // Addition can overflow only when both inputs have the same sign.
            return a < 0 ? std::numeric_limits<T>::min() : std::numeric_limits<T>::max();
        }
        return residue;
    }

    static pure constexpr T sub(T a, T b) noexcept {
        T residue = a;
        if (__builtin_sub_overflow(a, b, &residue)) {
            return a < b ? std::numeric_limits<T>::min() : std::numeric_limits<T>::max();
        }
        return residue;
    }

    static pure constexpr T mul(T a, T b) noexcept {
        T residue = a;
        if (__builtin_mul_overflow(a, b, &residue)) {
            return (a < 0) != (b < 0) ? std::numeric_limits<T>::min() : std::numeric_limits<T>::max();
        }
        return residue;
    }
};

} // namespace cppl
