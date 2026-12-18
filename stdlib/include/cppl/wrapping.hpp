#pragma once

#include <cppl/integer.hpp>

namespace cppl {

// SPEC: ARITH-015, ARITH-016, ARITH-017. Reduce directly into T even
// when the ordinary C++ operation would promote the inputs to int.
template <class T> struct Wrapping {
    static_assert(detail::machine_integer<T>, "Wrapping requires an unqualified machine integer");

    static pure constexpr T add(T a, T b) noexcept {
        T residue = a;
        __builtin_add_overflow(a, b, &residue);
        return residue;
    }

    static pure constexpr T sub(T a, T b) noexcept {
        T residue = a;
        __builtin_sub_overflow(a, b, &residue);
        return residue;
    }

    static pure constexpr T mul(T a, T b) noexcept {
        T residue = a;
        __builtin_mul_overflow(a, b, &residue);
        return residue;
    }
};

} // namespace cppl
