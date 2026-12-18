#pragma once

#include <cppl/integer.hpp>
#include <cppl/integer_operations.hpp>

namespace cppl {

// SPEC: ARITH-015 to ARITH-017. The flag is true on overflow. The caller
// receives the low bits even then. The flag and residue in the contract
// are pure observations, without a write to the caller's storage.
template <class T> struct Checked {
    static_assert(detail::machine_integer<T>, "Checked requires an unqualified machine integer");

    [[nodiscard]] static verified constexpr bool add(T a, T b, T& out) noexcept
        ensures(result == cppl::add_overflows(a, b) && out == cppl::wrap_add(a, b)) {
        return __builtin_add_overflow(a, b, &out);
    }

    [[nodiscard]] static verified constexpr bool sub(T a, T b, T& out) noexcept
        ensures(result == cppl::sub_overflows(a, b) && out == cppl::wrap_sub(a, b)) {
        return __builtin_sub_overflow(a, b, &out);
    }

    [[nodiscard]] static verified constexpr bool mul(T a, T b, T& out) noexcept
        ensures(result == cppl::mul_overflows(a, b) && out == cppl::wrap_mul(a, b)) {
        return __builtin_mul_overflow(a, b, &out);
    }
};

} // namespace cppl
