#pragma once

namespace cppl {

// SPEC: ARITH-015, ERASE-019. Contracts can call these ordinary overloads
// without instantiating any template only in the verification projection.
// A separate overload per destination keeps even char and short operations
// at their own width. Each definition is checked like any other pure helper.
#define CPPL_DETAIL_INTEGER_OPERATIONS(T)                                                                              \
    pure constexpr T wrap_add(T a, T b) noexcept {                                                                     \
        T residue = a;                                                                                                 \
        __builtin_add_overflow(a, b, &residue);                                                                        \
        return residue;                                                                                                \
    }                                                                                                                  \
    pure constexpr bool add_overflows(T a, T b) noexcept {                                                             \
        T residue = a;                                                                                                 \
        return __builtin_add_overflow(a, b, &residue);                                                                 \
    }                                                                                                                  \
    pure constexpr T wrap_sub(T a, T b) noexcept {                                                                     \
        T residue = a;                                                                                                 \
        __builtin_sub_overflow(a, b, &residue);                                                                        \
        return residue;                                                                                                \
    }                                                                                                                  \
    pure constexpr bool sub_overflows(T a, T b) noexcept {                                                             \
        T residue = a;                                                                                                 \
        return __builtin_sub_overflow(a, b, &residue);                                                                 \
    }                                                                                                                  \
    pure constexpr T wrap_mul(T a, T b) noexcept {                                                                     \
        T residue = a;                                                                                                 \
        __builtin_mul_overflow(a, b, &residue);                                                                        \
        return residue;                                                                                                \
    }                                                                                                                  \
    pure constexpr bool mul_overflows(T a, T b) noexcept {                                                             \
        T residue = a;                                                                                                 \
        return __builtin_mul_overflow(a, b, &residue);                                                                 \
    }

CPPL_DETAIL_INTEGER_OPERATIONS(char)
CPPL_DETAIL_INTEGER_OPERATIONS(signed char)
CPPL_DETAIL_INTEGER_OPERATIONS(unsigned char)
CPPL_DETAIL_INTEGER_OPERATIONS(short)
CPPL_DETAIL_INTEGER_OPERATIONS(unsigned short)
CPPL_DETAIL_INTEGER_OPERATIONS(int)
CPPL_DETAIL_INTEGER_OPERATIONS(unsigned)
CPPL_DETAIL_INTEGER_OPERATIONS(long)
CPPL_DETAIL_INTEGER_OPERATIONS(unsigned long)
CPPL_DETAIL_INTEGER_OPERATIONS(long long)
CPPL_DETAIL_INTEGER_OPERATIONS(unsigned long long)

#undef CPPL_DETAIL_INTEGER_OPERATIONS

} // namespace cppl
