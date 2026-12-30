#pragma once

#include <cstdint>

namespace cppl::automation::rows {

// The kernel numbers each consecutive group in the order of its statements.
inline constexpr std::uint32_t feq_refl = 51;
inline constexpr std::uint32_t feq_sym = feq_refl + 1;
inline constexpr std::uint32_t feq_fle = feq_sym + 1;
inline constexpr std::uint32_t fle_antisym = feq_fle + 1;
inline constexpr std::uint32_t not_flt_fle = fle_antisym + 1;
inline constexpr std::uint32_t not_fle_flt = not_flt_fle + 1;
inline constexpr std::uint32_t fle_not_nan_l = not_fle_flt + 1;
inline constexpr std::uint32_t fle_not_nan_r = fle_not_nan_l + 1;

inline constexpr std::uint32_t quot_mul_fits_unsigned = 6;
inline constexpr std::uint32_t mul_fits_smaller = quot_mul_fits_unsigned + 1;
inline constexpr std::uint32_t quot_antitone_unsigned = mul_fits_smaller + 1;
inline constexpr std::uint32_t quot_rem = quot_antitone_unsigned + 1;
inline constexpr std::uint32_t rem_self = quot_rem + 1;
inline constexpr std::uint32_t quot_self = rem_self + 1;

} // namespace cppl::automation::rows
