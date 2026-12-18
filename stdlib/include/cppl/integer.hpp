#pragma once

#include <type_traits>

namespace cppl::detail {

// The destination types of the checked builtins (ARITH-016), including
// aliases. In particular std::is_integral also accepts bool and wchar_t.
template <class T>
inline constexpr bool machine_integer =
    std::is_same_v<T, char> || std::is_same_v<T, signed char> || std::is_same_v<T, unsigned char> ||
    std::is_same_v<T, short> || std::is_same_v<T, unsigned short> || std::is_same_v<T, int> ||
    std::is_same_v<T, unsigned> || std::is_same_v<T, long> || std::is_same_v<T, unsigned long> ||
    std::is_same_v<T, long long> || std::is_same_v<T, unsigned long long>;

} // namespace cppl::detail
