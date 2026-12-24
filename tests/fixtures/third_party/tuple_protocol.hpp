// A partial specialization of `std::tuple_size` for the types that ask for it,
// whose `get` gives the last member first.
#ifndef CPPL_FIXTURE_TUPLE_PROTOCOL_HPP
#define CPPL_FIXTURE_TUPLE_PROTOCOL_HPP

#ifdef CPPL_FIXTURE_SYSTEM_HEADER
#pragma GCC system_header
#endif

#include <cstddef>
#include <tuple>
#include <type_traits>

template <class T>
    requires requires { typename T::reversed; }
struct std::tuple_size<T> : std::integral_constant<std::size_t, 2> {};

template <std::size_t Index, class T>
    requires requires { typename T::reversed; }
struct std::tuple_element<Index, T> {
    using type = unsigned;
};

template <std::size_t Index, class T>
    requires requires { typename T::reversed; }
constexpr unsigned get(const T& value) {
    return Index == 0 ? value.second : value.first;
}

#endif
