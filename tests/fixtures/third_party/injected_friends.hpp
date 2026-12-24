// Templates of a third party's whose instantiation defines a friend, which
// `library::defined<0>()` asks for anew at each use: a candidate operator, a
// member template of a class outside every namespace, and a partial
// specialization of `std::hash`.
#ifndef CPPL_FIXTURE_INJECTED_FRIENDS_HPP
#define CPPL_FIXTURE_INJECTED_FRIENDS_HPP

#ifdef CPPL_FIXTURE_SYSTEM_HEADER
#pragma GCC system_header
#endif

#include <cstddef>
#include <functional>
#include <type_traits>

namespace library {

template <int N> struct Tag {
    friend constexpr int found(Tag<N>);
};

template <int N, class Fresh = decltype([] {})> consteval bool defined() {
    return requires { typename std::integral_constant<int, found(Tag<N>{})>; };
}

template <class T> struct Inject {
    friend constexpr int found(Tag<0>) {
        return 1;
    }
};

template <class T> struct Nothing {};

enum Color : unsigned { red = 0u, green = 1u };

template <class T>
constexpr bool operator==(T, typename std::conditional_t<std::is_enum_v<T>, Inject<T>, Nothing<T>>::missing) {
    return true;
}

template <class T> struct Kept {
    T value;
};

} // namespace library

template <class T> struct std::hash<library::Kept<T>> : library::Inject<T> {
    std::size_t operator()(const library::Kept<T>&) const noexcept {
        return 0;
    }
};

// A friend of a specialization of a library template is a member of `std`, and
// its body is instantiated where it is used.
template <class T> struct std::less<library::Kept<T>> {
    friend constexpr auto width(const std::less<library::Kept<T>>&) {
        return sizeof(library::Inject<T>);
    }
};

namespace library {

struct Ordering : std::less<Kept<unsigned>> {};

} // namespace library

struct Tools {
    template <class T> struct Inner : library::Inject<T> {};
};

#endif
