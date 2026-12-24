// Specializations of classes the library has models of, for types of a third
// party's, two full ones and a partial one, which hold what no library class of
// their names would.
#ifndef CPPL_FIXTURE_MODELS_HPP
#define CPPL_FIXTURE_MODELS_HPP

#ifdef CPPL_FIXTURE_SYSTEM_HEADER
#pragma GCC system_header
#endif

#include <array>
#include <cstddef>
#include <optional>

namespace library {

enum class Unit : unsigned char { Celsius, Kelvin };

template <class T> struct Box {
    T held;
};

} // namespace library

template <> class std::optional<library::Unit> {
  public:
    constexpr optional() {}
    constexpr bool has_value() const {
        return true;
    }
};

template <class T> class std::optional<library::Box<T>> {
  public:
    constexpr optional() {}
    constexpr bool has_value() const {
        return true;
    }
};

template <> struct std::array<library::Unit, 2> {
    library::Unit elements[2];
    constexpr std::size_t size() const {
        return 7u;
    }
};

#endif
