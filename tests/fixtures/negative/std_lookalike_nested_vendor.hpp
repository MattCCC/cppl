// A header the compiler reads as a system header, as a vendor's would be,
// with a class template named `array` in a namespace `std` that is not the
// standard library's: it stands inside another namespace of `std`. Included by
// std_lookalike_nested.cpp.
#pragma GCC system_header

#include <cstddef>

namespace std {
namespace vendor {
namespace std {
template <class T, ::std::size_t N> struct array {
    T first;
    ::std::size_t size() const {
        return 0;
    }
};
} // namespace std
} // namespace vendor
} // namespace std
