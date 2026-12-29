// A header the compiler reads as a system header, as a vendor's would be,
// with a function template named `clamp` in a namespace `std` that is not the
// standard library's: it stands inside another namespace. Included by
// clamped_values_system_lookalike.cpp.
#pragma GCC system_header

namespace vendor {
namespace std {
template <typename T> const T& clamp(const T& value, const T&, const T&) {
    return value;
}
} // namespace std
} // namespace vendor
