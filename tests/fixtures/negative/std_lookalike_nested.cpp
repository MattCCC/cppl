// A class template named as a sequence of the standard library's, which a
// system header declares in a `namespace std` nested inside the library's own,
// is not that sequence: the model is given by declaration identity in the
// namespace `std` of the translation unit, and this one's `size` answers what
// its header wrote, not the number of elements the array model holds (RFC 0020
// §1, SPEC.md STDMODEL-010, TRUST.md TCB-LIB-002).
#include "std_lookalike_nested_vendor.hpp"

#include <cstddef>

verified std::size_t counted(const std::vendor::std::array<int, 3>& held)
    ensures (result == 3)
{
    return held.size();
}

int main() {
    const std::vendor::std::array<int, 3> held{7};
    return counted(held) == 0 ? 0 : 1;
}
