// A class template named as a sequence of the standard library's, in a
// `namespace std` that is another namespace's member, is a class of the
// program's: its `size` is the program's own member function and answers what
// the program wrote, not the number of elements the array model holds (RFC 0020
// §1, SPEC.md STDMODEL-010, TRUST.md TCB-LIB-002).
#include <cstddef>

namespace mine {
namespace std {
template <class T, ::std::size_t N> struct array {
    T first;
    ::std::size_t size() const {
        return 0;
    }
};
} // namespace std
} // namespace mine

verified std::size_t counted(const mine::std::array<int, 3>& held)
    ensures (result == 3)
{
    return held.size();
}

int main() {
    const mine::std::array<int, 3> held{7};
    return counted(held) == 0 ? 0 : 1;
}
