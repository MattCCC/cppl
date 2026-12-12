// Twin of fixtures/string_after_cmath.cpp, as
// fixtures/negative/std_lookalike_in_linkage.cpp is, with the string read in a
// body alone, where proof-only text instantiates nothing: `size` is the
// program's own member function, not the string model's length, and a
// verified body may call it only if it is declared pure (RFC 0020 §1,
// SPEC.md STDMODEL-010).
#include <cstddef>

namespace mine {
extern "C++" {
namespace std {
template <class C>
struct char_traits {};
template <class T>
struct allocator {};
template <class C, class T = char_traits<C>, class A = allocator<C>>
struct basic_string {
    ::std::size_t length;
    ::std::size_t size() const { return length; }
};
using string = basic_string<char>;
} // namespace std
}
} // namespace mine

verified std::size_t measured(const mine::std::string& text)
    ensures (true)
{
    const std::size_t counted = text.size();
    return counted;
}

int main() {
    const mine::std::string text{3ul};
    return measured(text) == 3ul ? 0 : 1;
}
