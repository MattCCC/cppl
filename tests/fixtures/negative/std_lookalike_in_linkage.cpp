// Twin of fixtures/string_after_cmath.cpp: a `namespace std` written inside
// an `extern "C++"` block that is itself inside another namespace is that
// namespace's member, not the translation unit's std, so the string it
// declares is a class of the program and is not modeled as std::string
// (RFC 0020 §1, SPEC.md STDMODEL-007).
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

verified bool non_empty(const mine::std::string& text)
    ensures (result == (text.size() > 0ul))
{
    return text.size() > 0ul;
}

int main() {
    const mine::std::string text{3ul};
    return non_empty(text) ? 0 : 1;
}
