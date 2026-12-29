// SPEC: ERASE-019. The class is one this implementation models, and the member
// called is not declared in full with it: its exception specification is
// computed where the contract asks for it, from a lookup for S. A contract
// that names the class and reads a member declared in full with it looks
// nothing up, and the same unit is verified.
#include <optional>
#include <type_traits>
#include <utility>

struct S {
    S(const S&);
    S& operator=(const S&);
    S(S&&) noexcept(false);
    S& operator=(S&&) noexcept(false);
    unsigned v;
};

#ifdef PLAIN_MEMBER
verified bool early(const std::optional<S>& a)
    ensures (result == a.has_value() && sizeof(std::optional<S>) >= sizeof(S))
{
    return a.has_value();
}
#else
verified void early(std::optional<S>& a, std::optional<S>& b)
    ensures (!noexcept(a.swap(b)))
{}
#endif

void swap(S&, S&) noexcept;

#ifdef PLAIN_MEMBER
verified bool f() ensures(result) {
#else
verified bool f() ensures(!result) {
#endif
    return std::is_nothrow_swappable<S>::value;
}

int main() {
    return f() ? 0 : 1;
}
