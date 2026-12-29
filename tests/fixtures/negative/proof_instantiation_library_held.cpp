// SPEC: ERASE-019. A template of data of the program's own holds the library's
// template, and the contract completes both at S.
#include <type_traits>
#include <utility>

struct S {
    S(S&&) noexcept(false);
    S& operator=(S&&) noexcept(false);
    unsigned v;
};
template <class T> struct Held {
    std::is_nothrow_swappable<T> answer;
};

verified void early()
    ensures (sizeof(Held<S>) == 1u)
{}

void swap(S&, S&) noexcept;

verified bool f()
    ensures (!result)
{
    return std::is_nothrow_swappable<S>::value;
}

int main() {
    return f() ? 0 : 1;
}
