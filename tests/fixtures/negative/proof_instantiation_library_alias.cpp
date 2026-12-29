// SPEC: ERASE-019. The alias is the program's text and completes nothing; the
// contract that reads through it does.
#include <type_traits>
#include <utility>

struct S {
    S(S&&) noexcept(false);
    S& operator=(S&&) noexcept(false);
    unsigned v;
};
using Exchanged = std::is_nothrow_swappable<S>;

verified void early()
    ensures (!Exchanged::value)
{}

void swap(S&, S&) noexcept;

verified bool f()
    ensures (!result)
{
    return Exchanged::value;
}

int main() {
    return f() ? 0 : 1;
}
