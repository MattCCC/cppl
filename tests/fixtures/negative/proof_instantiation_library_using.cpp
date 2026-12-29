// SPEC: ERASE-019. The function is declared before the contract, where lookup
// for S does not find it; the using-declaration after the contract gives it
// to S's namespace.
#include <type_traits>
#include <utility>

struct S {
    S(S&&) noexcept(false);
    S& operator=(S&&) noexcept(false);
    unsigned v;
};
namespace hidden {
void swap(S&, S&) noexcept;
}

verified void early()
    ensures (!std::is_nothrow_swappable<S>::value)
{}

using hidden::swap;

verified bool f()
    ensures (!result)
{
    return std::is_nothrow_swappable<S>::value;
}

int main() {
    return f() ? 0 : 1;
}
