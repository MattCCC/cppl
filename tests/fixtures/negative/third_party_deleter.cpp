// SPEC: CLASS-020
// TRUST.md TCB-LIB-020
// A third party's header specializes `std::default_delete` for its own types, as
// [namespace.std] permits, and its deleters write what the object points to: `x`
// is 50 after each call. The destruction of such a handle is not the library's
// own, whether or not that header is a system header.
#include "deleter.hpp"

verified unsigned full(unsigned& x, std::unique_ptr<library::Tracked> owner)
    ensures (x == old(x))
{
    return 1u;
}

verified unsigned partial(unsigned& x, std::unique_ptr<library::Kept<unsigned>> owner)
    ensures (x == old(x))
{
    return 1u;
}

int main() {
    unsigned x = 5u;
    full(x, std::make_unique<library::Tracked>(library::Tracked{&x}));
    partial(x, std::make_unique<library::Kept<unsigned>>(library::Kept<unsigned>{&x}));
    return x == 5u ? 0 : 1;
}
