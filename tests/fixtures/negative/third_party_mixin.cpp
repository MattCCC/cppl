// SPEC: CLASS-016
// TRUST.md TCB-DISPATCH-002
// A class template of a third party's header derives from what it is given and
// overrides a member of it. `f(library::Wrapped<Base>())` returns 50, so the
// dispatched call is refused, whether or not that header is a system header.
#include "mixin.hpp"

namespace {

struct Base {
    virtual ~Base() = default;

    virtual verified unsigned kind() const
        ensures (result <= 5u)
    {
        return 1u;
    }
};

verified unsigned f(const Base& base)
    ensures (result <= 5u)
{
    return base.kind();
}

} // namespace

int main() {
    const library::Wrapped<Base> wrapped;
    return f(wrapped) <= 5u ? 0 : 1;
}
