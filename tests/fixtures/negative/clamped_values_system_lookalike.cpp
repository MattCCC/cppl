// A `clamp` in a namespace `std` nested in a vendor's namespace, declared in a
// system header: not the standard library's although its header is one, so
// not its model, and a call to it from a verified body is a call to an
// unverified function; driven by negative/clamped_values.sh.
#include "clamped_values_vendor.hpp"

verified int lookalike(int value)
    ensures (result >= 0 && result <= 9)
{
    return vendor::std::clamp(value, 0, 9);
}

int main() {
    return lookalike(3);
}
