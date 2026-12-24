// SPEC: CLASS-017, CLASS-020
// TRUST.md TCB-DISPATCH-002
// Two classes of a third party's header override a verified virtual destructor
// with one that nothing verifies: a provided one and a generated one that runs
// the destructor of a member. Each is refused where it is declared, whether or
// not that header is a system header.
#include "destructor.hpp"

int main() {
    {
        const library::Loud loud;
        const library::Wide wide;
    }
    return library::destroyed == 0u ? 0 : 1;
}
