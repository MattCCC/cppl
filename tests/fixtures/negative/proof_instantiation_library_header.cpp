// SPEC: ERASE-019. A header declares the function. Included after the
// contract it is found in the program run alone; included before it, the same
// text is verified.
#include <type_traits>
#include <utility>

struct S {
    S(S&&) noexcept(false);
    S& operator=(S&&) noexcept(false);
    unsigned v;
};

#ifdef DECLARED_FIRST
#include "proof_instantiation_library_header.hpp"
verified void early()
    ensures (std::is_nothrow_swappable<S>::value)
{}
#else
verified void early()
    ensures (!std::is_nothrow_swappable<S>::value)
{}
#include "proof_instantiation_library_header.hpp"
#endif

#ifdef DECLARED_FIRST
verified bool f() ensures(result) {
#else
verified bool f() ensures(!result) {
#endif
    return std::is_nothrow_swappable<S>::value;
}

int main() {
    return f() ? 0 : 1;
}
