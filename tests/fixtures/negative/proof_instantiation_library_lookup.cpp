// SPEC: ERASE-019. S is complete, and the library looks a function up for it
// that the unit declares only after the contract. Declared before the
// contract, and declared again after it, the same text is verified.
#include <type_traits>
#include <utility>

struct S {
    S(S&&) noexcept(false);
    S& operator=(S&&) noexcept(false);
    unsigned v;
};

#ifdef DECLARED_FIRST
void swap(S&, S&) noexcept;
verified void early()
    ensures (std::is_nothrow_swappable<S>::value)
{}
#else
verified void early()
    ensures (!std::is_nothrow_swappable<S>::value)
{}
#endif

void swap(S&, S&) noexcept;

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
