// SPEC: LAW-005, LAW-008
// A Law in a class is no member that member lookup finds. The detection idiom
// below would otherwise see it in the program verified and not in the program
// run, and the specialization of `g` verified would not be the one run. The
// Law is stated under a name ordinary C++ cannot write, so `g<2>` is verified,
// which is what runs, and its contract is false.
#include <cstdio>
#include <type_traits>
#include <utility>
struct Box {
    int v;
    law positive(int x)
        proves (x == x);
};
template <class T, class = void> struct has_positive : std::integral_constant<unsigned, 2u> {};
template <class T> struct has_positive<T, decltype(void(std::declval<T>().positive(0)))> : std::integral_constant<unsigned, 1u> {};
template <unsigned N>
verified unsigned g(unsigned y)
    ensures (result == 1u)
{
    return N;
}
int main() { std::printf("%u\n", g<has_positive<Box>::value>(0u)); }
