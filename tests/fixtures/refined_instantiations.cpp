// SPEC: TEMPLATE-001, REFINE-002, REFINE-009, STDMODEL-020
// The type an explicit instantiation declares may be written with a refinement,
// in the result or a parameter, by its name, an alias or as its base type,
// which are one C++ type. The declaration is no storage of the program, and the
// body it instantiates owes the refinement as the template states it.
// negative/function_instantiations/refined_types.cpp instantiates bodies that
// leave it unmet.
type Small = unsigned where (self <= 100u);
using Alias = Small;

template <class T> verified Small narrowed(T x) {
    return x % 101u;
}

template Small narrowed(unsigned);
template Small narrowed<unsigned char>(unsigned char);
template Alias narrowed<unsigned short>(unsigned short);
template unsigned narrowed<unsigned long>(unsigned long);
template Small(narrowed<unsigned long long>)(unsigned long long);
template auto narrowed<int>(int) -> Small;

template <int N>
verified unsigned scaled(Small x)
    ensures (result <= 100u * 3u)
{
    return x * 3u;
}

template unsigned scaled<1>(Small);
template unsigned scaled<2>(const Small);
template unsigned scaled<3>(unsigned);

namespace numbers {
type Tiny = unsigned where (self <= 10u);

template <class T> verified Tiny tiny(T x) {
    return x % 11u;
}

template Tiny tiny<unsigned>(unsigned);
} // namespace numbers

template numbers::Tiny numbers::tiny<unsigned char>(unsigned char);

int main() {
    return narrowed(205u) == 3u && scaled<1>(5u) == 15u && numbers::tiny(12u) == 1u ? 0 : 1;
}
