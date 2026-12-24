// Beside a refinement type, an element whose spelling is not followed may name
// one, and is refused rather than read as its base type. The same spellings are
// verified in a unit that declares none (element_spellings_unrefined.cpp).
#include <type_traits>
#include <vector>

type Small = unsigned where (self <= 100u);

template <class T> using Unsigned = std::vector<std::make_unsigned_t<T>>;
template <class T = unsigned> using Defaulted = std::vector<T>;

verified void by_trait(Unsigned<int>& values)
    expects (values.size() == 1u)
    ensures (true)
{
    values[0] = 200u;
}

verified void by_default(Defaulted<>& values)
    expects (values.size() == 1u)
    ensures (true)
{
    values[0] = 200u;
}

int main() {
    return 0;
}
