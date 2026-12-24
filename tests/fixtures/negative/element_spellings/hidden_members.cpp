// A std::array states no refinement of its elements, so a member that is one is
// refused where its type names one, given to any parameter of an alias template
// or behind an alias of that (SPEC.md STDMODEL-020). Read as `unsigned`, no write
// below would owe anything.
#include <array>

type Small = unsigned where (self <= 100u);

template <class, class T> using FourOf = std::array<T, 4>;
using Named = FourOf<unsigned, Small>;

struct ByArgument {
    FourOf<unsigned, Small> rows;

    verified void set()
        ensures (true)
    {
        rows[0] = 200u;
    }
};

struct ByName {
    Named rows;

    verified void set()
        ensures (true)
    {
        rows[0] = 200u;
    }
};

struct Data {
    FourOf<unsigned, Small> rows;
};

verified void of_a_local()
    ensures (true)
{
    Data data{{1u, 2u, 3u, 4u}};
    data.rows[0] = 200u;
}

int main() {
    return 0;
}
