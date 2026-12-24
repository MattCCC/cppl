// SPEC: STDMODEL-010, STDMODEL-020
// A unit that declares no refinement has none for a spelling to hide, so the
// elements of a sequence are read from the class its type names where nothing
// follows how the type is written: an element a trait computes, a default
// argument, a pack, a member of a class template and `decltype`. The arguments
// of the alias templates here are no elements: a result that is never negative
// tells the `unsigned` each class holds from the `int` it is given.
#include <array>
#include <type_traits>
#include <vector>

template <class T> using Unsigned = std::vector<std::make_unsigned_t<T>>;

template <class T = unsigned> using Defaulted = std::vector<T>;

template <class... T> using Packed = std::vector<T...>;

template <class T> using Chosen = std::conditional_t<true, std::vector<unsigned>, T>;

using Deduced = decltype(std::vector<unsigned>());

using Four = std::array<unsigned, 4>;

template <class T> struct Family {
    using Row = std::vector<unsigned>;
    template <class> using Column = std::vector<unsigned>;
};

verified long long by_trait(const Unsigned<int>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_default(const Defaulted<>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_pack(const Packed<unsigned>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_choice(const Chosen<int>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_decltype(const Deduced& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_decltype_of_an_array(decltype(Four()) values)
    ensures (result >= 0)
{
    return values[3];
}

struct Table {
    decltype(Four()) row;

    verified long long last() const
        ensures (result >= 0)
    {
        return row[3];
    }
};

verified long long by_member(const Family<int>::Row& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_member_template(const Family<int>::Column<int>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

template <class T>
verified long long by_dependent_member(const typename Family<T>::Row& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

template long long by_dependent_member<int>(const std::vector<unsigned>&);

int main() {
    const std::vector<unsigned> large{4000000000u};
    const bool computed = by_trait(large) == 4000000000LL && by_default(large) == 4000000000LL &&
                          by_pack(large) == 4000000000LL && by_choice(large) == 4000000000LL &&
                          by_decltype(large) == 4000000000LL;
    const Table table{{1u, 2u, 3u, 4000000000u}};
    const bool stored = by_decltype_of_an_array(table.row) == 4000000000LL && table.last() == 4000000000LL;
    const bool member = by_member(large) == 4000000000LL && by_member_template(large) == 4000000000LL &&
                        by_dependent_member<int>(large) == 4000000000LL;
    return computed && stored && member ? 0 : 1;
}
