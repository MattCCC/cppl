// Each contract is false of the elements the class holds: `{4000000000u}` has one
// no `int` has, and `{-1}` one no `unsigned` has. It would hold of the first
// argument of the alias template, which is no type of the class.
#include <array>
#include <memory>
#include <vector>

type Small = unsigned where (self <= 100u);

template <class> using Words = std::vector<unsigned>;
template <class> using Integers = std::vector<int>;
template <class, class T> using Second = std::vector<T>;
template <class> using Four = std::array<unsigned, 4>;
template <class> using Owner = std::unique_ptr<unsigned>;
using Named = Words<int>;

verified long long by_alias_template(const Words<int>& values)
    expects (values.size() == 1u)
    ensures (result <= 2147483647LL)
{
    return values[0];
}

verified long long by_value(Words<int> values)
    expects (values.size() == 1u)
    ensures (result <= 2147483647LL)
{
    const long long value = values[0];
    return value;
}

verified long long by_alias(const Named& values)
    expects (values.size() == 1u)
    ensures (result <= 2147483647LL)
{
    return values[0];
}

verified long long of_integers(const Integers<unsigned>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_second_argument(const Second<int, unsigned>& values)
    expects (values.size() == 1u)
    ensures (result <= 2147483647LL)
{
    return values[0];
}

verified long long in_an_array(const Four<int>& values)
    ensures (result <= 2147483647LL)
{
    return values[3];
}

verified long long owned()
    ensures (result <= 2147483647LL)
{
    Owner<int> made = std::make_unique<unsigned>(4000000000u);
    return *made;
}

int main() {
    const std::vector<unsigned> large{4000000000u};
    const std::vector<int> small{-1};
    return by_alias_template(large) <= 2147483647LL && of_integers(small) >= 0 ? 0 : 1;
}
