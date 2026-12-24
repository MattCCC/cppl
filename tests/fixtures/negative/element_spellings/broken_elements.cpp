// A local whose type is computed from a member has the elements the member is
// declared to hold, and so has what `auto` copies from it. Every write to one
// owes the refinement, though the alias template takes `unsigned` first.
#include <utility>
#include <vector>

type Small = unsigned where (self <= 100u);

template <class, class T> using Second = std::vector<T>;

struct Holder {
    Second<unsigned, Small> several;
};

verified void computed()
    ensures (true)
{
    decltype(Holder::several) values(1u);
    values[0] = 200u;
}

verified void copied()
    ensures (true)
{
    decltype(Holder::several) values(1u);
    auto copy = values;
    copy[0] = 200u;
}

verified void moved()
    ensures (true)
{
    decltype(Holder::several) values(1u);
    auto taken = std::move(values);
    taken.push_back(200u);
}

int main() {
    return 0;
}
