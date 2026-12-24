// SPEC: REFINE-003, REFINE-042, STDMODEL-013
// A local whose type refines a whole vector or string owes the predicate where
// it is made, whatever makes it and however the type is spelled.
#include <string>
#include <utility>
#include <vector>

type NonEmpty = std::vector<unsigned> where (self.size() > 0u);

type Two = NonEmpty where (self.size() == 2u);

type Sized(unsigned n) = std::vector<unsigned> where (self.size() == n);

type Named = std::string where (self.size() > 0u);

template <class> using Kept = NonEmpty;

struct Holder {
    NonEmpty items;
    using Items = decltype(items);
};

verified std::vector<unsigned> given_back(const std::vector<unsigned>& given)
    ensures (true)
{
    std::vector<unsigned> copy = given;
    return copy;
}

verified void by_default()
    ensures (true)
{
    NonEmpty values;
}

verified void by_count(unsigned count)
    ensures (true)
{
    NonEmpty values(count);
}

verified void by_list()
    ensures (true)
{
    Two values{1u};
}

verified void by_index()
    ensures (true)
{
    Sized<3u> values(2u);
}

verified void by_copy(const std::vector<unsigned>& given)
    ensures (true)
{
    NonEmpty values = given;
}

verified void by_move()
    ensures (true)
{
    std::vector<unsigned> empty;
    const NonEmpty values = std::move(empty);
}

verified void by_call(const std::vector<unsigned>& given)
    ensures (true)
{
    NonEmpty values = given_back(given);
}

verified void of_text()
    ensures (true)
{
    Named name;
}

verified void of_empty_text()
    ensures (true)
{
    Named name = "";
}

verified void by_alias_template()
    ensures (true)
{
    Kept<int> values;
}

verified void by_decltype()
    ensures (true)
{
    Sized<3u> values(3u);
    decltype(values) others(2u);
}

verified void by_alias_of_decltype()
    ensures (true)
{
    Holder::Items values;
}

int main() {
    return 0;
}
