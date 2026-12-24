// SPEC: REFINE-003, REFINE-010, REFINE-042, STDMODEL-013
// A local whose type refines a whole vector, string or span satisfies the
// predicate where it is made and after each change of it, and what reads it later
// relies on that. The files of negative/container_refinements hold locals that do
// not satisfy it.
#include <string>
#include <utility>
#include <vector>
#if __cplusplus >= 202002L
#include <span>
#endif

type NonEmpty = std::vector<unsigned> where (self.size() > 0u);

type Two = NonEmpty where (self.size() == 2u);

type Sized(unsigned n) = std::vector<unsigned> where (self.size() == n);

type Named = std::string where (self.size() > 0u);

template <class> using Kept = NonEmpty;

struct Holder {
    std::vector<unsigned> plain;
    NonEmpty items;
    using Plain = decltype(plain);
    using Items = decltype(items);
};

verified unsigned long long made()
    ensures (result == 6u)
{
    NonEmpty counted(1u);
    NonEmpty filled(2u, 7u);
    NonEmpty listed{1u, 2u, 3u};
    return counted.size() + filled.size() + listed.size();
}

verified unsigned long long of_a_size()
    ensures (result == 5u)
{
    Two two{1u, 2u};
    Sized<3u> three(3u);
    return two.size() + three.size();
}

verified unsigned long long of_text()
    ensures (result == 3u)
{
    Named name = "ab";
    name.push_back('c');
    return name.size();
}

verified NonEmpty returned(unsigned value)
    ensures (result.size() == 1u)
{
    NonEmpty values{value};
    return values;
}

verified unsigned long long of_a_call()
    ensures (result > 0u)
{
    NonEmpty values = returned(4u);
    return values.size();
}

verified unsigned long long copied(const NonEmpty& given)
    ensures (result > 0u)
{
    NonEmpty copy = given;
    copy = given;
    return copy.size();
}

// A copy of the base type owes nothing.
verified unsigned long long emptied(const NonEmpty& given)
    ensures (result == 0u)
{
    std::vector<unsigned> copy = given;
    copy.clear();
    return copy.size();
}

verified unsigned long long changed(unsigned value)
    ensures (result == 1u)
{
    NonEmpty values{value};
    values.push_back(value);
    values.reserve(8u);
    values[0] = 3u;
    values.pop_back();
    return values.size();
}

// The predicate is all that is known of the length at the head of the loop.
verified unsigned long long repeated(unsigned count)
    ensures (result > 0u)
{
    NonEmpty values(1u);
    unsigned i = 0u;
    while (i < count)
        decreases (count - i)
    {
        values.push_back(i);
        ++i;
    }
    return values.size();
}

verified void fill(std::vector<unsigned>& values)
    ensures (values.size() == 2u)
{
    values.clear();
    values.push_back(1u);
    values.push_back(2u);
}

verified unsigned long long passed()
    ensures (result == 2u)
{
    Two values(2u);
    fill(values);
    return values.size();
}

verified unsigned long long by_other_spellings(const NonEmpty& given)
    ensures (result == 4u)
{
    Kept<int> values(1u);
    auto listed = NonEmpty{5u};
    auto filled = NonEmpty(2u, 7u);
    auto deduced = given;
    deduced.push_back(6u);
    return values.size() + listed.size() + filled.size();
}

verified unsigned long long by_computed_types()
    ensures (result == 6u)
{
    Holder::Plain plain;
    Holder::Items items(2u);
    Sized<3u> three(3u);
    decltype(three) others(3u);
    decltype(NonEmpty(2u, 7u)) one(1u);
    return plain.size() + items.size() + others.size() + one.size();
}

#if __cplusplus >= 202002L
type Window = std::span<unsigned> where (self.size() > 0u);

verified unsigned viewed(unsigned value)
    ensures (result == value)
{
    NonEmpty values(1u);
    Window window(values);
    window[0] = value;
    return values[0];
}
#endif

int main() {
    if (made() != 6u || of_a_size() != 5u || of_text() != 3u || of_a_call() != 1u) {
        return 1;
    }
    const std::vector<unsigned> three{1u, 2u, 3u};
    if (copied(three) != 3u || emptied(three) != 0u || by_other_spellings(three) != 4u) {
        return 2;
    }
    if (changed(9u) != 1u || repeated(4u) != 5u || passed() != 2u || by_computed_types() != 6u) {
        return 3;
    }
#if __cplusplus >= 202002L
    if (viewed(8u) != 8u) {
        return 4;
    }
#endif
    return 0;
}
