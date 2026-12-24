// SPEC: REFINE-004, REFINE-010, REFINE-015, DEP-002
// The spellings of fixtures/index_spellings.cpp, with contracts that take the
// index written in the alias for that of the refinement behind it, or that are
// false by one: each is refused where it is stated or broken.
#include <vector>

type Below(unsigned n) = unsigned where (self < n);

struct Pair {
    unsigned first;
    unsigned second;
};

type Near(unsigned n) = Pair where (self.first < n);

template <unsigned N> using Rest = const Below<10u - N>&;

template <unsigned N> using Slot = Below<10u - N>&;

template <unsigned N> using RestOfRest = Rest<10u - N>;

template <unsigned N = 3u> using Short = const Below<N>&;

template <unsigned N> using NearRest = const Near<10u - N>&;

template <class T> using Listed = std::vector<T>;

using Lowest = Rest<9u>;

using Nines = std::vector<Below<9u>>;

struct Scope {
    template <unsigned N> using Inner = const Below<N + 1u>&;
};

using ScopeAgain = Scope;

template <class> using ScopeOf = Scope;

verified unsigned by_alias_template(Rest<1u> value)
    ensures (result < 1u)
{
    return value;
}

verified unsigned by_two_templates(RestOfRest<8u> value)
    ensures (result < 2u)
{
    return value;
}

verified unsigned by_default(Short<> value)
    ensures (result < 2u)
{
    return value;
}

verified unsigned by_class_scope(ScopeAgain::Inner<6u> value)
    ensures (result < 6u)
{
    return value;
}

verified unsigned by_template_scope(ScopeOf<std::vector<unsigned>>::Inner<6u> value)
    ensures (result < 6u)
{
    return value;
}

verified unsigned of_an_object(NearRest<1u> value)
    ensures (result < 1u)
{
    return value.first;
}

template <unsigned N>
verified unsigned by_parameter(Rest<N> value)
    ensures (result < N)
{
    return value;
}

template unsigned by_parameter<2u>(Rest<2u>);

verified void written(Slot<9u> value)
    ensures (true)
{
    value = 8u;
}

verified unsigned by_local(const Below<9u>& value)
    ensures (result < 1u)
{
    Rest<1u> same = value;
    return same;
}

verified unsigned by_lambda()
    ensures (result < 10u)
{
    auto read = [](Rest<9u> value) -> unsigned {
        return value;
    };
    return read(8u);
}

verified unsigned by_pattern()
    ensures (result < 10u)
{
    Nines values;
    values.push_back(9u);
    return values[0];
}

verified unsigned by_argument()
    ensures (result < 5u)
{
    Listed<Below<4u>> values;
    values.push_back(4u);
    return values[0];
}

int main() {
    return 0;
}
