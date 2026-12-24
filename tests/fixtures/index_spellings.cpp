// SPEC: REFINE-004, REFINE-010, REFINE-015, DEP-002
// The indices of a refinement are those of the application that writes it,
// wherever a declaration reaches that: behind an alias or an alias template of
// a reference, by a default, in the pattern an alias names a vector by, or in a
// function template. The files of negative/index_spellings state false
// contracts over the same spellings, and name the family in another place.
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
    ensures (result < 9u)
{
    return value;
}

verified unsigned by_two_templates(RestOfRest<8u> value)
    ensures (result < 8u)
{
    return value;
}

verified unsigned by_alias(Lowest value)
    ensures (result < 1u)
{
    return value;
}

verified unsigned by_default(Short<> value)
    ensures (result < 3u)
{
    return value;
}

verified unsigned by_class_scope(ScopeAgain::Inner<6u> value)
    ensures (result < 7u)
{
    return value;
}

verified unsigned by_template_scope(ScopeOf<std::vector<unsigned>>::Inner<6u> value)
    ensures (result < 7u)
{
    return value;
}

verified unsigned of_an_object(NearRest<1u> value)
    ensures (result < 9u)
{
    return value.first;
}

template <unsigned N>
verified unsigned by_parameter(Rest<N> value)
    ensures (result < 10u - N)
{
    return value;
}

template unsigned by_parameter<2u>(Rest<2u>);

verified void written(Slot<1u> value)
    ensures (true)
{
    value = 8u;
}

verified unsigned by_local(const Below<9u>& value)
    ensures (result < 9u)
{
    Rest<1u> same = value;
    return same;
}

verified unsigned by_temporary()
    ensures (result == 8u)
{
    Rest<1u> value = 8u;
    return value;
}

verified unsigned by_lambda()
    ensures (result < 9u)
{
    auto read = [](Rest<1u> value) -> unsigned {
        return value;
    };
    return read(8u);
}

verified unsigned by_pattern()
    ensures (result < 9u)
{
    Nines values;
    values.push_back(8u);
    return values[0];
}

verified unsigned by_argument()
    ensures (result < 4u)
{
    Listed<Below<4u>> values;
    values.push_back(3u);
    return values[0];
}

int main() {
    unsigned slot = 0u;
    written(slot);
    const bool named = by_alias_template(8u) == 8u && by_two_templates(7u) == 7u && by_alias(0u) == 0u &&
                       by_default(2u) == 2u && by_class_scope(6u) == 6u && by_template_scope(6u) == 6u;
    const bool reached = of_an_object({8u, 1u}) == 8u && by_parameter<2u>(7u) == 7u && by_local(8u) == 8u &&
                         by_temporary() == 8u && by_lambda() == 8u && by_pattern() == 8u && by_argument() == 3u;
    return named && reached && slot == 8u ? 0 : 1;
}
