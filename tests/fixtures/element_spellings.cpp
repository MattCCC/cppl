// SPEC: STDMODEL-010, STDMODEL-014, STDMODEL-020, STDMODEL-027, STDOBL-024
// The elements of a sequence are those of the class its type names, however the
// type is spelled. The arguments of an alias template are its own: the class may
// take them in another order or not at all, so `Words<int>` holds values of type
// `unsigned`. A result that is never negative tells such an element from an
// `int`, and one below 2^31 an `int` from it. A unit that declares a refinement
// follows the spelling, which may name one. element_spellings_unrefined.cpp has
// spellings that are not followed, in a unit that declares none, and the files
// of negative/element_spellings hold contracts that are false of the elements,
// refinements that a spelling hides and spellings that may hide one.
#include <array>
#include <memory>
#include <string>
#include <utility>
#include <vector>
#if __cplusplus >= 202002L
#include <span>
#endif

type Small = unsigned where (self <= 100u);

template <class> using Words = std::vector<unsigned>;

template <class> using Integers = std::vector<int>;

template <class T> using Listed = std::vector<T>;

template <class, class T> using Second = std::vector<T>;

template <class T> using Again = Second<int, T>;

template <class... T> using Packed = std::vector<T...>;

template <class A> using Allocated = std::vector<unsigned, A>;

template <template <class> class F> using Applied = F<unsigned>;

template <class> using Owner = std::unique_ptr<unsigned>;

template <class> using Four = std::array<unsigned, 4>;

template <class> using Text = std::string;

using Named = Words<int>;
using NamedReference = const Named&;

verified long long by_alias_template(const Words<int>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long of_integers(const Integers<unsigned>& values)
    expects (values.size() == 1u)
    ensures (result <= 2147483647LL)
{
    return values[0];
}

verified long long by_alias(NamedReference values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_argument(const Listed<unsigned>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_second_argument(const Second<int, unsigned>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_two_templates(const Again<unsigned>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_a_pack(const Packed<unsigned, std::allocator<unsigned>>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long beside_an_argument(const Allocated<std::allocator<unsigned>>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long by_applied(const Applied<Listed>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

template <class V>
verified long long by_parameter(const V& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

template long long by_parameter<Words<int>>(const Words<int>&);

verified long long in_an_array(const Four<int>& values)
    ensures (result >= 0)
{
    return values[3];
}

struct Table {
    Four<int> row;

    verified void set(unsigned value)
        ensures (this->row[1] == value)
    {
        row[1] = value;
    }

    verified long long first() const
        ensures (result >= 0)
    {
        return row[0];
    }
};

verified long long local()
    ensures (result == 4000000000LL)
{
    Words<int> made(1u);
    made[0] = 4000000000u;
    return made[0];
}

verified long long owned()
    ensures (result == 4000000000LL)
{
    Owner<int> made = std::make_unique<unsigned>(4000000000u);
    return *made;
}

verified Words<int> made(unsigned value)
    ensures (result.size() == 1u)
{
    Words<int> made;
    made.push_back(value);
    return made;
}

// `auto` has the type of what it copies, and `decltype` that of what it names.
verified long long deduced(const Second<int, unsigned>& values)
    expects (values.size() == 1u)
    ensures (result >= 0)
{
    auto copy = values;
    decltype(copy) again = copy;
    auto moved = std::move(again);
    return moved[0];
}

verified long long returned()
    ensures (result >= 0)
{
    auto values = made(4000000000u);
    return values[0];
}

verified unsigned long long length(const Text<int>& text)
    ensures (result == text.size())
{
    return text.size();
}

#if __cplusplus >= 202002L
template <class T> using View = std::span<const T>;

template <class> using Writable = std::span<unsigned>;

verified long long viewed(View<unsigned> values)
    expects (readable(values) && values.size() == 1u)
    ensures (result >= 0)
{
    return values[0];
}

verified long long written(Writable<int> values)
    expects (readable(values) && writable(values) && values.size() == 1u)
    ensures (result == 4000000000LL)
{
    values[0] = 4000000000u;
    return values[0];
}
#endif

int main() {
    const std::vector<unsigned> large{4000000000u};
    const std::vector<int> small{-1};
    const std::array<unsigned, 4> four{1u, 2u, 3u, 4000000000u};
    const bool named = by_alias_template(large) == 4000000000LL && by_alias(large) == 4000000000LL &&
                       by_two_templates(large) == 4000000000LL && by_a_pack(large) == 4000000000LL &&
                       beside_an_argument(large) == 4000000000LL;
    const bool given = by_argument(large) == 4000000000LL && by_second_argument(large) == 4000000000LL &&
                       by_applied(large) == 4000000000LL && by_parameter(large) == 4000000000LL &&
                       of_integers(small) == -1;
    Table table{four};
    table.set(4000000000u);
    const bool stored = in_an_array(table.row) == 4000000000LL && table.first() == 1 && table.row[1] == 4000000000u &&
                        local() == 4000000000LL && owned() == 4000000000LL && deduced(large) == 4000000000LL &&
                        returned() == 4000000000LL && length("text") == 4u;
#if __cplusplus >= 202002L
    unsigned held[1]{0u};
    if (viewed(large) != 4000000000LL || written(held) != 4000000000LL || held[0] != 4000000000u)
        return 1;
#endif
    return named && given && stored ? 0 : 1;
}
