// SPEC: VERIFIED-036, VERIFIED-038, REFINE-004, REFINE-010, REFINE-064
// What a pointer or a reference designates, and which predicates a write
// through it owes, does not depend on how its type is spelled: by an alias, a
// typedef, an alias template, a template parameter, a member alias of a class
// template or `decltype`. The files of negative/pointer_spellings hold writes
// that break a refinement through each, and contracts that are false.
type Small = unsigned where (self <= 100u);

struct Pair {
    unsigned first;
    unsigned second;
};

type Ordered = Pair where (self.first <= self.second);

template <class T> using Pointer = T*;

template <class T> using View = const T*;

template <class T> using Reference = T&;

template <class> using SmallPointer = Small*;

using Handle = Pair*;
using OrderedHandle = Ordered*;
using SmallHandle = Small*;
using SmallRow = Small[4];
using Again = Handle;
using Row = Pair[4];
typedef Pair* OldHandle;

verified unsigned by_alias(Handle pair)
    expects (readable(pair) && writable(pair))
    ensures (result == 3u)
{
    pair->first = 3u;
    return pair->first;
}

verified unsigned by_typedef(OldHandle pair)
    expects (readable(pair) && writable(pair))
    ensures (result == 3u)
{
    pair->first = 3u;
    return pair->first;
}

verified unsigned by_two_aliases(const Again pair)
    expects (readable(pair) && writable(pair))
    ensures (result == 3u)
{
    pair->first = 3u;
    return pair->first;
}

verified unsigned by_alias_template(Pointer<Pair> pair)
    expects (readable(pair) && writable(pair))
    ensures (result == 3u)
{
    pair->first = 3u;
    return pair->first;
}

verified unsigned by_constant_view(View<Pair> pair)
    expects (readable(pair))
    ensures (result <= 100u)
{
    return pair->first <= 100u ? pair->first : 100u;
}

template <class P>
verified unsigned by_parameter(P pair)
    expects (readable(pair) && writable(pair))
    ensures (result == 3u)
{
    pair->first = 3u;
    return pair->first;
}

template unsigned by_parameter(Pair*);

template <class T> struct Writer {
    using Held = T*;

    verified unsigned write(Held pair) const
        expects (readable(pair) && writable(pair))
        ensures (result == 3u)
    {
        pair->first = 3u;
        return pair->first;
    }
};

template struct Writer<Pair>;

verified unsigned one_row(Row* row)
    expects (readable(row) && writable(row))
    ensures (result == 5u)
{
    (*row)[2].first = 5u;
    return (*row)[2].first;
}

verified unsigned one_row_by_template(Pointer<Row> row)
    expects (readable(row) && writable(row))
    ensures (result == 5u)
{
    (*row)[2].first = 5u;
    return (*row)[2].first;
}

template <class P>
verified unsigned one_row_by_parameter(P row)
    expects (readable(row) && writable(row))
    ensures (result == 5u)
{
    (*row)[1].first = 5u;
    return (*row)[1].first;
}

template unsigned one_row_by_parameter<Pair (*)[4]>(Pair (*)[4]);

verified unsigned by_reference(Reference<Pair> pair)
    ensures (result == 3u)
{
    pair.first = 3u;
    return pair.first;
}

template <class R>
verified unsigned by_reference_parameter(R pair)
    ensures (result == 3u)
{
    pair.first = 3u;
    return pair.first;
}

template unsigned by_reference_parameter<Pair&>(Pair&);

template <class A>
verified unsigned by_array_reference(A& values)
    ensures (result == values[0])
{
    return values[0];
}

template unsigned by_array_reference<unsigned[4]>(unsigned (&)[4]);

verified unsigned by_decltype(Pair pair)
    ensures (result == 3u)
{
    decltype((pair)) other = pair;
    other.first = 3u;
    return pair.first;
}

verified unsigned by_deduction(Pair pair)
    ensures (result == 3u)
{
    decltype(auto) other = (pair);
    other.first = 3u;
    return pair.first;
}

// The predicates of what the pointer designates are owed, and met.
verified void kept(OrderedHandle pair)
    expects (readable(pair) && writable(pair))
    ensures (true)
{
    pair->first = 0u;
}

verified void kept_small(SmallHandle value)
    expects (writable(value))
    ensures (true)
{
    *value = 7u;
}

verified void kept_by_pattern(SmallPointer<int> value)
    expects (writable(value))
    ensures (true)
{
    *value = 8u;
}

verified void kept_row(SmallRow* row)
    expects (writable(row))
    ensures (true)
{
    (*row)[2] = 7u;
}

int main() {
    Pair pair{0u, 5u};
    const bool aliases = by_alias(&pair) == 3u && by_typedef(&pair) == 3u && by_two_aliases(&pair) == 3u;
    const bool templates = by_alias_template(&pair) == 3u && by_constant_view(&pair) == 3u &&
                           by_parameter(&pair) == 3u && Writer<Pair>{}.write(&pair) == 3u;
    Pair row[4]{};
    unsigned values[4]{6u, 6u, 6u, 6u};
    const bool arrays = one_row(&row) == 5u && one_row_by_template(&row) == 5u && one_row_by_parameter(&row) == 5u &&
                        by_array_reference(values) == 6u;
    const bool references = by_reference(pair) == 3u && by_reference_parameter<Pair&>(pair) == 3u &&
                            by_decltype(pair) == 3u && by_deduction(pair) == 3u;
    kept(&pair);
    kept_small(&values[0]);
    kept_by_pattern(&values[1]);
    kept_row(&values);
    const bool refined = pair.first == 0u && pair.second == 5u && values[0] == 7u && values[1] == 8u && values[2] == 7u;
    return aliases && templates && arrays && references && refined ? 0 : 1;
}
