// A parameter written as an array is a pointer (C++ [dcl.fct]). Read as an array
// of the function's own, it would hide that two of them may designate one array,
// that the caller sees what is written, and that nothing says how many elements
// are there. `claims(shared, shared)` returns 2.
using Four = unsigned[4];

verified unsigned claims(unsigned values[4], unsigned other[4])
    ensures (result == 1u)
{
    values[0] = 1u;
    other[0] = 2u;
    return values[0];
}

verified unsigned by_alias(Four values, const Four other)
    ensures (result == other[0])
{
    values[0] = 1u;
    return other[0];
}

verified unsigned of_unknown_extent(unsigned values[])
    ensures (true)
{
    return values[7];
}

verified unsigned of_several_arrays(unsigned rows[2][3])
    ensures (true)
{
    return rows[1][2];
}

struct Holder {
    unsigned held;

    verified Holder(unsigned values[4], unsigned other[4])
        ensures (held == 1u)
        : held(0u)
    {
        values[0] = 1u;
        other[0] = 2u;
        held = values[0];
    }

    verified unsigned member(unsigned values[4]) const
        ensures (result == held)
    {
        values[0] = 1u;
        return held;
    }
};

template <class T>
verified T by_template(T values[4], T other[4])
    ensures (result == T(1))
{
    values[0] = T(1);
    other[0] = T(2);
    return values[0];
}

template unsigned by_template(unsigned*, unsigned*);

pure unsigned head(unsigned values[2]) {
    return values[0];
}

// What a clause alone says of such a parameter it says of the caller's array,
// which the function may write by another name: `ensured(shared, shared[0])`
// leaves 2 in `shared[0]`.
verified unsigned ensured(unsigned values[4], unsigned& other)
    ensures (values[0] == old(values[0]))
{
    other = 2u;
    return 0u;
}

verified unsigned expected(unsigned values[4], unsigned& other)
    expects (values[0] == 1u)
    ensures (result == 0u)
{
    other = 2u;
    return 0u;
}

verified unsigned ensured_apart(unsigned values[4], unsigned& other)
    ensures (result == 0u)
    ensures (values[0] == old(values[0]))
{
    other = 2u;
    return 0u;
}

verified unsigned ensured_on_a_premise(unsigned values[4], unsigned& other)
    ensures (result == 0u ==> values[0] == old(values[0]))
{
    other = 2u;
    return 0u;
}

verified unsigned measured(unsigned values[4])
    ensures (result == 0u)
    decreases (values[0])
{
    return 0u;
}

template <class T>
verified T ensured_by_template(T values[4], T& other)
    ensures (values[0] == old(values[0]))
{
    other = T(2);
    return T(0);
}

template unsigned ensured_by_template(unsigned*, unsigned&);

// Code in a member initializer names a parameter as code in the body does.
struct Copied {
    unsigned held;

    verified Copied(unsigned values[4])
        ensures (held == 0u)
        : held(values[0])
    {
        held = 0u;
    }
};

// The index of a refinement states a clause too.
type Index(unsigned n) = unsigned where (self < n);

verified unsigned indexed(const unsigned values[4], const Index<values[0]> at)
    ensures (result == at)
{
    return at;
}

verified auto indexing(const unsigned values[4], unsigned other) -> Index<values[0]>
    expects (other < 1u)
{
    return other;
}

int main() {
    unsigned shared[4]{};
    return claims(shared, shared) == 1u ? 0 : 1;
}
