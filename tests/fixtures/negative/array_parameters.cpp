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

int main() {
    unsigned shared[4]{};
    return claims(shared, shared) == 1u ? 0 : 1;
}
