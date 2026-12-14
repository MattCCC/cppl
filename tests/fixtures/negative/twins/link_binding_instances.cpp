// Twin of link_binding/instances.cpp: within_two returns one more than a
// value below two, so its contract is false.

template <unsigned N>
verified unsigned clamp_to(unsigned x)
    expects (x < N)
    ensures (result < N)
{
    return x;
}

template <>
verified unsigned clamp_to<4u>(unsigned x)
    expects (x < 4u)
    ensures (result < 4u)
{
    return x;
}

template unsigned clamp_to<8u>(unsigned x);

verified unsigned within_two(unsigned x)
    expects (x < 2u)
    ensures (result < 2u)
{
    return clamp_to<2u>(x) + 1u;
}
