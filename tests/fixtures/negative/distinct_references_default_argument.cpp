// SPEC: STORAGE-012
//
// A default argument is evaluated for a call nobody wrote, where nothing is
// shown of what it hands on.
verified unsigned first_of(const unsigned& a, const unsigned& b)
    expects (&a != &b)
    ensures (result == a)
{
    return a;
}

constexpr unsigned one = 1u;
constexpr unsigned two = 2u;

verified unsigned with_default(unsigned v = first_of(one, two))
    ensures (result == v)
{
    return v;
}

verified unsigned default_argument()
    ensures (result == 1u)
{
    return with_default();
}
