// SPEC: VERIFIED-036, VERIFIED-038, LAW-001
// A parameter written as an array is a pointer to storage of the caller's (C++
// [dcl.fct]). A verified function that names it writes it as the pointer it is,
// with the capability to reach what it designates, or as a reference to an
// array. One that neither the function nor its contract names may stay an array:
// nothing is read or written through it, and nothing is said of it. The binder of
// a Law or a proof is no such parameter: nothing is passed to it, and it stands
// for any value of its type, an array's too.
// negative/array_parameters.cpp holds the parameters that are refused.
verified unsigned by_pointer(unsigned* values)
    expects (readable(values, 4u) && writable(values, 4u))
    ensures (result == 1u)
{
    values[3] = 1u;
    return values[3];
}

verified unsigned by_reference(unsigned (&values)[4])
    ensures (result == 1u && values[3] == 1u)
{
    values[3] = 1u;
    return values[3];
}

verified unsigned unnamed(unsigned values[4], unsigned[2], unsigned other)
    expects (other < 9u)
    ensures (result == other && result < 9u)
{
    return other;
}

verified unsigned unnamed_on_a_premise(unsigned values[4], unsigned other)
    expects (other == 1u ==> other < 9u)
    ensures (other == 1u ==> result == 1u)
    ensures (forall (unsigned i) { i < other ==> i < result })
{
    return other;
}

type Index(unsigned n) = unsigned where (self < n);

verified unsigned unnamed_by_an_index(unsigned values[4], const unsigned n, const Index<n> at)
    ensures (result < n)
{
    return at;
}

template <class T>
verified T unnamed_by_template(T values[4], T other)
    ensures (result == other)
{
    return other;
}

template <class T>
verified T unnamed_by_template_on_a_premise(T values[4], T other)
    ensures (other == T(1) ==> result == T(1))
{
    return other;
}

struct Held {
    unsigned held;

    verified Held(unsigned values[4], unsigned given)
        ensures (held == given)
        : held(given)
    {}

    verified unsigned read(unsigned values[4]) const
        ensures (result == held)
    {
        return held;
    }
};

law ends(unsigned values[2])
    expects (values[0] < values[1])
    proves (values[1] > values[0]);

proof ends_stated(unsigned values[2])
    proves (values[0] <= values[0])
{
    refl;
}

// Ordinary C++ passes what it likes.
unsigned ordinary(unsigned values[4]) {
    const Held kept(values, 3u);
    return by_pointer(values) + values[3] + unnamed(values, values, kept.read(values)) +
           unnamed_by_template(values, 1u) + unnamed_on_a_premise(values, 1u) +
           unnamed_by_template_on_a_premise(values, 1u) + unnamed_by_an_index(values, 2u, 1u);
}

int main() {
    unsigned values[4]{5u, 6u, 7u, 8u};
    const bool pointed = ordinary(values) == 9u;
    return pointed && by_reference(values) == 1u && values[0] == 5u ? 0 : 1;
}
