// SPEC: VERIFIED-036, VERIFIED-038, LAW-001
// A parameter written as an array is a pointer to storage of the caller's (C++
// [dcl.fct]), which a verified function writes as the pointer it is, with the
// capability to reach what it designates, or as a reference to an array. The
// binder of a Law or a proof is no such parameter: nothing is passed to it, and
// it stands for any value of its type, an array's too.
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
    return by_pointer(values) + values[3];
}

int main() {
    unsigned values[4]{5u, 6u, 7u, 8u};
    const bool pointed = ordinary(values) == 2u;
    return pointed && by_reference(values) == 1u && values[0] == 5u ? 0 : 1;
}
