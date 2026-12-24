// SPEC: DEFINEDBEHAVIOR-011
// An object that is not aligned for its type has undefined accesses, whatever
// the program does with its value.

struct Inner {
    unsigned value;

    verified unsigned read() const
        ensures (result == value)
    {
        return value;
    }
};

struct __attribute__((packed)) Packed {
    char tag;
    Inner inner;
};

typedef unsigned Aligned __attribute__((aligned(16)));

verified void clear(Inner& object)
    ensures (object.value == 0u)
{
    object.value = 0u;
}

verified void clear_aligned(Aligned* place)
    expects (writable(place))
    ensures (*place == 0u)
{
    *place = 0u;
}

verified unsigned false_reference_into_a_packed_object()
    ensures (result == 0u)
{
    Packed packed{'a', {1u}};
    clear(packed.inner);
    return packed.inner.value;
}

verified unsigned false_member_call_on_a_packed_object()
    ensures (result == 1u)
{
    Packed packed{'a', {1u}};
    return packed.inner.read();
}

verified unsigned false_less_aligned_argument()
    ensures (result == 0u)
{
    unsigned plain[3] = {1u, 1u, 1u};
    clear_aligned(&plain[1]);
    return plain[1];
}

// Reading and writing the member by value lets the compiler use what it knows.
verified unsigned true_packed_member_by_value()
    ensures (result == 4u)
{
    Packed packed{'a', {1u}};
    packed.inner.value = 4u;
    return packed.inner.value;
}
