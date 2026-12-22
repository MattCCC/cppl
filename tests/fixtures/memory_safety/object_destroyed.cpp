// The refused twins of object_lifetimes.cpp, each decided by the resource
// checker's rules in a function that is not verified: a member read after an
// explicit destructor call ended the object (MEM-013), and an object destroyed
// twice, by an explicit call and again where its scope ends, whose second
// destructor call finds no object alive (MEM-019). The constructor and
// destructor stay covered (SPEC.md MEM-067).
struct Counter {
    Counter(unsigned start) : value(start) {}
    ~Counter() {}
    unsigned value;
};

verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned after_destroyed() {
    Counter c(1u);
    c.~Counter();
    return c.value;
}

unsigned destroyed_twice() {
    Counter c(1u);
    c.~Counter();
    return 0u;
}
