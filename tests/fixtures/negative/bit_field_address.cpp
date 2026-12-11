// SPEC: CONSTRUCT-122, EDGECASE-061
// C++ forbids taking a bit-field's address, and binding a non-const reference
// to one: Clang refuses both before anything is verified, so no pointer or
// reference to a bit-field is ever invented.

struct Flags {
    unsigned ready : 1;
    unsigned count : 3;
};

verified unsigned through_pointer(Flags flags)
    ensures (result <= 7u)
{
    unsafe {
        const unsigned* count = &flags.count;
        return *count;
    }
}

verified unsigned through_reference(Flags flags)
    ensures (result <= 7u)
{
    unsigned& count = flags.count;
    return count;
}

int main() {
    Flags flags{1u, 2u};
    return static_cast<int>(through_pointer(flags) + through_reference(flags));
}
