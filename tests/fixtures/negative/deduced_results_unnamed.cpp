// SPEC: VERIFIED-009
// A `result` with no type to declare it at: no definition here deduces one, or
// the type deduced is one only the body can name.

verified auto undefined(unsigned x)
    ensures (result == x);

verified auto local(unsigned x)
    ensures (result.value == x)
{
    struct Held {
        unsigned value;
    };
    return Held{x};
}

int main() {
    return 0;
}
