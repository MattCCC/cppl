// SPEC: CONSTRUCT-112
// Refused: the names bind an array's elements in order, so the second name
// is the element at index 1; the claim that it is the one at index 0 is
// false.
// The accepted counterpart is fixtures/structured_bindings.cpp.

verified unsigned second_element(unsigned x, unsigned y)
    ensures (result == x)
{
    unsigned values[2] = {x, y};
    auto& [g, h] = values;
    return h;
}

int main() {
    return 0;
}
