// SPEC: CXXTYPE-012
// A ghost of @N owes that its value is a natural number: x may be negative.
verified int same(int x)
    ensures (result == x)
{
    ghost @N before = @N(x);
    return x;
}

int main() {
    return same(0);
}
