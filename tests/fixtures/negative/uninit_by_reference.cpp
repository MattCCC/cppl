// A callee holding the local by reference may read it before writing it,
// so handing it over is a read. This one does: it tests the value it was
// handed before it assigns it, so it does not assign the parameter for its
// caller (the accepted counterpart is `handed` in fixtures/out_parameters.cpp).

verified void set_one(unsigned& v)
    ensures (v == 1u)
{
    if (v != 1u) {
        v = 1u;
    }
}

verified unsigned handed(unsigned y)
    ensures (result == 1u)
{
    unsigned x;
    set_one(x);
    return x;
}

int main() {
    return static_cast<int>(handed(0u)) - 1;
}
