// A callee holding the local by reference may read it before writing it,
// so handing it over is a read.

verified void set_one(unsigned& v)
    ensures (v == 1u)
{
    v = 1u;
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
