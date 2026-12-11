// A compound assignment reads the local before anything assigned it.

verified unsigned updated(unsigned y)
    ensures (result >= 1u)
{
    unsigned x;
    x += 1u;
    return x;
}

int main() {
    return static_cast<int>(updated(0u)) - 1;
}
