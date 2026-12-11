// Binding a reference reads nothing, but reading through it reads the local.

verified unsigned bound(unsigned y)
    ensures (result == result)
{
    unsigned x;
    unsigned& r = x;
    return r;
}

int main() {
    return static_cast<int>(bound(0u)) * 0;
}
