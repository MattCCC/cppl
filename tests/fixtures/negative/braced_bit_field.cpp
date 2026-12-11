struct Bits {
    unsigned low : 3;
    unsigned high : 5;
};

verified Bits returned_wide(unsigned x)
    expects (x < 9u)
    ensures (result.low == x)
{
    return {x, 0u};
}

verified unsigned assigned_wide(unsigned x)
    expects (x < 40u)
    ensures (result == x)
{
    Bits b{};
    b = {0u, x};
    return b.high;
}

verified unsigned named_wide(unsigned x)
    expects (x < 9u)
    ensures (result == x)
{
    Bits b{.low = x};
    return b.low;
}

int main() {
    return 0;
}
