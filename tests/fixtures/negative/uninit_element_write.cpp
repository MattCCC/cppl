// A write through one variable index assigns only the element it selects, which
// another index need not select.

verified unsigned crossed(unsigned i, unsigned j)
    expects (i < 2u && j < 2u)
    ensures (result == 1u)
{
    unsigned a[2];
    a[i] = 1u;
    return a[j];
}

int main() {
    return static_cast<int>(crossed(0u, 0u));
}
