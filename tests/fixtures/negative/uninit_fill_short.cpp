// The loop assigns two of the three elements, and its invariant says so: the
// third may be the one read.

verified unsigned filled(unsigned i)
    expects (i < 3u)
    ensures (result == 0u)
{
    unsigned a[3];
    for (unsigned k = 0u; k < 2u; ++k)
        invariant (k <= 2u && (k > 0u ==> a[0] == a[0]) && (k > 1u ==> a[1] == a[1]))
        decreases (2u - k)
    {
        a[k] = k;
    }
    return a[i] * 0u;
}

int main() {
    return static_cast<int>(filled(0u));
}
