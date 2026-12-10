// SPEC: DEFINEDBEHAVIOR-004
// A signed shift whose count is not known to be in range: twin of scaled_by.
// C++20 defines a shift of every operand, and still not by every count.
verified int scaled_by(int x, int k)
    expects (k >= 0)
    ensures (result == x << k)
{
    return x << k;
}
