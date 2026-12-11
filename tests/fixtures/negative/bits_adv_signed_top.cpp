// SPEC: DEFINEDBEHAVIOR-005
// 1 shifted left by 63 is a value `long long` does not hold. C++20 defines the
// result as the reduced value, which is negative; C++17 leaves it undefined.
verified long long to_top(long long x)
    expects (x == 1)
    ensures (result < 0)
{
    return x << 63;
}
