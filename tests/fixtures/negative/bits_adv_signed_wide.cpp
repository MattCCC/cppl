// SPEC: DEFINEDBEHAVIOR-005
// 4 shifted left by 62 is 2^64, which not even `unsigned long long` holds:
// undefined in C++17 as in every mode before C++20.
verified long long past_wide(long long x)
    expects (x >= 0 && x <= 4)
    ensures (result >= 0)
{
    return x << 62;
}
