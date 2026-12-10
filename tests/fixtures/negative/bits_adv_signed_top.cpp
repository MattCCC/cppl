// SPEC: DEFINEDBEHAVIOR-005
// 1 shifted left by 63 is a value `long long` does not hold. C++20 defines the
// result as the reduced value; the verifier owes it in every mode today.
verified long long to_top(long long x)
    expects (x >= 0 && x <= 1)
    ensures (result == x * 9223372036854775807ll || result <= 0)
{
    return x << 63;
}
