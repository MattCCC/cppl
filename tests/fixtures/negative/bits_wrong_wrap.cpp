// SPEC: ARITH-005, DEFINEDBEHAVIOR-005
// A left shift past the type's greatest value claimed to stay positive: twin
// of wrapped. C++20 reduces it modulo 2^32; earlier modes leave it undefined.
verified int wrapped(int x)
    expects (x == 1073741824)
    ensures (result > 0)
{
    return x << 1;
}
