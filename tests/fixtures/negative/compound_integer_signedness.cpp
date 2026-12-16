// SPEC: ARITH-013. Signed division would yield -1, but the operation
// is unsigned division, before the result is converted back to int.
verified int wrong_signed_division()
    ensures (result == -1)
{
    int x = -2;
    x /= 2u;
    return x;
}
int main() { return 0; }
