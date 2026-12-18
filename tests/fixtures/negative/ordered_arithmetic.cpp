// SPEC: ARITH-003, ARITH-006, ARITH-007, DEFINEDBEHAVIOR-001, DEFINEDBEHAVIOR-002
verified int scaled(int a, int b, int k)
    expects (-100 <= a && a <= b && b <= 100 && -200 <= k && k <= 1)
    ensures (result >= b * k)
{
    return k * a;
}

verified long long reverse_scale(long long a, long long b, long long k)
    expects (-200 <= a && a <= b && b <= 400 && -700 <= k && k < 0)
    ensures (result < k * a)
{
    return b * k;
}

verified unsigned buckets(unsigned x, unsigned d)
    expects (d >= 4u)
    ensures (result <= x / 5u)
{
    return x / d;
}

verified int toward_zero(int x, int d)
    expects (d >= 7)
    ensures (result >= x / 5)
{
    return x / d;
}

verified int smaller_divisor(int x, int d)
    expects (x >= 0 && 0 < d && d <= 12)
    ensures (result >= x / 11)
{
    return x / d;
}

int main() {
    return 0;
}
