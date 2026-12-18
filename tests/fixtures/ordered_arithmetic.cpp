// SPEC: ARITH-003, ARITH-006, ARITH-007, DEFINEDBEHAVIOR-001, DEFINEDBEHAVIOR-002
verified int scaled(int a, int b, int k)
    expects (-100 <= a && a <= b && b <= 100 && -200 <= k && k <= 0)
    ensures (result >= b * k)
{
    return k * a;
}

verified long long reverse_scale(long long a, long long b, long long k)
    expects (-200 <= a && a <= b && b <= 400 && -700 <= k && k < 0)
    ensures (result <= k * a)
{
    return b * k;
}

verified unsigned buckets(unsigned x, unsigned d)
    expects (d >= 7u)
    ensures (result <= x / 5u)
{
    return x / d;
}

verified int toward_zero(int x, int d)
    expects (x <= 0 && d >= 7)
    ensures (result >= x / 5)
{
    return x / d;
}

verified int smaller_divisor(int x, int d)
    expects (x >= 0 && 0 < d && d <= 9)
    ensures (result >= x / 11)
{
    return x / d;
}

int main() {
    if (scaled(-100, 100, -200) != 20000 || scaled(20, 20, 0) != 0)
        return 1;
    if (reverse_scale(-200, 400, -700) != -280000)
        return 2;
    if (buckets(~0u, 7u) != ~0u / 7u || toward_zero(-22, 7) != -3)
        return 3;
    return smaller_divisor(22, 9) == 2 ? 0 : 4;
}
