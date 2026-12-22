// SPEC: CXXTYPE-011, INDUCT-001, ARITH-007, FLOAT-003
law square_is_nonnegative(@Z x)
    proves (x * x >= 0);

law positive_scale(@N n, @Z a, @Z b)
    proves (n > 0 && a < b ==> @Z(n) * a < @Z(n) * b);

law signed_parts(@Z x, @Z d)
    proves (2 <= d && d <= 6 ==> (x / d) * d + x % d == x);

verified unsigned share(unsigned x, unsigned d)
    expects (2u <= d && d <= 6u)
    ensures (result * d + x % d == x)
{
    return x / d;
}

verified float rounded(int x)
    expects (16777216 <= x && x <= 16777217)
    ensures (16777216.0f <= result && result <= 16777216.0f)
{
    return static_cast<float>(x);
}

verified double chained(double x, double y, double z)
    expects (-2.0 <= x && x <= y && y <= z && z <= 3.0)
    ensures (result <= 6.0)
{
    return y * 2.0;
}

int main() {
    return share(41u, 6u) == 6u && rounded(16777217) == 16777216.0f && chained(-2.0, 3.0, 3.0) == 6.0 ? 0 : 1;
}
