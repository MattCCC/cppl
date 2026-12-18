// SPEC: CEX-001, CEX-002, ARITH-006, ARITH-007, DEFINEDBEHAVIOR-001.
verified int scale_bucket(int x)
    expects (x >= 0 && x <= 30000 && x * x == 1522756)
    ensures (result == x * 2000000)
{
    return x * 2000000;
}

law numerator(int n)
    expects (n / -119 == 1039)
    proves (n > -5000);

law square(unsigned x)
    expects (x * x == 1522756u)
    proves (x < 1000u);

law factor(unsigned x, unsigned y)
    expects (x * y == 1230863299u && y == 997u)
    proves (x <= 5000u);

law divisor(unsigned d)
    expects (d != 0u && 1000000000u / d == 8100u)
    proves (d < 2000u);

int main() {
    return 0;
}
