// SPEC: CXXTYPE-012
// A use of a claim about @N owes that its argument is a natural number: @N(z)
// of an arbitrary integer is not, so nothing here makes every integer
// nonnegative.
trusted law nonneg(@N n)
    proves (@Z(n) >= 0);

proof everything_nonneg(@Z z)
    proves (z >= 0)
{
    apply nonneg(@N(z));
}

int main() {
    return 0;
}
